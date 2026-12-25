//! L12 trait 求解器（Val 级重写）：移除 L10/L11 的 Typ 桥接，断言/实例
//! 直接匹配 `Val`（单向一阶匹配 `val_match` + 结构等价 `vals_eq_ground`）。
//!
//! 2026-11-17 重建：从旧 L12 原样承接算法，适配新链的值表示（Val 拥有制、
//! `Val::Sum` 3 字段、`VSpan` 名字、Match 第 4 字段为 pending）。参考版
//! 与孪生共用同一求解算法（孪生侧为打平版镜像）。

use smol_str::SmolStr;
use rustc_hash::FxHashMap;

use crate::list::List;
use crate::parser_lib::Span;

use super::Val;

/// A type class applied to arguments.
#[derive(Debug, Clone)]
pub struct Assertion {
    pub name: String,
    pub arguments: Vec<Val>,
}

/// A type class instance declaration.
#[derive(Debug, Clone)]
pub struct Instance {
    pub assertion: Assertion,
    /// **未过滤**的实参向量（含 out 位）：期望类型定向派发要用 out 位的声明值
    /// 与期望比对（2026-12-09，旧 L13a 修法回移植）。
    pub full_arguments: Vec<Val>,
    pub dependencies: List<Assertion>,
    pub lvl: Span<SmolStr>,
}

/// A node in the "search tree" that stores information about
/// the `instances` available while attempting to solve a `goal`
/// and the `index` of the current instance being tried.
#[derive(Debug, Clone)]
pub struct GeneratorNode {
    goal: Assertion,
    instances: Vec<Instance>,
    index: usize,
}

/// A node in the "search tree" that stores information about
/// which `subgoals` need to be solved for a `goal` to solve.
#[derive(Debug, Clone)]
pub struct ConsumerNode {
    goal: Assertion,
    subgoals: List<Assertion>,
    lvl: Span<SmolStr>,
}

/// A "deferred" node in the "search tree" that represents a
/// `goal` waiting for its `subgoals` to be solved.
///
/// [`Waiter::Root`] represents the top-most `goal` being
/// solved, and as such, entails termination once called.
///
/// See also: [`TableEntry`].
#[derive(Debug, Clone)]
pub enum Waiter {
    Root,
    ConsumerNode(ConsumerNode),
}

/// The value type for the information table used in the
/// resolution algorithm.
///
/// Each `goal`, or more accurately, `subgoal` contains the
/// following information:
///
/// 1. A list of "waiters" that should respond to when a
///    `subgoal` gets solved.
///
/// 2. A list of "answers" or information that may be used
///    for code generation.
#[derive(Debug, Clone)]
pub struct TableEntry {
    waiters: Vec<Waiter>,
    answers: Vec<(Assertion, Span<SmolStr>)>,
}

/// The state of the algorithm.
#[derive(Debug, Default)]
pub struct Synth {
    /// A stack of [`GeneratorNode`]s.
    ///
    /// A more in-depth explanation can be found in [`Synth::synth`].
    generator_stack: Vec<GeneratorNode>,
    /// A stack of [`ConsumerNode`], [`Assertion`] pairs.
    ///
    /// A more in-depth explanation can be found in [`Synth::synth`].
    resume_stack: Vec<(ConsumerNode, Assertion)>,
    /// The instances available for a type class.
    pub class_instances: FxHashMap<String, Vec<Instance>>,
    /// Information about each `subgoal` being solved.
    assertion_table: Vec<(Assertion, TableEntry)>,
    /// 期望类型定向派的过滤提示：`(out 掩码, 期望类型)`，只作用于根目标。
    out_hint: Option<(Vec<bool>, Val)>,
    /// 根目标的**全实参**（含 out 位）过滤：`(full_args, out_mask)`。
    /// out 位仍 Flex 时跳过该位比较；其余位与 out 位具体值按一阶匹配过滤实例。
    /// 这是 solve_trait 使用的完整候选过滤（对齐 L13 Phase1）。
    goal_filter: Option<(Vec<Val>, Vec<bool>)>,
    /// The "final" answer for the algorithm.
    root_answer: Option<Span<SmolStr>>,
}

/// 实例匹配用的小型替换表：实例模式里的裸 Rigid 变量通常只有 1–6 个，内联 8 槽线性扫描
/// 零堆分配；超出 8 个才落进溢出 Vec。替代原先的 FxHashMap<u32, Val>。
pub(crate) struct SmallSubst {
    slots: [Option<(u32, Val)>; 8],
    overflow: Vec<(u32, Val)>,
}

impl Default for SmallSubst {
    fn default() -> Self {
        Self { slots: Default::default(), overflow: Vec::new() }
    }
}

impl SmallSubst {
    #[inline]
    pub fn get(&self, k: &u32) -> Option<&Val> {
        for s in self.slots.iter() {
            if let Some((key, v)) = s {
                if key == k {
                    return Some(v);
                }
            }
        }
        self.overflow.iter().find(|(key, _)| key == k).map(|(_, v)| v)
    }

    #[inline]
    pub fn insert(&mut self, k: u32, v: Val) {
        for s in self.slots.iter_mut() {
            if s.as_ref().map(|(key, _)| *key == k).unwrap_or(false) {
                *s = Some((k, v));
                return;
            }
        }
        for slot in self.slots.iter_mut() {
            if slot.is_none() {
                *slot = Some((k, v));
                return;
            }
        }
        self.overflow.push((k, v));
    }
}

impl Clone for Synth {
    /// 只克隆持久实例表；瞬态求解栈属于上一次求解的现场，克隆出的新求解器从干净状态起跑。
    fn clone(&self) -> Self {
        Self {
            generator_stack: Vec::new(),
            resume_stack: Vec::new(),
            class_instances: self.class_instances.clone(),
            assertion_table: Vec::new(),
            out_hint: None,
            goal_filter: None,
            root_answer: None,
        }
    }
}

fn uncons<T: Clone>(xs: &List<T>) -> Option<(T, List<T>)> {
    xs.head().map(|x| (x.clone(), xs.tail()))
}

/// [`Synth::synth`] 的完整结果：把「搜索穷尽仍无实例」与「预算截断 / 内部
/// 不变量破坏」分开——它们都不产出实例，但诊断含义不同（后两者不能报成
/// "no matching instance"）。`Option` 形态的入口留给只关心"有无解"的既有
/// 调用方；需要诚实区分原因的调用方（`Infer::solve_trait`）走
/// [`Synth::synth_goal_outcome`]。
#[derive(Debug, Clone)]
pub enum SynthOutcome {
    /// 找到根目标的答案（实例名）。
    Solved(Span<SmolStr>),
    Failed(SynthFailure),
}

/// 求解失败的**原因分档**：`NoSolution` 是"搜索穷尽、确实没有实例"，
/// 另两档是"没能把搜索走完"——调用方必须区分（否则会把"算不完"报成
/// "没有匹配实例"）。`SynthOutcome` 用 `Solved | Failed` 两态包装，让
/// 处理失败原因的 `match` 对成功臂保持穷尽性、无需 `unreachable!`。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SynthFailure {
    /// 搜索穷尽（generator / resume 栈都空）仍无解：确实没有可用实例。
    NoSolution,
    /// effort 上限（1000 步）触顶：循环实例链或超大搜索树，搜索树没走完，
    /// 结果不可信——不能报成"没有实例"，更不能 panic（LSP 常驻进程）。
    BudgetExhausted,
    /// 求解器内部不变量破坏（resume 项没有待解子目标）。显式上报，不 panic，
    /// 也不冒充"没有实例"。
    InvariantBroken,
}

impl Synth {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn new_trait(&mut self, name: String) {
        self.class_instances.insert(name, vec![]);
    }

    pub fn impl_trait_for(&mut self, trait_name: String, instance: Instance) {
        self.class_instances
            .entry(trait_name)
            .or_default()
            .push(instance);
    }

    /// 用实例的**声明实参**具体化 trait 参数（2026-12-09，旧 L13a 修法回移植）。
    ///
    /// `trait_wrap` 过去给 Self 之外的 trait 参数一律填空通配，于是方法签名里提到
    /// 这些参数的绑定器类型仍是未解 meta（`x : ?T` ⇒ `x.f` 报 cannot project）。
    /// 这里对每个候选实例把 `recv` 与断言第 1 实参做一阶匹配，成功则用替换把其余
    /// 实参**具体化**（未绑定位退回通配）；返回值与实例断言实参同长（含第 1 位 = recv）。
    /// 按**接收者**匹配的实例数（只看第 1 实参）。
    ///
    /// `instantiate_for` 用它守住一条语义：**接收者不能唯一确定实例时不得具体化**。
    /// 反例见 `CaseEq[B]`：`UInt[width]` 同时有 `CaseEq[UInt[width]]` / `CaseEq[Nat]` /
    /// `CaseEq[CaseDefault]` 三个实例，B 由**调用处实参**决定而不是接收者；
    /// 若按接收者硬选第一个实例，B 会被定成 `UInt[2]`，随后 `default`（`CaseDefault`）
    /// 检查报 `can not unify UInt[2] == CaseDefault`（24-verilog-practice 的 vAlu）。
    pub fn receiver_match_count(&self, trait_name: &str, recv: &Val) -> usize {
        let Some(instances) = self.class_instances.get(trait_name) else { return 0 };
        instances
            .iter()
            .filter(|inst| {
                let mut subst = SmallSubst::default();
                inst.assertion
                    .arguments
                    .first()
                    .map(|first| Self::val_match(recv, first, &mut subst))
                    .unwrap_or(false)
            })
            .count()
    }

    pub fn instantiate_for(&self, trait_name: &str, recv: &Val, wildcard: &Val) -> Option<Vec<Val>> {
        // 接收者能匹配多个实例 ⇒ 无法据它具体化 trait 其余参数（见上面的反例）。
        if self.receiver_match_count(trait_name, recv) > 1 {
            return None;
        }
        let instances = self.class_instances.get(trait_name)?;
        for inst in instances {
            let args = &inst.assertion.arguments;
            let Some((first, rest)) = args.split_first() else {
                continue;
            };
            let mut subst = SmallSubst::default();
            if !Self::val_match(recv, first, &mut subst) {
                continue;
            }
            let mut out = Vec::with_capacity(args.len());
            out.push(recv.clone());
            for pat in rest {
                out.push(Self::subst_instance_arg(pat, &subst).unwrap_or_else(|| wildcard.clone()));
            }
            // 还有通配（未绑定的实例 rigid）就换下一个实例：通配不能进 quote
            // （`quote` 会 force 它，`MetaVar(u32::MAX)` 在 meta 表里越界）。
            if out.iter().any(|v| matches!(v, Val::Flex(m, _) if m.0 == u32::MAX)) {
                continue;
            }
            return Some(out);
        }
        None
    }

    /// 把实例模式里的裸 Rigid 依替换具体化；未绑定 / 无法走查的形态返回 None。
    fn subst_instance_arg(v: &Val, subst: &SmallSubst) -> Option<Val> {
        match v {
            Val::Rigid(x, sp) if sp.is_empty() => subst.get(&x.0).cloned(),
            Val::Rigid(..) => None,
            Val::Sum(n, params, cases) => {
                let mut ps = Vec::with_capacity(params.len());
                for (nm, val, ty, i) in params.iter() {
                    ps.push((
                        nm.clone(),
                        std::rc::Rc::new(Self::subst_instance_arg(val, subst)?),
                        std::rc::Rc::new(Self::subst_instance_arg(ty, subst)?),
                        *i,
                    ));
                }
                Some(Val::Sum(n.clone(), std::rc::Rc::new(ps), cases.clone()))
            }
            Val::SumCase { typ, case_name, datas } => {
                let mut ds = Vec::with_capacity(datas.len());
                for (nm, val, i) in datas.iter() {
                    ds.push((nm.clone(), std::rc::Rc::new(Self::subst_instance_arg(val, subst)?), *i));
                }
                Some(Val::SumCase {
                    typ: std::rc::Rc::new(Self::subst_instance_arg(typ, subst)?),
                    case_name: case_name.clone(),
                    datas: std::rc::Rc::new(ds),
                })
            }
            Val::U(_) | Val::LiteralType | Val::LiteralIntro(_) => Some(v.clone()),
            _ => None,
        }
    }

    /// 期望类型定向派的**实例过滤**（2026-12-09）：实例断言第 1 实参与 `recv`
    /// 一阶匹配得到替换后，out 位代入的声明值必须与 `expected` 再匹配一次。
    /// 兜底实例（`impl[T] Into[T] for T`）的 out 位与 self 同源，代入后 = recv
    /// ≠ expected，自然被排除；具体实例的 out 位代入后 = expected ✓。
    pub fn out_param_candidate(&self, inst: &Instance, recv: &Val, expected: &Val, out_mask: &[bool]) -> bool {
        let full = &inst.full_arguments;
        if full.len() != out_mask.len() {
            return false;
        }
        let mut subst = SmallSubst::default();
        if !Self::val_match(recv, &full[0], &mut subst) {
            return false;
        }
        for (i, is_out) in out_mask.iter().enumerate().skip(1) {
            if !*is_out {
                continue;
            }
            let Some(concrete) = Self::subst_instance_arg(&full[i], &subst) else {
                return false;
            };
            let mut s2 = SmallSubst::default();
            if !Self::val_match(expected, &concrete, &mut s2) {
                return false;
            }
        }
        true
    }

    /// 带期望类型过滤的求解入口：只对**根目标**的实例集合做 out 位过滤。
    pub fn synth_hinted(&mut self, assertion: Assertion, out_mask: &[bool], expected: &Val) -> Option<Span<SmolStr>> {
        match self.synth_hinted_outcome(assertion, out_mask, expected) {
            SynthOutcome::Solved(a) => Some(a),
            SynthOutcome::Failed(_) => None,
        }
    }
    /// 与 `synth_hinted` 同一 out-hint 过滤，但保留失败原因（`trait_wrap`
    /// 用它把预算耗尽报成诚实的求解失败，而不是"has no object"）。
    pub fn synth_hinted_outcome(
        &mut self,
        assertion: Assertion,
        out_mask: &[bool],
        expected: &Val,
    ) -> SynthOutcome {
        self.out_hint = Some((out_mask.to_vec(), expected.clone()));
        let r = self.synth_outcome(assertion);
        self.out_hint = None;
        r
    }
    /// 根目标全实参（含 out 位）过滤的求解入口：实例过滤与 L13 reference
    /// solve_trait Phase1 同口径——out 位 Flex 跳过，其余位（含具体 out）逐一
    /// val_match；这样 `Into[UInt[8]] for MuxExpr[UInt[8]]` 不会被恒等毯式
    /// 实例（O=Self）误选，`Add[Nat, UInt]` 也能按 T 实参区分。
    pub fn synth_goal(&mut self, assertion: Assertion, full_args: Vec<Val>, out_mask: &[bool]) -> Option<Span<SmolStr>> {
        match self.synth_goal_outcome(assertion, full_args, out_mask) {
            SynthOutcome::Solved(a) => Some(a),
            SynthOutcome::Failed(_) => None,
        }
    }
    /// 与 `synth_goal` 同一候选过滤，但保留完整结果（`NoSolution` /
    /// `BudgetExhausted` / `InvariantBroken`）。`Infer::solve_trait` 用它
    /// 把预算耗尽报成"`求解超出预算`"而不是"没有匹配实例"。
    pub fn synth_goal_outcome(
        &mut self,
        assertion: Assertion,
        full_args: Vec<Val>,
        out_mask: &[bool],
    ) -> SynthOutcome {
        self.goal_filter = Some((full_args, out_mask.to_vec()));
        let r = self.synth_outcome(assertion);
        self.goal_filter = None;
        r
    }
    /// 与 synth_goal 同一过滤口径的候选计数（调用方用它判断 out 位仍
    /// Flex 且有多个候选时应继续等待约束）。
    pub fn goal_candidate_count(&self, trait_name: &str, full_args: &[Val], out_mask: &[bool]) -> usize {
        self.class_instances
            .get(trait_name)
            .map(|insts| insts.iter().filter(|i| Self::goal_instance_matches(i, full_args, out_mask)).count())
            .unwrap_or(0)
    }
    fn goal_instance_matches(inst: &Instance, full_args: &[Val], out_mask: &[bool]) -> bool {
        if inst.full_arguments.len() != full_args.len() {
            return false;
        }
        let mut subst = SmallSubst::default();
        for (i, (g, pat)) in full_args.iter().zip(inst.full_arguments.iter()).enumerate() {
            if out_mask.get(i).copied().unwrap_or(false) && matches!(g, Val::Flex(..)) {
                continue;
            }
            if !Self::val_match(g, pat, &mut subst) {
                return false;
            }
        }
        true
    }
    pub fn clean(&mut self) {
        self.generator_stack.clear();
        self.resume_stack.clear();
        self.assertion_table.clear();
        self.root_answer = None;
    }

    /// First-order structural matching: goal (ground) against instance pattern (may have Rigid vars).
    /// Rigid vars in the pattern are bound to the corresponding goal values via substitution.
    fn val_match(a: &Val, b: &Val, subst: &mut SmallSubst) -> bool {
        //println!("val_match: {:?} {:?}", a, b);
        //println!("------");
        //println!("{:?}", subst.get(&0));
        //println!("--------------------------");
        match (a, b) {
            // Flex (unsolved meta) in either side matches anything
            (Val::Flex(..), _) | (_, Val::Flex(..)) => true,
            // Rigid vars - must be same level with empty spines
            (Val::Rigid(x1, sp1), Val::Rigid(x2, sp2)) if x1 == x2 && sp1.is_empty() && sp2.is_empty() => {
                true
            }
            // Rigid var in instance pattern (empty spine) - bind to ground goal value.
            // 单向一阶匹配（对齐 L10/L11 的 `match_typ`，d4c05ea 同族）：
            // 只允许**实例侧** rigid 变量被绑定；目标侧的裸 rigid（调用方的
            // 泛型变量）不得被实例构造子"吃掉"——否则
            // `impl[T] Say for List[T]` 会把泛型目标 `Say[T']` 假匹配成
            // List 实例（目标 rigid 被绑成 `List[..]` 而静默选错实例）。
            // 旧实现的 `| (Val::Rigid(x, sp), _)` 备选即犯此病，已删。
            (_, Val::Rigid(x, sp)) if sp.is_empty() => {
                if let Some(existing) = subst.get(&x.0) {
                    // Already bound - check structural equality with existing binding
                    Self::vals_eq_ground(a, existing)
                } else {
                    subst.insert(x.0, a.clone());
                    true
                }
            }
            // Decl (named types) - must be same name, match spines
            (Val::Decl(x1, sp1), Val::Decl(x2, sp2)) => {
                x1 == x2
                    && sp1.iter().count() == sp2.iter().count()
                    && sp1.iter().zip(sp2.iter()).all(|((v1, i1), (v2, i2))| {
                        i1 == i2 && Self::val_match(v1, v2, subst)
                    })
            }
            // Sum types - same name, match parameters
            (Val::Sum(n1, p1, _), Val::Sum(n2, p2, _)) => {
                n1.data == n2.data
                    && p1.len() == p2.len()
                    && p1.iter().zip(p2.iter()).all(|((_, v1, _, _), (_, v2, _, _))| {
                        Self::val_match(v1, v2, subst)
                    })
            }
            // SumCase - same name, match params
            (
                Val::SumCase { case_name: n1, datas: d1, .. },
                Val::SumCase { case_name: n2, datas: d2, .. },
            ) => {
                n1.data == n2.data
                    && d1.len() == d2.len()
                    && d1.iter().zip(d2.iter()).all(|((_, v1, _), (_, v2, _))| {
                        Self::val_match(v1, v2, subst)
                    })
            }
            // Universe level
            (Val::U(x1), Val::U(x2)) => x1 == x2,
            // LiteralType
            (Val::LiteralType, Val::LiteralType) => true,
            // Obj - same field name, match underlying val and spines
            (Val::Obj(a1, n1, sp1), Val::Obj(a2, n2, sp2)) => {
                n1.data == n2.data
                    && Self::val_match(a1, a2, subst)
                    && sp1.iter().count() == sp2.iter().count()
                    && sp1.iter().zip(sp2.iter()).all(|((v1, i1), (v2, i2))| {
                        i1 == i2 && Self::val_match(v1, v2, subst)
                    })
            }
            _ => false,
        }
    }

    /// Structural equality check on two ground Val values (no substitution needed).
    fn vals_eq_ground(a: &Val, b: &Val) -> bool {
        Self::vals_eq_ground_impl(a, b, &mut FxHashMap::default())
    }

    fn vals_eq_ground_impl(a: &Val, b: &Val, visited: &mut FxHashMap<u32, u32>) -> bool {
        //println!("###### {a:?} ===== {b:?}");
        match (a, b) {
            // Flex（未解 meta）视为等于一切：与 `val_match` 的 Flex 宽放
            // 同一策略（实例匹配容忍未解实参，靠后续 refine），刻意语义。
            (Val::Flex(..), _) | (_, Val::Flex(..)) => true,
            (Val::Rigid(x1, sp1), Val::Rigid(x2, sp2)) => {
                x1 == x2 && sp1.is_empty() && sp2.is_empty()
            }
            (Val::Decl(x1, sp1), Val::Decl(x2, sp2)) => {
                x1 == x2
                    && sp1.iter().count() == sp2.iter().count()
                    && sp1.iter().zip(sp2.iter()).all(|((v1, i1), (v2, i2))| {
                        i1 == i2 && Self::vals_eq_ground_impl(v1, v2, visited)
                    })
            }
            (Val::Sum(n1, p1, _), Val::Sum(n2, p2, _)) => {
                n1.data == n2.data
                    && p1.len() == p2.len()
                    && p1.iter().zip(p2.iter()).all(|((_, v1, _, _), (_, v2, _, _))| {
                        Self::vals_eq_ground_impl(v1, v2, visited)
                    })
            }
            (
                Val::SumCase { case_name: n1, datas: d1, .. },
                Val::SumCase { case_name: n2, datas: d2, .. },
            ) => {
                n1.data == n2.data
                    && d1.len() == d2.len()
                    && d1.iter().zip(d2.iter()).all(|((_, v1, _), (_, v2, _))| {
                        Self::vals_eq_ground_impl(v1, v2, visited)
                    })
            }
            (Val::U(x1), Val::U(x2)) => x1 == x2,
            (Val::LiteralType, Val::LiteralType) => true,
            // **字符串字面量**：实例断言里会成片出现（`ClockDomain.mk("clkA", …)`），
            // 漏掉这条时两个同形值会掉进 `_ => false` ⇒ 判不等——`val_match` 的
            // 「已绑定、比结构相等」分支随之失败，21-crossclock 的 `ccPulse` 实例
            // 匹配正是踩在这里（2026-12-14）。
            (Val::LiteralIntro(x1), Val::LiteralIntro(x2)) => x1.data == x2.data,
            // **基元**（`vtostr` 等）与 **投影**：同样按结构比，别让合法形态掉进兜底。
            (Val::Prim(n1, sp1), Val::Prim(n2, sp2)) => n1 == n2 && sp1.is_empty() && sp2.is_empty(),
            (Val::Obj(o1, f1, sp1), Val::Obj(o2, f2, sp2)) => {
                f1.data == f2.data
                    && Self::vals_eq_ground_impl(o1, o2, visited)
                    && sp1.iter().count() == sp2.iter().count()
                    && sp1.iter().zip(sp2.iter()).all(|((v1, i1), (v2, i2))| {
                        i1 == i2 && Self::vals_eq_ground_impl(v1, v2, visited)
                    })
            }
            (Val::Match(a1, b1, c1, _), Val::Match(a2, b2, c2, _)) => {
                // 分支体也必须一致（L13 同款修复，原 TODO 落地）：只比
                // scrutinee 与 env 长度不健全——同一变量上两个不同函数的
                // 卡住 match 会被判等。同一 def 出现的分支体共享 Rc 指针，
                // 指针相等即可靠地判"同源"；pattern 逐结构比较。
                Self::vals_eq_ground_impl(a1, a2, visited)
                    && b1.len() == b2.len()
                    && c1.len() == c2.len()
                    && c1.iter().zip(c2.iter()).all(|((p1, t1), (p2, t2))| {
                        p1 == p2
                    })
            }
            _ => false,
        }
    }

    fn try_answer(&mut self, subgoal: &Assertion, answer: &Assertion) -> bool {
        if subgoal.name != answer.name {
            return false;
        }
        if subgoal.arguments.len() != answer.arguments.len() {
            return false;
        }
        subgoal.arguments.iter().zip(&answer.arguments).all(|(a, b)| Self::vals_eq_ground(a, b))
    }

    fn try_resolve(
        &mut self,
        goal: &Assertion,
        instance: &Instance,
    ) -> Option<(List<Assertion>, Span<SmolStr>)> {
        // Name must match
        if goal.name != instance.assertion.name {
            return None;
        }

        // Argument count must match
        if goal.arguments.len() != instance.assertion.arguments.len() {
            return None;
        }

        // Match goal arguments (ground) against instance assertion arguments (may have Rigid vars)
        let mut subst = SmallSubst::default();
        if !goal.arguments.iter()
            .zip(&instance.assertion.arguments)
            .all(|(g_arg, i_arg)| Self::val_match(g_arg, i_arg, &mut subst))
        {
            return None;
        }
        //println!("-----------------");
        //println!("{:?}", goal.arguments);
        //println!("<><><>");
        //println!("{:?}", instance.assertion.arguments);

        // Collect subgoals (dependencies currently always empty)
        let concrete_deps = instance.dependencies.clone();

        Some((concrete_deps, instance.lvl.clone()))
    }

    /// Find an assertion entry in the table by name and argument matching.
    fn find_assertion_entry(&self, target: &Assertion) -> Option<usize> {
        self.assertion_table.iter().position(|(a, _)| {
            if a.name != target.name || a.arguments.len() != target.arguments.len() {
                return false;
            }
            a.arguments.iter().zip(&target.arguments).all(|(x, y)| Self::vals_eq_ground(x, y))
        })
    }

    /// The entry point for the algorithm (option form: only "has answer").
    pub fn synth(&mut self, assertion: Assertion) -> Option<Span<SmolStr>> {
        match self.synth_outcome(assertion) {
            SynthOutcome::Solved(a) => Some(a),
            SynthOutcome::Failed(_) => None,
        }
    }

    /// 完整版入口：保留「无解」「预算耗尽」「内部不变量破坏」的分档。
    /// 旧 `Option` 入口只区分"有解/没解"，调用方若把预算耗尽当成无实例会
    /// 给出错误诊断；`Infer::solve_trait` 用本函数取真实原因。
    pub fn synth_outcome(&mut self, assertion: Assertion) -> SynthOutcome {
        // Insert the "root" goal to be solved.
        self.new_subgoal(&assertion, &Waiter::Root);

        // Viciously terminate on cycles.
        let mut effort = 0;
        loop {
            // Terminate once we find an answer for the root goal（先于预算判：
            // 到达上限的同一步若已拿到答案，应返回答案而不是报预算耗尽）。
            if let Some(root_answer) = &self.root_answer {
                break SynthOutcome::Solved(root_answer.clone());
            }
            effort += 1;
            if effort > 1000 {
                // 预算触顶 = 判不出来（不是"无实例"）。显式分档返回，由调用
                // 方报"求解超出预算"——不再 panic（LSP 常驻进程）。
                break SynthOutcome::Failed(SynthFailure::BudgetExhausted);
            }

            if let Some((consumer_node, answer)) = self.resume_stack.pop() {
                match uncons(&consumer_node.subgoals) {
                    Some((subgoal, remaining)) => {
                        if self.try_answer(&subgoal, &answer) {
                            self.consume(ConsumerNode {
                                goal: consumer_node.goal,
                                subgoals: remaining,
                                lvl: consumer_node.lvl,
                            });
                        } else {
                            continue;
                        }
                    }
                    None => {
                        // 不变量：resume 项只由 `consume` 在为某个**非空**头
                        // subgoal 登记 waiter / 压栈时产生，其 subgoals 必非空。
                        // 走到这里说明求解器状态坏了：显式上报，不 panic，
                        // 也不冒充"没有实例"。
                        break SynthOutcome::Failed(SynthFailure::InvariantBroken);
                    }
                }
            } else if let Some(generator_node) = self.generator_stack.last_mut() {
                if generator_node.index >= generator_node.instances.len() {
                    self.generator_stack.pop();
                } else {
                    let goal = generator_node.goal.clone();
                    let instance = generator_node.instances[generator_node.index].clone();
                    generator_node.index += 1;
                    if let Some((subgoals, lvl)) = self.try_resolve(&goal, &instance) {
                        self.consume(ConsumerNode { goal, subgoals, lvl });
                    }
                }
            } else {
                break SynthOutcome::Failed(SynthFailure::NoSolution);
            }
        }
    }

    fn new_subgoal(&mut self, subgoal: &Assertion, waiter: &Waiter) {
        // Create a table entry for this subgoal.
        self.assertion_table.push((
            subgoal.clone(),
            TableEntry {
                waiters: vec![waiter.clone()],
                answers: vec![],
            },
        ));
        // Find instances to try for this subgoal. 未知 trait 名按"无候选实例"
        // 处理（与 `receiver_match_count` / `instantiate_for` / `goal_candidate_count`
        // 同口径）：这是查表缺失而非不变式，不该 panic；后续 generator 空转
        // 后返回 `NoSolution`，由调用方给出正常诊断。
        let mut instances = self
            .class_instances
            .get(&subgoal.name)
            .cloned()
            .unwrap_or_default();
        // 根目标的实参过滤（全参数候选过滤优先于旧的 out-hint 过滤）。
        if self.generator_stack.is_empty() {
            if let Some((full, mask)) = self.goal_filter.clone() {
                instances.retain(|i| Self::goal_instance_matches(i, &full, &mask));
            } else if let Some((mask, expected)) = self.out_hint.clone() {
                if let Some(recv) = subgoal.arguments.first().cloned() {
                    let kept: Vec<Instance> = instances
                        .iter()
                        .filter(|i| self.out_param_candidate(i, &recv, &expected, &mask))
                        .cloned()
                        .collect();
                    // 注意：out-hint 过滤为空时仍保留未过滤实例（L13b 既有行为）——解码器
                    // `into` 等场景的 out-hint 来自期望值，类型尚未确定时会滤掉唯一合法实例；
                    // 消除空回退已实测导致 hdl-misc-io decoderValueUInt 装载失败。
                    if !kept.is_empty() {
                        instances = kept;
                    }
                }
            }
        }
        // Try instances from the beginning (more specific first).
        let index = 0usize;
        // Always push a generator node.
        self.generator_stack.push(GeneratorNode {
            goal: subgoal.clone(),
            instances,
            index,
        });
    }

    fn consume(&mut self, consumer_node: ConsumerNode) {
        match uncons(&consumer_node.subgoals) {
            None => {
                // Goal is solved - update the assertion table entry
                let answer = consumer_node.goal.clone();
                let answer_lvl = consumer_node.lvl.clone();
                // Find the entry for this goal
                if let Some(idx) = self.find_assertion_entry(&consumer_node.goal) {
                    let entry = &mut self.assertion_table[idx].1;
                    entry.answers.push((answer.clone(), answer_lvl.clone()));
                    let waiters = std::mem::take(&mut entry.waiters);
                    for waiter in &waiters {
                        match waiter {
                            Waiter::Root => self.root_answer = Some(answer_lvl.clone()),
                            Waiter::ConsumerNode(node) => self
                                .resume_stack
                                .push((node.clone(), answer.clone())),
                        }
                    }
                }
            }
            Some((subgoal, _)) => {
                // Look up the subgoal in the assertion table
                if let Some(idx) = self.find_assertion_entry(&subgoal) {
                    // Push existing answers to the resume stack
                    let entry = &mut self.assertion_table[idx].1;
                    let answers = entry.answers.clone();
                    for answer in &answers {
                        self.resume_stack
                            .push((consumer_node.clone(), answer.0.clone()));
                    }
                    entry.waiters.push(Waiter::ConsumerNode(consumer_node));
                } else {
                    self.new_subgoal(&subgoal, &Waiter::ConsumerNode(consumer_node));
                }
            }
        }
    }
}
