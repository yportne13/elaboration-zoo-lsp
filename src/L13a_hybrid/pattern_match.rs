//! 模式匹配编译：把 `match` 的 (模式, 分支体) 列表编译成
//! `Vec<(PatternDetail, Tm)>`，并做覆盖性 / 可达性检查。
//!
//! ## 设计（依赖模式匹配的正向构造）
//!
//! 依赖模式匹配的标准理论（Coquand '92，Cockx & Abel 的 specialization by
//! unification；本层机制对齐 KonjacSource/dpm-nbe 的 explicit
//! substitutions + forcing 方案）：对 scrutinee 类型 `D p̄ ī` 上的构造子
//! 模式 `c`，把构造子返回类型的索引 ū 与头部索引 ī 做一次**特化合一**。
//! 方程解得出 = 分支可达且解就是精化；结构冲突 = 分支不可能（absurd）。
//! 可达性、覆盖性、精化由同一套机制给出。
//!
//! 本实现把该理论映射到 NbE 上，三条纪律：
//!
//! - **模式变量一律刚性**：构造子的所有绑定器（含隐式）各占一个 env 槽、
//!   绑定为 fresh rigid，与运行时 `eval_aux` 的 prepend 严格同序同数。
//!   通配的隐式是"模式变量"而不是存在量词，不再用 fresh meta 充当。
//! - **特化解是显式替换**（`Compiler::sub`，dpm-nbe 的 explicit
//!   substitution）：方程经 `SpecSolve` 解入 σ；"解前构建、解后消费"的
//!   值在读点用 `wrap_sub` 包裹，force 惰性推开。层级、env 槽、运行时
//!   布局一概不动，不存在"改写上下文后已捕获旧上下文的值全部过期"的
//!   错位问题。
//! - **头部精化无条件**：被匹配变量本身也写入 σ（`a := succ t`）。
//!   旧实现按返回类型是否含卡住 match 门控这一步；现在 `force` 会在卡住
//!   match 的 scrutinee 上重试选分支，精化的传播不需要任何门控。
//!
//! 合一只有一套：方程走 `unify(…, Some(&mut SpecSolve))`（可解性显式
//! 穿参），分支体检查走 `unify(…, None)` 常规转换——不得解假设。
//! 逐臂（per-arm）下钻保持用户书写顺序，运行时首匹配 = 用户语义；
//! 通配臂（`case x`）之后的所有臂不可达（**报「分支不可达」**）。

use smol_str::SmolStr;
use crate::parser_lib::{Span, ToSpan};
use std::rc::Rc;

use super::{
    Env, Error, Infer, Lvl, Subst, Tm, Val,
    val_mentions_lvl, wrap_sub,
    cover_at, fmt_path,
    cxt::{Cxt, Decls},
    empty_span,
    parser::syntax::{Icit, Pattern, Raw},
    unification::SpecSolve,
    PatternDetail, PosCover,
};

pub struct Compiler {
    /// 收集所有错误（覆盖缺失 / 分支不可达），一次报全。
    pub errors: Vec<String>,
    /// 臂级错误（走查/特化 / 分支体检查）一次报全（L13 `Compiler::errors` 同口径）。
    /// 首条仍由 compile 的 Err 返回，其余进 `Infer::accumulated_errors` 成独立诊断。
    arm_errors: Vec<Error>,
    pub pats: Vec<(PatternDetail, Tm)>,
    /// 当前精化替换（dpm-nbe 的 explicit substitution）：特化方程的解在
    /// 此累积；"解前构建、解后消费"的值在读点用 `wrap_sub` 包裹，force
    /// 惰性推开。臂边界 / 探测边界回滚 = Rc 指针赋值。
    sub: Rc<Subst>,
    /// 本子句可解的 rigid 层级（入口 bind 槽基线 + 走查中新绑的模式槽）。
    /// 只经 `SpecSolve` 穿参给方程合一；分支体检查走常规转换（spec 缺席），
    /// 不得解假设。
    solvable: Vec<Lvl>,
    /// 嵌套覆盖检查的记账（走查中收集，臂循环结束后统一探测）。顶层
    /// 覆盖检查只遍历 scrutinee 类型的构造子；嵌套 `Con` 字段位置的可达
    /// 性从未被枚举会让非穷尽 match 被静默接受（P0，2026-09-18）。
    /// 两段式：走查中只记 (路径, 字段 Sum)；臂走查**成功后**（特化方程
    /// 已解出、σ 为终态）才提升为带 σ/solvable/lvl 快照的完整记账——
    /// 字段走查时外层方程尚未解出，索引精化不在 σ 里，此时探测会把已
    /// 精化下不可达的构造子误判可达。整臂 Unreachable 时丢弃（其位置
    /// 不产生覆盖义务，语义由"分支不可达"报错承担，v3 回归钉）。
    nested_checks: Vec<NestedCheck>,
    /// 本臂走查中的待提升位置（臂边界结算）。
    pending_pos: Vec<(Vec<(String, usize)>, Val)>,
    /// 当前下钻路径（根到当前字段的 ctor 选择链），臂内 push/pop 平衡。
    cur_path: Vec<(String, usize)>,
    /// 第一条臂级错误对应的源码位置（P10）：`errors` 一次报全，位置取首条，
    /// 供 LSP 把诊断指到出问题的模式上。
    first_span: Option<Span<()>>,
    /// 头部 scrutinee 类型的 `quote` 缓存（**每 match 一次**；按构造子名单的
    /// `Rc` 地址索引）。`walk_con` 给 head 槽绑定时要一个 `a_quote: Rc<Tm>`，
    /// 但同一 match 的所有臂共享同一 `head_ty`——宽 `Sum` 的 quote 是 O(width)，
    /// 逐臂重算会把总量放大成 O(width²)。
    head_ty_quote: Option<(usize, Rc<Tm>)>,
}

/// 取模式的源码位置（用于错误定位）：`Any` 用自身 span，`Con` 用构造子名 span。
fn pat_span(pat: &Pattern) -> Option<Span<()>> {
    match pat {
        Pattern::Any(s, _) => Some(*s),
        Pattern::Con(name, _, _) => Some(Span {
            data: (),
            start_offset: name.start_offset,
            end_offset: name.end_offset,
            path_id: name.path_id,
        }),
        Pattern::Named(n, _) => Some(Span {
            data: (),
            start_offset: n.start_offset,
            end_offset: n.end_offset,
            path_id: n.path_id,
        }),
    }
}

/// 一个嵌套拆分位置的记账：路径 = 根到被拆字段的 (构造子名, 字段下标)
/// 链；`field_sum` 是该字段在记录臂实例化下的 Sum 值；σ/solvable/lvl 是
/// 记录时刻的走查状态快照（延迟探测要在与臂内方程同构的状态下跑）。
struct NestedCheck {
    path: Vec<(String, usize)>,
    field_sum: Val,
    sub: Rc<Subst>,
    solvable: Vec<Lvl>,
    lvl: Lvl,
}

enum Walk {
    Matched(PatternDetail, Cxt),
    Unreachable,
    /// P3：索引方程**无法判定**（卡住的 match 相等性预算耗尽 / fuel 耗尽）
    /// ——既不是可达、也不是矛盾。不产生覆盖义务，但诊断必须与"不可达"分开。
    Undecided,
}

impl Walk {
    fn matched(self) -> Option<(PatternDetail, Cxt)> {
        match self {
            Walk::Matched(d, c) => Some((d, c)),
            Walk::Unreachable | Walk::Undecided => None,
        }
    }
}

/// `unify_indices` 的失败形态：索引方程失败（带三档原因）或内部不变量错误。
enum IndexUnify {
    /// 合一失败：[Absurd] = 确定无解；[Undecided]/[Fuel] = 判不出来。
    Kind(super::UnifyKind),
    /// 构造子/类型形状不合约（内部不变量），不是合一结论。
    Msg(String),
}

impl Compiler {
    pub fn new() -> Self {
        Compiler {
            errors: Vec::new(),
            arm_errors: Vec::new(),
            pats: Vec::new(),
            sub: Rc::new(Subst::default()),
            solvable: Vec::new(),
            nested_checks: Vec::new(),
            pending_pos: Vec::new(),
            cur_path: Vec::new(),
            first_span: None,
            head_ty_quote: None,
        }
    }

    pub fn compile(
        &mut self,
        infer: &mut Infer,
        scrut_ty: Val,
        scrut: Tm,
        arms: &[(Pattern, Raw)],
        cxt: &Cxt,
        expected: Val,
    ) -> Result<(), Error> {
        // 被匹配对象的值（在 match 现场求值）：用于把"被匹配的变量本身"
        // 写入精化替换（见 walk_con 末尾）
        let head_val = infer.eval(cxt.decl(), &cxt.env, &scrut);
        // 编译期间的所有合一共享一个 fuel 池（深层递归防护）
        infer.meta_refuel();
        let head_sum = match infer.force(cxt.decl(), scrut_ty.clone()) {
            s @ Val::Sum(..) => s,
            _ => return Err(Error::new("match 的对象必须是和类型（enum）".to_owned())),
        };
        let ctor_names: Vec<SmolStr> = match &head_sum {
            Val::Sum(_, _, cases) => cases.iter().map(|c| c.data.clone()).collect(),
            _ => unreachable!(),
        };
        // 可解集基线：当前上下文的全部 bind 槽（def 参数 / λ 参数 / 外层
        // 模式变量；嵌套 match 的入口上下文可能带外层精化的 VSub 包裹，
        // bind_slots 解包取 raw 层级）。走查中新绑的模式槽在此基础上追加。
        self.solvable = cxt.bind_slots();
        // 覆盖检查：每个可达构造子必须被某个臂覆盖（通配臂覆盖全部）。
        // 可达性 = 在（meta + σ + 本地可解集）快照回滚下跑一次特化方程
        // （与臂内走查同一套判定）。
        //
        // 性能（U2）：`probe_accessible` 的结果**只**用于"缺构造子"报错；若头部
        // 和类型的每个构造子都已被某个臂覆盖（穷尽 match 的常态），下面的循环
        // 不可能产生任何错误，整轮探测（每 ctor 一次 decl 表快照 + meta 快照 +
        // 特化方程）纯属浪费，直接跳过。判据与循环体完全同源（同一个 `covers`），
        // 不改变判定。
        let ph_on = super::phases::on();
        let g_cover = super::phases::enter(&super::phases::COVER_NS);
        let ctors = head_sum.sum_cases();
        let fully_covered = !ctors.is_empty()
            && ctors
                .iter()
                .all(|c| arms.iter().any(|(pat, _)| covers(pat, &c.data, &ctor_names)));
        if !fully_covered {
            for ctor in ctors {
                if Self::probe_accessible(infer, cxt, cxt.lvl, &head_sum, &ctor, &self.sub, &self.solvable)
                    && !arms
                        .iter()
                        .any(|(pat, _)| covers(pat, &ctor.data, &ctor_names))
                {
                    self.errors
                        .push(format!("match 不完整：缺少构造子 {}", ctor.data));
                }
            }
        }
        drop(g_cover);
        let _g_arms = super::phases::enter(&super::phases::ARMS_NS);
        // 逐臂下钻。一旦出现通配臂（覆盖所有取值），后续臂运行时永远不会被
        // 选中——保持用户顺序的首匹配语义，且被遮蔽的臂报「分支不可达」。
        let mut shadowed = false;
        for (pat, body) in arms {
            if shadowed {
                // 被前面的通配臂遮蔽：运行时永不可达（首匹配语义）。
                // owner 2026-09-20 口径：不可达的臂**报错**（与 Walk::Unreachable
                // 的「分支不可达」同类），不静默跳过。
                if self.first_span.is_none() {
                    self.first_span = pat_span(pat);
                }
                self.errors
                    .push(format!("分支不可达：模式 {} 被前面的通配臂遮蔽", pat.pretty()));
                continue;
            }
            let sub_snap = self.sub.clone();
            let solvable_snap = self.solvable.clone();
            let arm_meta_snap = infer.meta_snapshot();
            let g_walk = super::phases::enter(&super::phases::WALK_NS);
            let walked = self.walk(infer, pat.clone(), scrut_ty.clone(), head_val.clone(), cxt);
            drop(g_walk);
            match walked {
                Err(e) => {
                    // 走查/特化失败：记入臂级错误集合，继续下一条臂（一次报全）。
                    self.pending_pos.clear();
                    self.arm_errors.push(e);
                }
                Ok(Walk::Matched(detail, cxt_arm)) => {
                    // 嵌套位置结算：此刻本臂全部特化方程已解出、σ 为终态，
                    // 字段 Sum 置于 σ 之下再探测才能看到索引精化（如
                    // `Vec[A] (succ n)` 的尾部上 `nil` 不可达）。
                    for (path, field_sum) in std::mem::take(&mut self.pending_pos) {
                        self.nested_checks.push(NestedCheck {
                            path,
                            field_sum,
                            sub: self.sub.clone(),
                            solvable: self.solvable.clone(),
                            lvl: cxt_arm.lvl,
                        });
                    }
                    // 分支体走**常规转换**检查：spec 不穿参，可解性不再需要
                    // "摘走/放回"的编排（旧 pm_solvable_take/set 已随之删除）。
                    // 上下文先置于精化之下（dpm-nbe `subst sub ctx`）：env 槽
                    // 与名字表类型包 VSub，lvl/locals/pruning 不动——
                    // 槽位布局（= 运行时布局）永不漂移，读点 force 展开。
                    let g_headck = super::phases::enter(&super::phases::HEADCK_NS);
                    let g_sub = super::phases::enter(&super::phases::SUBCXT_NS);
                    let cxt_arm = cxt_arm.subst_cxt(&self.sub);
                    drop(g_sub);
                    // 期望类型**重锚**到臂上下文：quote → eval 把其中所有
                    // rigid 引用重定向到臂 env（quote 时 VSub 全部推开——
                    // 精化等式一并烘焙进去）。语义上不重锚也正确（force 惰性
                    // 推开），但值层面只有重锚后，期望里的卡住 match 与
                    // meta 解物化出来的副本才有同样的 env 布局——unify 的
                    // 结构快路径（val_eq）才能命中，否则双方逐层展开不收敛。
                    let g_re = super::phases::enter(&super::phases::REANCHOR_NS);
                    let ret_type = match infer.force(cxt_arm.decl(), wrap_sub(&self.sub, expected.clone())) {
                        t @ Val::Flex(..) => t,
                        t => {
                            let tm = infer.quote(cxt_arm.decl(), cxt_arm.lvl, t);
                            infer.eval(cxt_arm.decl(), &cxt_arm.env, &tm)
                        }
                    };
                    drop(g_re);
                    let g_body = super::phases::enter(&super::phases::BODY_NS);
                    let tm = infer.check(&cxt_arm, body.clone(), ret_type);
                    drop(g_body);
                    match tm {
                        Ok(tm) => {
                            self.pats.push((detail, tm));
                            if is_catch_all(pat, &ctor_names) {
                                shadowed = true;
                            }
                        }
                        Err(e) => {
                            // 分支体错误：失败臂的 Tm 已被丢弃，其试探期间写入的
                            // 部分 meta 解不回滚会污染后续臂的共享隐参——必须回滚。
                            infer.meta_restore(arm_meta_snap);
                            self.arm_errors.push(e);
                        }
                    }
                }
                Ok(Walk::Unreachable) => {
                    // 荒谬臂的嵌套位置不产生覆盖义务：臂本身的"分支不可达"
                    // 报错已承担语义（v3_absurd_nested_pattern_both_errors 钉）
                    self.pending_pos.clear();
                    if self.first_span.is_none() {
                        self.first_span = pat_span(pat);
                    }
                    self.errors
                        .push(format!("分支不可达：模式 {} 与被匹配类型不相容", pat.pretty()));
                }
                Ok(Walk::Undecided) => {
                    // P3：判不出可达性 ≠ 不可达。不产生覆盖义务，但文案必须
                    // 区分"矛盾"与"算不出来"——对齐 dpm 的 `UnifyRes::UIDK`
                    // 与 Agda 的 "I am not sure if there should be a pattern …"。
                    // 触发面不止卡住 match：rename/invert/solve 失败（作用域越界、
                    // 剪枝失败）也归到这一档。
                    // 本臂不检查分支体（与不可达臂同处置）。
                    self.pending_pos.clear();
                    if self.first_span.is_none() {
                        self.first_span = pat_span(pat);
                    }
                    self.errors.push(format!(
                        "无法判定：模式 {} 的索引方程无法判定（卡住的相等性，或无法解出替换/rename）",
                        pat.pretty()
                    ));
                }
            }
            // 臂边界：回滚本臂的精化替换（O(1) 指针赋值）。本臂解出的
            // meta 不回滚（分支体 Tm 引用着它们，且解在 rename 时已把精化
            // "烘焙"为无 def 形式）。solvable 同步回滚：上一臂多绑的槽若
            // 残留，会让后续臂特化方程中的瞬态 rigid（Λ 下钻产生的、超出
            // 本臂槽位的层级）被误判为可解——臂序依赖的可达性漂移
            // （stale-solvable 污染，zz_stale_solvable_* 回归钉）。
            self.sub = sub_snap;
            self.solvable = solvable_snap;
            self.cur_path.clear();
        }
        drop(_g_arms);
        // 臂级错误（走查 / 特化 / 分支体）一次性报全：首条照常 Err 返回，其余进
        // `infer.accumulated_errors`，由 LSP 文件轮 drain 成独立诊断（L13
        // `Compiler::compile` + caller 的同一分工）。有臂级错误时不再做嵌套
        // 覆盖探测（错误优先，与 L13 一致）。
        if !self.arm_errors.is_empty() {
            let mut errs = std::mem::take(&mut self.arm_errors).into_iter();
            let first = errs.next().expect("arm_errors nonempty");
            infer.accumulated_errors.extend(errs);
            return Err(first);
        }
        let _g_nest = super::phases::enter(&super::phases::NEST_NS);
        // 嵌套位置的覆盖检查（沿模式下钻逐节点）：每条记账在记录臂的
        // 实例化（σ/solvable/lvl 快照）下探测字段 Sum 的可达构造子；
        // 覆盖集 = 已走查臂的 PatternDetail 沿路径的结构贡献（var/Any =
        // 全覆盖；祖先异 ctor = 不可达该位置；同 ctor 前缀 = 贡献其末端
        // 构造子）。可达集取各记账臂探测的并集（保守：任一臂实例化下
        // 可达的构造子都要求被覆盖）。荒谬臂 / 被遮蔽臂不在 pats 里，
        // 天然不贡献覆盖——与运行时首匹配结构语义一致。
        let mut reported = std::collections::HashSet::new();
        for nc in std::mem::take(&mut self.nested_checks) {
            // 字段 Sum 置于记录臂的终态 σ 之下再 force：索引精化（如尾部
            // 长度 l := succ n）在 σ 里，推开后的 Sum 才是探测该用的类型
            let field_sum = match infer.force(cxt.decl(), wrap_sub(&nc.sub, nc.field_sum.clone())) {
                s @ Val::Sum(..) => s,
                _ => continue,
            };
            for ctor in field_sum.sum_cases() {
                if !Self::probe_accessible(
                    infer,
                    cxt,
                    nc.lvl,
                    &field_sum,
                    &ctor,
                    &nc.sub,
                    &nc.solvable,
                ) {
                    continue;
                }
                let covered = self.pats.iter().any(|(d, _)| match cover_at(d, &nc.path) {
                    PosCover::All => true,
                    PosCover::Ctor(n) => n == ctor.data,
                    PosCover::None => false,
                });
                if !covered && reported.insert((nc.path.clone(), ctor.data.clone())) {
                    self.errors.push(format!(
                        "match 不完整：模式位置 {} 缺少构造子 {}",
                        fmt_path(&nc.path),
                        ctor.data
                    ));
                }
            }
        }
        drop(_g_nest);
        if self.errors.is_empty() {
            Ok(())
        } else {
            // P10：文案不变（Display 只打文案），附加首条模式错误的 span
            Err(Error(self.errors.join("\n"), self.first_span))
        }
    }

    /// 构造子可达性探测：在（meta + σ + 本地可解集）快照回滚下跑一次特化
    /// 方程。探测不产生真槽——构造子绑定器用超出上下文的 scratch 层级
    /// 实例化（同为刚性、同可被方程解出，探测状态全在本地，弃掉即回滚）。
    /// 成功 = 该构造子可能出现在头部类型的值里；结构冲突
    /// （`Vec[A] zero` 上不可能有 `cons`）= absurd。
    /// `lvl` 显式穿参：顶层探测传入口 `cxt.lvl`；嵌套位置的延迟探测传
    /// 记账时的臂内层级（scratch 层级必须落在该臂全部真槽之外）。
    fn probe_accessible(
        infer: &mut Infer,
        cxt: &Cxt,
        lvl: Lvl,
        head_sum: &Val,
        ctor: &Span<SmolStr>,
        init_sub: &Rc<Subst>,
        base_solvable: &[Lvl],
    ) -> bool {
        let (sum_name, impl_vals) = match head_sum {
            Val::Sum(name, params, _) => (
                name,
                params
                    .iter()
                    .filter(|(_, _, _, i)| *i == Icit::Impl)
                    .map(|(_, v, _, _)| v.as_ref().clone())
                    .collect::<Vec<_>>(),
            ),
            _ => return false,
        };
        let entry = match cxt.decl_get(&format!("{}.{}", sum_name.data, ctor.data)) {
            Some(e) => e,
            None => return false,
        };
        // 每个探测独立充值：多构造子枚举的逐 ctor 探测不互相挤占共享池
        // （探测本身回滚，只有燃料单向消耗——前置时深负载下后探的 ctor
        // 会假 absurd，与臂内方程的判定不同步）。孪生版同点充值。
        infer.meta_refuel();
        let snap = infer.meta_snapshot();
        // 性能（U1）：`probe_accessible` 只读 decl 表，借用即可；旧实现
        // `cxt.decl().clone()` 是整张 `Decls` 的克隆（重建哈希桶 + 逐条
        // `SmolStr`/`Rc` 递增），每 (match × 构造子) 一次 ⇒ O(matches×ctors×D)。
        let mut solvable = base_solvable.to_vec();
        let sub = init_sub.clone();
        let mut ty = entry.ty.clone();
        let mut impl_idx = 0;
        let mut scratch = 0u32;
        let ok = loop {
            match infer.force(cxt.decl(), wrap_sub(&sub, ty.clone())) {
                Val::Pi(_, _, _, closure) => {
                    let u = if impl_idx < impl_vals.len() {
                        let v = impl_vals[impl_idx].clone();
                        impl_idx += 1;
                        v
                    } else {
                        let l = Lvl(lvl.0 + scratch);
                        scratch += 1;
                        solvable.push(l);
                        Val::vvar(l)
                    };
                    ty = infer.closure_apply(cxt.decl(), &closure, u);
                }
                ret => {
                    let ret_sum = match infer.force(cxt.decl(), wrap_sub(&sub, ret)) {
                        s @ Val::Sum(..) => s,
                        _ => break false,
                    };
                    break {
                        let mut spec = SpecSolve {
                            solvable: &solvable,
                            acc: sub.clone(),
                        };
                        // P3：只有**结构矛盾**才判不可达；"无法判定"与 fuel
                        // 耗尽按可达处理（保守地要求覆盖）。反方向（判不可达 →
                        // 覆盖检查放过该构造子）会让非穷尽 match 被静默接受。
                        match Self::unify_indices(
                            infer, cxt, lvl, &mut spec, head_sum, &ret_sum, &ctor.data,
                        ) {
                            Ok(()) => true,
                            Err(IndexUnify::Kind(k)) => k != super::UnifyKind::Absurd,
                            Err(IndexUnify::Msg(_)) => true,
                        }
                    };
                }
            }
        };
        infer.meta_restore(snap);
        ok
    }

    /// 特化方程：头部 Sum 的参数（含索引）与构造子返回 Sum 的参数逐槽合一，
    /// **头部一侧在前**——两侧都是可解变量时解的方向是"头部变量 := 构造子
    /// 侧值"（即"老的变量 := 新的变量"，与上下文顺序一致）。解累积进
    /// `spec.acc`（调用方以当前 σ 作种子，方程后取回新 σ）；方程两侧由
    /// unify 入口置于 acc 之下解释（`subst ɑ vs` 的惰性等价物），无需在此
    /// 预包裹。
    fn unify_indices(
        infer: &mut Infer,
        cxt: &Cxt,
        lvl: Lvl,
        spec: &mut SpecSolve<'_>,
        head_sum: &Val,
        ret_sum: &Val,
        ctor: &str,
    ) -> Result<(), IndexUnify> {
        let (hp, rp) = match (head_sum, ret_sum) {
            (Val::Sum(_, p1, _), Val::Sum(_, p2, _)) => (p1, p2),
            _ => return Err(IndexUnify::Msg(format!("构造子 {ctor} 的返回类型不是和类型"))),
        };
        if hp.len() != rp.len() {
            return Err(IndexUnify::Msg(format!(
                "构造子 {ctor} 与被匹配类型的参数数不一致"
            )));
        }
        for (a, b) in hp.iter().zip(rp.iter()) {
            // P3：每个方程独立记录失败原因。任一处"判不出 / 预算耗尽"都
            // 说明整组方程不是**结构矛盾**——调用方据此报"无法判定"而非
            // "不相容（分支不可达）"（对齐 dpm 的 `UnifyRes::UIDK`）。
            infer.reset_unify_kind();
            // 卡住 match 比较次数预算按"每方程一份"重置（与孪生版每次
            // `unify_iter` 调用一份同口径，review R3/R8）。
            infer.reset_match_cmp_budget();
            if infer
                .unify(
                    cxt.decl(),
                    lvl,
                    cxt,
                    a.1.as_ref().clone(),
                    b.1.as_ref().clone(),
                    Some(spec),
                )
                .is_err()
            {
                return Err(IndexUnify::Kind(infer.unify_kind()));
            }
        }
        Ok(())
    }

    fn walk(
        &mut self,
        infer: &mut Infer,
        pat: Pattern,
        head_ty: Val,
        head_val: Val,
        cxt: &Cxt,
    ) -> Result<Walk, Error> {
        match pat {
            Pattern::Any(span, _) => {
                let lvl = cxt.lvl;
                let cxt = cxt.bind(
                    span.map(|_| SmolStr::new("_")),
                    Rc::new(infer.quote(cxt.decl(), cxt.lvl, head_ty.clone())),
                    head_ty,
                );
                self.solvable.push(lvl);
                Ok(Walk::Matched(PatternDetail::Any(span), cxt))
            }
            Pattern::Con(name, subs, _) => self.walk_con(infer, name, subs, head_ty, head_val, cxt),
            // 顶层出现名参：只是「这个名字的隐式实参」的外壳，按内层走
            Pattern::Named(_, p) => self.walk(infer, (*p).clone(), head_ty, head_val, cxt),
        }
    }

    /// 下钻一个构造子模式。槽位纪律：**每个绑定器一个槽，先绑定后下钻**——
    /// 构造子 Pi 链上每个绑定器都在当前 `cxt.lvl` 处绑定为 fresh rigid
    /// （枚举隐式参数除外：用头部 Sum 的实参实例化，不产生槽），然后按
    /// icit 对齐用户子模式继续下钻。嵌套 Con 模式由子 walk_con 入口绑自己的
    /// head 槽（槽值即本字段的实例化 rigid u），编译期绑定、运行时
    /// prepend、bind_count 三方同序同数。
    ///
    /// 读点纪律：telescope / 域 / 头值等"解前构建"的值，消费点用当前 σ
    /// 包裹（`wrap_sub`）——本 walk_con 及嵌套子模式的方程解出后，后续
    /// 读点经 force 推开看到解（dpm-nbe 的"剩余 telescope 置于解之下"）。
    fn walk_con(
        &mut self,
        infer: &mut Infer,
        name: Span<SmolStr>,
        subs: Vec<Pattern>,
        head_ty: Val,
        head_val: Val,
        cxt: &Cxt,
    ) -> Result<Walk, Error> {
        let head_sum = match infer.force(cxt.decl(), wrap_sub(&self.sub, head_ty.clone())) {
            s @ Val::Sum(..) => s,
            _ => {
                // 非和类型头部：只能当变量绑定
                if !subs.is_empty() {
                    return Err(Error::new(format!(
                        "`{}` 不是构造子，不能带子模式解构",
                        name.data
                    )));
                }
                let lvl = cxt.lvl;
                if infer.lsp_collect {
                    infer.push_hover(
                        cxt,
                        name.to_span(),
                        name.to_span(),
                        head_ty.clone(),
                    );
                }
                let cxt = cxt.bind(
                    name.clone(),
                    Rc::new(infer.quote(cxt.decl(), cxt.lvl, head_ty.clone())),
                    head_ty,
                );
                self.solvable.push(lvl);
                return Ok(Walk::Matched(PatternDetail::Bind(name), cxt));
            }
        };
        let (sum_name, sum_params, cases) = match &head_sum {
            Val::Sum(name, params, cases) => (name, params, cases),
            _ => unreachable!(),
        };
        let is_ctor = cases.iter().any(|c| c.data == name.data);
        if !is_ctor {
            // 不是该类型的构造子 → 变量绑定
            if !subs.is_empty() {
                return Err(Error::new(format!(
                    "`{}` 不是 {} 的构造子，不能带子模式解构",
                    name.data, sum_name.data
                )));
            }
            let lvl = cxt.lvl;
            if infer.lsp_collect {
                infer.push_hover(
                    cxt,
                    name.to_span(),
                    name.to_span(),
                    head_ty.clone(),
                );
            }
            let cxt = cxt.bind(
                name.clone(),
                Rc::new(infer.quote(cxt.decl(), cxt.lvl, head_ty.clone())),
                head_ty,
            );
            self.solvable.push(lvl);
            return Ok(Walk::Matched(PatternDetail::Bind(name), cxt));
        }
        let ctor_key = format!("{}.{}", sum_name.data, name.data);
        let entry = cxt
            .decl_get(&ctor_key)
            .ok_or_else(|| Error::new(format!("找不到构造子 {}.{}", sum_name.data, name.data)))?;
        // 观察面：模式里的构造子 token → 构造子声明（无参构造子给构造子值、
        // 参数化构造子给 Π 签名；def_span 指向 enum 声明里的 case 名）。
        if infer.lsp_collect {
            let hover_val = match &entry.val {
                Val::Lam(..) => entry.ty.clone(),
                _ => entry.val.clone(),
            };
            infer.push_ctor_hover(cxt, name.to_span(), &ctor_key, hover_val);
        }
        // head 槽：Con 模式自身占一槽。运行时 eval_aux 的 Con 路径把被匹配值
        // prepend 进 env，三方（编译期绑定 / 运行时 prepend / bind_count）
        // 同序同数。
        let lvl = cxt.lvl;
        // head 槽的 `a_quote` 只被 `fresh_meta` 的 `close_ty` 消费（多数走查一次都
        // 用不到），但它是急求值的；同一 match 的所有臂共享同一 `head_ty`，
        // 按构造子名单的 `Rc` 地址缓存一次即可（宽 `Sum` 的 quote 是 O(width)）。
        let key = Rc::as_ptr(cases) as usize;
        let head_quote = match &self.head_ty_quote {
            Some((k, tm)) if *k == key => Rc::clone(tm),
            _ => {
                let tm = Rc::new(infer.quote(cxt.decl(), cxt.lvl, head_ty.clone()));
                self.head_ty_quote = Some((key, Rc::clone(&tm)));
                tm
            }
        };
        let mut cxt = cxt.bind(
            empty_span(SmolStr::new(format!("_{}", name.data))),
            head_quote,
            head_ty,
        );
        self.solvable.push(lvl);
        let mut ty = entry.ty.clone();
        let impl_vals: Vec<Val> = sum_params
            .iter()
            .filter(|(_, _, _, i)| *i == Icit::Impl)
            .map(|(_, v, _, _)| (**v).clone())
            .collect();
        let mut impl_idx = 0;
        let mut sub_queue: Vec<Pattern> = subs;
        let mut details: Vec<PatternDetail> = Vec::new();
        // 构造子自身绑定器的值（写入头部精化时用）
        let mut ctor_datas: Vec<(super::VSpan, Rc<Val>, Icit)> = Vec::new();
        let ret = loop {
            match infer.force(cxt.decl(), wrap_sub(&self.sub, ty)) {
                Val::Pi(bname, bicit, dom, closure) => {
                    let dom = (*dom).clone();
                    if impl_idx < impl_vals.len() {
                        // 枚举隐式参数：不产生模式槽
                        let u = impl_vals[impl_idx].clone();
                        impl_idx += 1;
                        ty = infer.closure_apply(cxt.decl(), &closure, u);
                        continue;
                    }
                    // 用户子模式对齐：**先按名字**（特性 #15 的 `[name = p]`），
                    // 再按 icit 位置。隐式绑定器可以缺省（自动通配）；显式绑定器
                    // 必须提供。
                    let named_idx = sub_queue.iter().position(|p| {
                        matches!(p, Pattern::Named(n, _) if n.data == bname.data)
                    });
                    let sub = if let Some(idx) = named_idx {
                        Some(sub_queue.remove(idx))
                    } else {
                        // 有名字的子模式但都不是这个绑定器的名字 ⇒ 留给后续绑定器
                        // （乱序写法 `[B=q, A=p]` 在这里靠名字命中，不会错位）
                        match bicit {
                            Icit::Impl => {
                                let matches_impl = sub_queue
                                    .first()
                                    .map(|p| {
                                        !matches!(p, Pattern::Named(..))
                                            && p.get_icit() == Icit::Impl
                                    })
                                    .unwrap_or(false);
                                if matches_impl {
                                    Some(sub_queue.remove(0))
                                } else {
                                    None
                                }
                            }
                            Icit::Expl => match sub_queue.first() {
                                Some(p) if p.get_icit() == Icit::Expl => {
                                    Some(sub_queue.remove(0))
                                }
                                _ => {
                                    return Err(Error::new(format!(
                                        "构造子 {} 缺少字段 {} 的模式",
                                        name.data, bname.data
                                    )))
                                }
                            },
                        }
                    };
                    // 绑定器的"值"：一律 fresh rigid（模式变量，可被特化方程解出）
                    let u = Val::vvar(cxt.lvl);
                    let (detail, new_cxt) = match sub {
                        None => {
                            let lvl = cxt.lvl;
                            let dom_v = wrap_sub(&self.sub, dom.clone());
                            let c = cxt.bind(
                                super::tmspan(&bname).map(|n| SmolStr::new(format!("_{n}"))),
                                Rc::new(infer.quote(cxt.decl(), cxt.lvl, dom_v.clone())),
                                dom_v,
                            );
                            self.solvable.push(lvl);
                            (PatternDetail::Any(empty_span(())), c)
                        }
                        Some(Pattern::Any(span, _)) => {
                            let lvl = cxt.lvl;
                            let dom_v = wrap_sub(&self.sub, dom.clone());
                            let c = cxt.bind(
                                span.map(|_| SmolStr::new("_")),
                                Rc::new(infer.quote(cxt.decl(), cxt.lvl, dom_v.clone())),
                                dom_v,
                            );
                            self.solvable.push(lvl);
                            (PatternDetail::Any(span), c)
                        }
                        // 名参外壳（特性 #15）：按内层模式处理（名字已在上面用于对齐）
                        Some(Pattern::Named(_, inner)) => {
                            match self.walk(
                                infer,
                                (*inner).clone(),
                                dom.clone(),
                                u.clone(),
                                &cxt,
                            )? {
                                Walk::Matched(detail, c) => (detail, c),
                                // 不可达/判不出：原样上抛（不要把它当成本层的绑定）
                                other => return Ok(other),
                            }
                        }
                        Some(Pattern::Con(cn, csubs, _)) => {
                            let field_sum =
                                infer.force(cxt.decl(), wrap_sub(&self.sub, dom.clone()));
                            let is_ctor = matches!(&field_sum,
                                Val::Sum(_, _, cases) if cases.iter().any(|c| c.data == cn.data)
                            );
                            if is_ctor {
                                // 解构：子 walk_con 入口绑自己的 head 槽
                                // （槽值即本字段的实例化 rigid u）。同时记一笔
                                // 待提升的嵌套位置（该字段位置沿 ctor 路径的
                                // 可达构造子必须有臂覆盖），臂走查成功后以终
                                // 态 σ 结算（见 compile）。
                                self.pending_pos.push((
                                    {
                                        let mut p = self.cur_path.clone();
                                        p.push((name.data.to_string(), details.len()));
                                        p
                                    },
                                    field_sum.clone(),
                                ));
                                self.cur_path.push((name.data.to_string(), details.len()));
                                // **真实分量优先**（2026-12-10，各层同码）：被匹配值已经
                                // force 成当前构造子的 `Val::SumCase` 时，字段的实际值就是
                                // `head_val.bname`（卡住投影，force 在读点用 `project` 归约）。
                                // 把它当作子模式 walk 的 `head_val`，内层「头部精化」才能把
                                // **真实被匹配变量**（如 `a`）解成构造子值；传占位 rigid `u`
                                // 只会精化占位符（L13a 的 `adder_proof` 基例实测）。`u` 仍用于
                                // ctor_datas（重建精化值时必须用槽位变量，否则成环）。
                                let forced_head =
                                    infer.force(cxt.decl(), wrap_sub(&self.sub, head_val.clone()));
                                let scrut_is_ctor = matches!(
                                    &forced_head,
                                    Val::SumCase { case_name: c, .. } if c.data == name.data
                                );
                                let projected = if scrut_is_ctor {
                                    super::project(&forced_head, &bname)
                                        .map(|p| infer.force(cxt.decl(), p))
                                } else {
                                    None
                                };
                                let field_head = match projected {
                                    Some(p) => p,
                                    // 投影不出来时退回占位 rigid（旧行为）
                                    None => u.clone(),
                                };
                                let walked = self.walk_con(
                                    infer,
                                    cn,
                                    csubs,
                                    dom.clone(),
                                    field_head,
                                    &cxt,
                                )?;
                                self.cur_path.pop();
                                match walked {
                                    Walk::Matched(d, c) => (d, c),
                                    Walk::Unreachable => return Ok(Walk::Unreachable),
                                    Walk::Undecided => return Ok(Walk::Undecided),
                                }
                            } else {
                                if !csubs.is_empty() {
                                    return Err(Error::new(format!(
                                        "`{}` 不是构造子，不能带子模式解构",
                                        cn.data
                                    )));
                                }
                                let lvl = cxt.lvl;
                                let dom_v = wrap_sub(&self.sub, dom.clone());
                                let hover = if infer.lsp_collect {
                                    Some((cn.to_span(), dom_v.clone()))
                                } else {
                                    None
                                };
                                let c = cxt.bind(
                                    cn.clone(),
                                    Rc::new(infer.quote(cxt.decl(), cxt.lvl, dom_v.clone())),
                                    dom_v,
                                );
                                if let Some((sp, ty)) = hover {
                                    infer.push_hover(&c, sp, sp, ty);
                                }
                                self.solvable.push(lvl);
                                (PatternDetail::Bind(cn), c)
                            }
                        }
                    };
                    cxt = new_cxt;
                    details.push(detail);
                    ctor_datas.push((bname.clone(), Rc::new(u.clone()), bicit));
                    ty = infer.closure_apply(cxt.decl(), &closure, u);
                }
                ret => break ret,
            }
        };
        if !sub_queue.is_empty() {
            return Err(Error::new(format!(
                "构造子 {} 的模式多了 {} 个子模式",
                name.data,
                sub_queue.len()
            )));
        }
        // 特化方程：头部索引 ≐ 构造子返回索引。失败 = 分支不可达。
        // spec 以当前 σ 作种子；方程的解累积进 spec.acc，方程后取回为新 σ
        // （臂边界由 compile 的快照回滚）。
        let ret_sum = match infer.force(cxt.decl(), wrap_sub(&self.sub, ret)) {
            s @ Val::Sum(..) => s,
            _ => {
                return Err(Error::new(format!(
                    "构造子 {} 的返回类型不是和类型",
                    name.data
                )))
            }
        };
        let mut spec = SpecSolve {
            solvable: &self.solvable,
            acc: self.sub.clone(),
        };
        let spec_res =
            Self::unify_indices(infer, &cxt, cxt.lvl, &mut spec, &head_sum, &ret_sum, &name.data);
        self.sub = spec.acc;
        match spec_res {
            Ok(()) => {}
            // 真矛盾：分支不可达（旧行为）
            Err(IndexUnify::Kind(super::UnifyKind::Absurd)) => return Ok(Walk::Unreachable),
            // 判不出来：不是矛盾，单独分流（P3）
            Err(IndexUnify::Kind(_)) => return Ok(Walk::Undecided),
            // 内部不变量错误：原样上报
            Err(IndexUnify::Msg(m)) => return Err(Error::new(m)),
        }
        // 头部精化（无条件）：被匹配变量本身写入精化替换。`V a`、`add a zero`
        // 这类依赖被匹配变量的类型，要等 a := zero / a := succ t 之后才能
        // 归约——force 在读点推进 VSub（σ 链逐层推开）。只对"本子句里尚未
        // 精化的变量"做（σ 已有解的不会再以 bare Rigid 出现）。存入的构造
        // 子值用当前 σ 包裹——后续嵌套方程的解经组合链对其保持可见。
        if let Val::Rigid(x, sp) = &infer.force(cxt.decl(), wrap_sub(&self.sub, head_val.clone())) {
            if sp.is_empty() && x.0 < cxt.lvl.0 && self.solvable.contains(x) && !self.sub.has(*x) {
                let ctor_val = Val::SumCase {
                    typ: Rc::new(head_sum.clone()),
                    case_name: super::vspan(name.clone()),
                    datas: Rc::new(ctor_datas),
                };
                // 环守卫（浅 occurs）失败时跳过精化，不阻断分支检查
                if !val_mentions_lvl(&ctor_val, *x) {
                    self.sub = Subst::extend(&self.sub, *x, wrap_sub(&self.sub, ctor_val));
                }
            }
        }
        Ok(Walk::Matched(PatternDetail::Con(name, details), cxt))
    }

    /// 运行时分支选择：按模式首匹配。返回 (分支体, 扩展后的 env)。
    /// 任何 head 都不会 panic——不命中就返回 None，由调用方停成 `Val::Match`。
    /// head 借用传入：构造子值迁 Rc 后 clone 是 O(1)（typ/datas 均为引用
    /// 计数），字段下钻直接透传借用，不再按值深拷贝剩余链。
    ///
    /// eval 借用化（性能评审 P0-1 第 2 步）：分支体以**借用**返回，调用方
    /// `eval(&body)` 不再克隆。分支体在运行时只被原样透传（Any/Bind 直接
    /// 返回、Con 下钻后仍是同一支体——旧实现递归时 `(body.clone(), env)`
    /// 的 body 恒为入参本身），故递归下钻只需返回扩展 env。
    pub fn eval_aux<'a>(
        infer: &Infer,
        decl: &Decls,
        head: &Val,
        env: &Env,
        cases: &'a [(PatternDetail, Tm)],
    ) -> Option<(&'a Tm, Env)> {
        let head = infer.force(decl, head.clone());
        for (pat, body) in cases {
            if let Some(env) = Self::eval_aux_arm(infer, decl, &head, env, pat) {
                return Some((body, env));
            }
        }
        None
    }

    /// 单臂匹配（[`Self::eval_aux`] 的递归体）：head 命中 pat 时返回扩展后
    /// 的 env；分支体由调用方持有，运行时不改写。语义与旧"单元素 cases 的
    /// eval_aux 递归"逐点一致：字段值先 force（对齐旧递归入口的 force），
    /// 构造子身份 / 字段数校验失败即本臂不命中。
    fn eval_aux_arm(
        infer: &Infer,
        decl: &Decls,
        head: &Val,
        env: &Env,
        pat: &PatternDetail,
    ) -> Option<Env> {
        match pat {
            PatternDetail::Any(_) | PatternDetail::Bind(_) => Some(env.prepend(head.clone())),
            PatternDetail::Con(name, subs) => {
                let Val::SumCase {
                    typ,
                    case_name,
                    datas,
                } = head
                else {
                    return None;
                };
                // 构造子名单只在**归一后的类型值**上。`SumCase.typ` 可以是
                // `VSub(Sum, σ)`（`frcs` 对 SumCase 的 typ 槽按纪律包裹——它的
                // 索引参数会引用已解层级），此时裸看 `typ` 得不到 Sum，臂永远
                // 不命中、match 静默卡住。名单本身 σ-不变（同 `Val::Sum` 的
                // `cases` 槽），归一只是穿过包裹看到它，不放宽任何判定。
                // （与 L13a 同一处回传；L13 arena 孪生按 index 派发，无此形态。）
                let typ = infer.force(decl, (**typ).clone());
                let Val::Sum(_, _, ctor_names) = &typ else {
                    return None;
                };
                let in_type = ctor_names.iter().any(|c| c.data == name.data);
                if in_type && case_name.data == name.data {
                    if subs.len() != datas.len() {
                        return None;
                    }
                    // datas 与子模式按声明序 zip，逐个下钻；先 prepend 被
                    // 匹配值本身（head 槽，编译期 walk_con 入口同序绑定），
                    // 再逐字段 prepend 子模式槽值（编译期字段槽在后）
                    let mut cur = env.prepend(head.clone());
                    for ((_, v, _), sub) in datas.iter().zip(subs.iter()) {
                        // 对齐旧递归入口：字段值 force 前按值传入（ Rc 槽
                        // 与 head 共享，此处深拷贝一次后 force）
                        let v = infer.force(decl, (**v).clone());
                        cur = Self::eval_aux_arm(infer, decl, &v, &cur, sub)?;
                    }
                    Some(cur)
                } else if !in_type {
                    // 不是该类型的构造子名 → 变量模式（保守兼容）
                    Some(env.prepend(head.clone()))
                } else {
                    // 同类型不同构造子 → 本臂不命中
                    None
                }
            }
        }
    }
}

/// 顶层覆盖判定：通配 / 变量模式覆盖一切；Con 只覆盖同名构造子。
fn covers(pat: &Pattern, ctor: &str, ctor_names: &[SmolStr]) -> bool {
    if super::prof::on() {
        super::phases::COVERS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
    match pat {
        Pattern::Any(..) => true,
        Pattern::Named(_, p) => covers(p, ctor, ctor_names),
        Pattern::Con(name, _, _) => !ctor_names.iter().any(|c| c.as_str() == name.data.as_str()) || name.data == ctor,
    }
}

/// 通配臂：覆盖所有取值的臂（其后的臂不可达 → 报「分支不可达」）。
fn is_catch_all(pat: &Pattern, ctor_names: &[SmolStr]) -> bool {
    match pat {
        Pattern::Any(..) => true,
        Pattern::Named(_, p) => is_catch_all(p, ctor_names),
        Pattern::Con(name, subs, _) => subs.is_empty() && !ctor_names.iter().any(|c| c.as_str() == name.data.as_str()),
    }
}

impl Val {
    fn sum_cases(&self) -> Vec<Span<SmolStr>> {
        match self {
            // 名单已是内联 `Span<SmolStr>`：直接 clone。
            Val::Sum(_, _, cases) => cases.iter().cloned().collect(),
            _ => vec![],
        }
    }
}
