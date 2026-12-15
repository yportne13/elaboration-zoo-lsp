//! subst：模式特化的显式替换（`SubstV`/`SubEntryV`/`SUBSTV_ALIVE`）、
//! σ 克隆的跨轮回收（`VSUB_REGS`/`vsub_reclaim`）、读点包裹（`wrap_sub`）、
//! 浅扫描（`mentions_level`）、小栈（`InlineStack`）、穿参状态
//! （`SpecSolve`），以及卡住 match 分支体重求值用的 simpl_decl 旁路缓存。
//! 原 bump_spine_iter.rs 的 "σ 克隆的跨轮回收" 节 + SubstV 定义 +
//! SIMPL_CACHE 块，逐行搬运（2026-09-19 拆分）。

use bumpalo::Bump;
use rustc_hash::FxHashMap;
use std::cell::RefCell;
use std::rc::Rc;

use super::parser::syntax::Icit;

use super::env::Env;
use super::prim::DeclEntryF;
use super::spine::Spine;
use super::syntax::{V, XCell, v_clo_of, v_lvl_of, v_pi_of, v_spine_of, v_tag, v_xcell, v_xcell_of, Tm};

/// 模式特化的解：层级 → 值 的**持久化单链**（参考版 `Subst` 同构；链头 =
/// 最新的解）。仅由模式编译器经 [`SubstV::extend`] / 特化合一的
/// [`SpecSolve::acc`] 构建；`Rc` 共享让臂边界回滚 = 指针赋值、VSub 包裹
/// = O(1)。与旧 `pm_defs` 事实表的对应：`extend` ≙ `pm_solve` + push
/// （链头即最新，查询沿链首个命中 ≙ `rev().find` 取最新），`lookup_hit`
/// ≙ force 读点的查表展开——区别在于解只对**被包裹过的值**可见（读点
/// 显式），不再是全局查找表。
#[derive(Clone, Default)]
pub(crate) struct SubstV {
    head: Option<Rc<SubEntryV>>,
}

struct SubEntryV {
    lvl: u32,
    /// 解的原始值。不预先包裹"更新的解"——读取时 `lookup_hit` 把整条 σ
    /// 包在外面（条件包裹，见其文档），由 force 在读点推开。
    val: V,
    next: Option<Rc<SubEntryV>>,
}

/// 存活的 σ 链条目数（`SubEntryV` 各计 1；头壳 `SubstV` 带 `Clone` derive、
/// 值级复制会破坏计数配对，故不计）。仅为跨轮回收的回归测试提供观察口
/// （[SUBSTV_ALIVE]）；一次原子加减发生在 extend / compose 的分配与 Rc
/// 归零的 Drop 时机，均非热路径。观察泄漏同样有效：arena 克隆泄漏 ⇒ 其
/// head 链的条目引用不归还 ⇒ 计数不回落。
pub(crate) static SUBSTV_ALIVE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

impl Drop for SubEntryV {
    fn drop(&mut self) {
        SUBSTV_ALIVE.fetch_sub(1, std::sync::atomic::Ordering::Relaxed);
    }
}

// --------------------------------------------------------------------------------
// σ 克隆的跨轮回收（2026-09-18，README §7.7 的落地）
// --------------------------------------------------------------------------------
// bump `reset()` 不跑 Drop：arena 内 `XCell::VSub` 持有的 `Rc<SubstV>` 克隆
// 的强引用永不归还，链（及后缀）跨轮慢泄漏。登记表在 [`wrap_sub`] 构造
// 克隆的**同一时刻**记录 `Rc::as_ptr`，轮界（[`Machine::clear_round`]，与
// 三处 `bump.reset()` 严格伴生）逐指针 `Rc::from_raw` + drop。
//
// SAFETY（恰好归还"arena 那一份"强引用，等价于被跳过的 Drop）：
// - 指针在登记到归还之间始终有效：arena 克隆持强引用，外部持有者
//   （`Compiler.sub`、链共享）只会让计数更多，不会提前释放节点；
// - 同一节点被 wrap 多次 = 多个克隆 = 多次登记 = 多次减一，各归还各的；
// - 表外持有者不受影响：归还后节点若仍有引用则继续存活（正常 Rc 语义），
//   归零则连同后缀级联释放（后缀条目有自己的计数与 Drop）；
// - [`vsub_reclaim`] 后表已清空，旧指针不会跨轮重复 drop。
thread_local! {
    static VSUB_REGS: std::cell::RefCell<Vec<*const SubstV>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// 轮界归还 arena 内的全部 σ 克隆（与 `bump.reset()` 伴生）。
pub(super) fn vsub_reclaim() {
    VSUB_REGS.with(|r| {
        for p in r.borrow_mut().drain(..) {
            // SAFETY：见上——p 来自 wrap_sub 登记的 Rc 克隆，本调用归还其
            // arena 份额且仅此一次（表已 drain）。
            drop(unsafe { Rc::from_raw(p) });
        }
    });
}

impl SubstV {
    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.head.is_none()
    }

    /// 命中返回 Some(展开前形态)：解值**不引用**任何已解层级时原样返回
    /// （读点热路径，零分配零 fuel；`mentions_level` 浅扫描）；引用时把
    /// 整条 σ 包在解值外（解值不含 x 自身——occurs 守卫；比该条目更新的
    /// 解恰好借此对解值生效），由 force 在读点推开。未命中 None。
    pub(super) fn lookup_hit<'a>(bump: &'a Bump, spine: &Spine, defs: &[V], sub: &Rc<SubstV>, x: u32) -> Option<V> {
        let mut cur = sub.head.clone();
        while let Some(e) = cur {
            if e.lvl == x {
                return Some(if !mentions_level(spine, defs, e.val, sub) {
                    e.val
                } else {
                    wrap_sub(bump, sub, e.val)
                });
            }
            cur = e.next.clone();
        }
        None
    }

    /// x 是否已有解（旧 `pm_def(x).is_none()` 的否定形式）。
    pub(super) fn has(&self, x: u32) -> bool {
        let mut cur = self.head.clone();
        while let Some(e) = cur {
            if e.lvl == x {
                return true;
            }
            cur = e.next.clone();
        }
        false
    }

    /// 叠加一条解 `x := v`：O(1) cons 到链头（链头 = 最新 ≙ 旧 `pm_def`
    /// 的 `rev().find` 取最新；同键旧条目留在链上但永不命中）。
    pub(super) fn extend(sub: &Rc<SubstV>, x: u32, v: V) -> Rc<SubstV> {
        SUBSTV_ALIVE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Rc::new(SubstV {
            head: Some(Rc::new(SubEntryV {
                lvl: x,
                val: v,
                next: sub.head.clone(),
            })),
        })
    }

    /// 组合：内层 `inner` 先应用、外层 `outer` 后应用。外层条目接到链头
    /// （先被查到 = 覆盖同键，"取最新"语义）。
    pub(super) fn compose(outer: &Rc<SubstV>, inner: &Rc<SubstV>) -> Rc<SubstV> {
        fn cons_all(entry: &Option<Rc<SubEntryV>>, onto: Option<Rc<SubEntryV>>) -> Option<Rc<SubEntryV>> {
            match entry {
                None => onto,
                Some(e) => {
                    SUBSTV_ALIVE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    Some(Rc::new(SubEntryV {
                        lvl: e.lvl,
                        val: e.val,
                        next: cons_all(&e.next, onto),
                    }))
                }
            }
        }
        Rc::new(SubstV {
            head: cons_all(&outer.head, inner.head.clone()),
        })
    }
}

/// 内联容量 N 的小栈（热路径零分配；溢出转 Vec）——参考版 `InlineStack`
/// 同构。深值遍历/结构比较的任务栈在浅结构（绝大多数调用）下完全不碰堆；
/// 溢出（宽 spine / 深链）只多一次 Vec 分配。
pub(super) struct InlineStack<T: Copy, const N: usize> {
    buf: [T; N],
    len: usize,
    spill: Vec<T>,
}

impl<T: Copy, const N: usize> InlineStack<T, N> {
    pub(super) fn with_first(seed: T) -> Self {
        let mut s = InlineStack {
            buf: [seed; N],
            len: 0,
            spill: Vec::new(),
        };
        s.push(seed);
        s
    }
    #[inline]
    pub(super) fn push(&mut self, v: T) {
        if self.len < N {
            self.buf[self.len] = v;
            self.len += 1;
        } else {
            self.spill.push(v);
        }
    }
    #[inline]
    pub(super) fn pop(&mut self) -> Option<T> {
        if let Some(v) = self.spill.pop() {
            return Some(v);
        }
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(self.buf[self.len])
    }
    #[inline]
    pub(super) fn extend<I: IntoIterator<Item = T>>(&mut self, it: I) {
        for v in it {
            self.push(v);
        }
    }
}

/// 解值的浅结构是否引用 σ 的某个已解层级（参考版 `Subst::mentions_level`
/// 同款遍历面）。含闭包 **env 槽**（它们是值，读点会流出）与 Match 的
/// scrutinee/captured env/pending；不含闭包体 / Match 分支体（Tm，求值时
/// 才经 env 读到槽值）。VSub 保守记为引用（已包过 σ 的值再包一层无害）。
/// Flex 只扫 spine。误报只多一次包裹，漏报才会丢精化——宁宽勿窄。
pub(super) fn mentions_level(spine: &Spine, defs: &[V], v: V, sub: &SubstV) -> bool {
    // 迭代实现（2026-09-18，README §7.6）：深值条件包裹的浅扫描按值深度
    // 递归会在万级深度爆栈；工作栈展开与旧递归同一遍历面，存在性判定对
    // 访问顺序不敏感。
    fn push_env(defs: &[V], stack: &mut InlineStack<V, 16>, env: Env<'_>) {
        // 槽序与 env_nth 一致：链段（头 = 最内层）先走，平坦区倒序
        let mut n = env.binds;
        while let Some(e) = n {
            stack.push(e.val);
            n = e.next;
        }
        for k in 0..env.flat_len {
            stack.push(defs[(env.flat_base + env.flat_len - 1 - k) as usize]);
        }
    }
    let mut stack = InlineStack::<V, 16>::with_first(v);
    let mut args: Vec<(V, Icit)> = Vec::new();
    while let Some(v) = stack.pop() {
        match v_tag(v) {
            // Rigid 裸头：该层级已被 σ 解出即引用
            0 => {
                if sub.has(v_lvl_of(v)) {
                    return true;
                }
            }
            2 => {
                let h = v_spine_of(v);
                let hd = spine.spine_head(h);
                match v_tag(hd) {
                    0 => {
                        if sub.has(v_lvl_of(hd)) {
                            return true;
                        }
                    }
                    7 => match v_xcell_of(hd) {
                        XCell::Obj { val, .. } => stack.push(*val),
                        // VSub 保守记为引用（已包过 σ 的值再包一层无害）
                        XCell::VSub { .. } => return true,
                        _ => {}
                    },
                    _ => {}
                }
                args.clear();
                spine.collect_args(h, &mut args);
                stack.extend(args.iter().map(|(a, _)| *a));
            }
            // Flex 裸头 / U / LiteralType / 裸 Decl / Prim（空实参）：无引用
            5 | 3 | 6 => {}
            1 => push_env(defs, &mut stack, v_clo_of(v).env),
            4 => {
                let p = v_pi_of(v);
                stack.push(p.dom);
                push_env(defs, &mut stack, p.env);
            }
            7 => match v_xcell_of(v) {
                // 已被包裹的值保守视为引用（内层结构不再探查）
                XCell::VSub { .. } => return true,
                XCell::Lit(_) | XCell::Decl(_) | XCell::Prim(_) => {}
                XCell::Obj { val, .. } => stack.push(*val),
                XCell::Sum { params, .. } => {
                    stack.extend(params.iter().flat_map(|p| [p.val, p.ty]))
                }
                XCell::SumCase { typ, datas, .. } => {
                    stack.push(*typ);
                    stack.extend(datas.iter().map(|d| d.val));
                }
                XCell::Match {
                    scrutinee,
                    env,
                    pending,
                    ..
                } => {
                    stack.push(*scrutinee);
                    push_env(defs, &mut stack, *env);
                    // pending 走链（存在性扫描，与遍历序无关）
                    let mut pc = *pending;
                    while let Some(c) = pc {
                        stack.push(c.arg.0);
                        pc = c.next;
                    }
                }
            },
            _ => {}
        }
    }
    false
}

/// 传递 occurs：`v` 在 σ 之下是否**经已解层级**提到 `target`（参考版
/// `Subst::occurs_transitive` 同款；P1 孪生跟修）。
///
/// 与 [`mentions_level`] 同一遍历面（含闭包 env 槽 / Match 的 scrutinee+env+
/// pending；不含闭包体与分支体），区别只在前者遇已解 rigid 就返回 true，
/// 这里则**跟随解值**继续扫——这正是 `x := a`、`a := succ x` 两跳环的
/// 检测点。带 2048 步预算，耗尽按「未出现」（宁漏不误杀：误杀会把合法
/// 分支判成不可达）。`VSub` 跟随内层 σ（外层 σ 对该值不再适用）。
pub(super) fn occurs_transitive(
    bump: &Bump,
    spine: &Spine,
    defs: &[V],
    v: V,
    target: u32,
    sub: &Rc<SubstV>,
) -> bool {
    const BUDGET: u32 = 2048;
    let mut budget = BUDGET;
    let mut stack: Vec<(V, Rc<SubstV>)> = vec![(v, sub.clone())];
    let mut args: Vec<(V, Icit)> = Vec::new();

    fn push_env(defs: &[V], stack: &mut Vec<(V, Rc<SubstV>)>, env: Env<'_>, sub: &Rc<SubstV>) {
        let mut n = env.binds;
        while let Some(e) = n {
            stack.push((e.val, sub.clone()));
            n = e.next;
        }
        for k in 0..env.flat_len {
            stack.push((defs[(env.flat_base + env.flat_len - 1 - k) as usize], sub.clone()));
        }
    }

    /// 已解 rigid / 裸头：命中 target ⇒ true；有解 ⇒ 把解值压栈跟随。
    fn visit_rigid(
        bump: &Bump,
        spine: &Spine,
        defs: &[V],
        stack: &mut Vec<(V, Rc<SubstV>)>,
        sub: &Rc<SubstV>,
        lvl: u32,
        target: u32,
    ) -> bool {
        if lvl == target {
            return true;
        }
        if sub.has(lvl) {
            if let Some(hit) = SubstV::lookup_hit(bump, spine, defs, sub, lvl) {
                stack.push((hit, sub.clone()));
            }
        }
        false
    }

    while let Some((v, sub)) = stack.pop() {
        if budget == 0 {
            return false;
        }
        budget -= 1;
        match v_tag(v) {
            0 => {
                if visit_rigid(bump, spine, defs, &mut stack, &sub, v_lvl_of(v), target) {
                    return true;
                }
            }
            2 => {
                let h = v_spine_of(v);
                let hd = spine.spine_head(h);
                match v_tag(hd) {
                    0 => {
                        if visit_rigid(bump, spine, defs, &mut stack, &sub, v_lvl_of(hd), target) {
                            return true;
                        }
                    }
                    7 => {
                        if let XCell::Obj { val, .. } = v_xcell_of(hd) {
                            stack.push((*val, sub.clone()));
                        }
                    }
                    _ => {}
                }
                args.clear();
                spine.collect_args(h, &mut args);
                for (a, _) in args.iter() {
                    stack.push((*a, sub.clone()));
                }
            }
            5 | 3 | 6 => {}
            1 => push_env(defs, &mut stack, v_clo_of(v).env, &sub),
            4 => {
                let p = v_pi_of(v);
                stack.push((p.dom, sub.clone()));
                push_env(defs, &mut stack, p.env, &sub);
            }
            7 => match v_xcell_of(v) {
                XCell::VSub { val, sub: s2 } => stack.push((*val, s2.clone())),
                XCell::Lit(_) | XCell::Decl(_) | XCell::Prim(_) => {}
                XCell::Obj { val, .. } => stack.push((*val, sub.clone())),
                XCell::Sum { params, .. } => {
                    for p in params.iter() {
                        stack.push((p.val, sub.clone()));
                        stack.push((p.ty, sub.clone()));
                    }
                }
                XCell::SumCase { typ, datas, .. } => {
                    stack.push((*typ, sub.clone()));
                    for d in datas.iter() {
                        stack.push((d.val, sub.clone()));
                    }
                }
                XCell::Match { scrutinee, env, pending, .. } => {
                    stack.push((*scrutinee, sub.clone()));
                    push_env(defs, &mut stack, *env, &sub);
                    let mut pc = *pending;
                    while let Some(c) = pc {
                        stack.push((c.arg.0, sub.clone()));
                        pc = c.next;
                    }
                }
            },
            _ => {}
        }
    }
    false
}

/// "解前构建、解后消费"的值的读点纪律：用当前精化替换包裹（O(1) Rc
/// clone + 一次 bump 单元，force 在消费点惰性推开）。σ 为空时零开销直通。
/// 包裹克隆进 arena 的同时登记 [`VSUB_REGS`]——轮界 [`vsub_reclaim`] 补上
/// 被 bump reset 跳过的 Drop（见其 SAFETY 注释）。
#[inline]
pub(super) fn wrap_sub<'a>(bump: &'a Bump, sub: &Rc<SubstV>, v: V) -> V {
    if sub.is_empty() {
        v
    } else {
        let cell = bump.alloc(XCell::VSub {
            val: v,
            sub: sub.clone(),
        });
        // 注册后置：alloc 成功（cell 内 clone 的 +1 已落账）才登记。若注册
        // 在前而 alloc 失败 panic 又被 catch_unwind 捕获，轮界 reclaim 的
        // Rc::from_raw + drop 会按未发生的 +1 过度递减引用计数（评审 P2）
        VSUB_REGS.with(|r| r.borrow_mut().push(Rc::as_ptr(sub)));
        v_xcell(cell)
    }
}

/// 特化合一的进行时状态（参考版 `SpecSolve` 同构）。`solvable` = 本子句
/// 可解的 rigid 层级（模式槽 + 外层 bind 槽基线）；`acc` = 已解出的替换
/// ——编译器的 σ 作种子，方程途中叠加，调用方在方程结束后取走 `acc`
/// 作为新 σ（臂边界回滚 = 恢复快照指针）。
pub(crate) struct SpecSolve<'a> {
    pub(crate) solvable: &'a [u32],
    pub(crate) acc: Rc<SubstV>,
}
// quote/rename 卡住 match 的分支体时用的 decl 表：所有全局值换成指向自身
// 的中性 `Decl`，防止递归定义在求值分支体时被重展开。enum 类型本体的值
// （`Sum`）保持原样——构造子值的 `typ` 槽需要真实的 Sum 值。（参考版
// `simpl_decl` 同款；快版直接克隆表替换 val——与参考版逐条目换值同构，
// 无需给内核加"中性全局"开关。）
//
// [perf] 旁路缓存（README backlog "simpl_decl 版本缓存"项）：卡住 match
// 的 quote/rename/unify 每遇一个 Match 节点就全表重建（O(表) 次 String
// 克隆 + XCell 分配），而同一轮内表内容**只在 decl 边界变化**——单槽
// 旁路缓存以 decl 表实例地址为键，命中直接共享 Rc。失效纪律：
// - 唯一写点 [`decl_insert`] 逐次失效。占位 → 终值是**同键覆盖**（表长
//   不变），len/计数类键不可靠，必须写点失效；
// - 轮界 [`Machine::clear_round`] 失效——缓存条目的 Decl 单元引用**本
//   轮 bump**，跨轮即悬垂（与 `bump.reset()` 伴生，同 [`vsub_reclaim`]
//   纪律）。
// 地址键的安全性：每轮全程只有一张表（`prime_round` 的 `Cxt::empty` 表
// 即轮表，`decl_insert` 平铺覆盖同一 Rc，`fake`/`cxt2` 全是它的克隆），
// 轮界必然清缓存 → 跨轮地址复用不可能命中失效窗口；同轮内 miss 按地址
// 不匹配重建——即便未来出现第二张表也只是放弃复用，不会错误命中。
thread_local! {
    /// 单槽缓存：(decl 表实例地址, 简化表)。失效纪律见 [`simpl_decl`]。
    static SIMPL_CACHE: RefCell<Option<(usize, Rc<FxHashMap<String, DeclEntryF>>)>> =
        const { RefCell::new(None) };
}

/// 失效 [`simpl_decl`] 旁路缓存（decl 写点 / 轮界调用）。
pub(super) fn simpl_cache_invalidate() {
    SIMPL_CACHE.with(|c| *c.borrow_mut() = None);
}


/// 该值是构造子函数（λ(隐式参数, 字段) → SumCase{…})；与参考版
/// `is_ctor_like` 同口径。存根表必须保留它，否则以构造子为 scrutinee 的
/// ι-redex 在 simpl_decl 下无法归约（quote 同余）。
fn is_ctor_like_v(v: V) -> bool {
    if v_tag(v) != 1 {
        return false;
    }
    let mut tm = v_clo_of(v).body;
    loop {
        match tm {
            Tm::Lam(_, _, body) => tm = body,
            Tm::SumCase { .. } => return true,
            _ => return false,
        }
    }
}

/// Tm 里是否引用全局名（Decl / 投影头）。参考版 tm_refs_decl 的孪生版。
fn tm_refs_decl_twin(t: &Tm<'_>, name: &str, depth: u32) -> bool {
    if depth > 64 {
        return true;
    }
    match t {
        Tm::Decl(n) => *n == name,
        Tm::Obj(h, _) => tm_refs_decl_twin(h, name, depth + 1),
        Tm::App(f, a, _) => {
            tm_refs_decl_twin(f, name, depth + 1) || tm_refs_decl_twin(a, name, depth + 1)
        }
        Tm::AppPruning(h, _) => tm_refs_decl_twin(h, name, depth + 1),
        Tm::Lam(_, _, b) => tm_refs_decl_twin(b, name, depth + 1),
        Tm::Pi(_, _, a, b) => {
            tm_refs_decl_twin(a, name, depth + 1) || tm_refs_decl_twin(b, name, depth + 1)
        }
        Tm::Let(_, a, v, b) => {
            tm_refs_decl_twin(a, name, depth + 1)
                || tm_refs_decl_twin(v, name, depth + 1)
                || tm_refs_decl_twin(b, name, depth + 1)
        }
        Tm::Sum(_, ps, _) => ps.iter().any(|p| {
            tm_refs_decl_twin(p.val, name, depth + 1)
                || tm_refs_decl_twin(p.ty, name, depth + 1)
        }),
        Tm::SumCase { typ, datas, .. } => {
            tm_refs_decl_twin(typ, name, depth + 1)
                || datas.iter().any(|d| tm_refs_decl_twin(d.val, name, depth + 1))
        }
        Tm::Match(s2, cases) => {
            tm_refs_decl_twin(s2, name, depth + 1)
                || cases.iter().any(|(_, b)| tm_refs_decl_twin(b, name, depth + 1))
        }
        _ => false,
    }
}

fn env_binds_ref(spine: &Spine, env: Env<'_>, name: &str, depth: u32) -> bool {
    let mut nb = env.binds;
    while let Some(e) = nb {
        if self_ref_decl_v(spine, e.val, name, depth + 1) {
            return true;
        }
        nb = e.next;
    }
    false
}

/// 值里是否出现 Decl(本名)（直接自引用）；闭包/Π 的 Tm 体、env binder 链、
/// Match 分支体、pending、VSub 的解链都扫。参考版 self_ref_decl 的孪生版。
fn self_ref_decl_v(spine: &Spine, v: V, name: &str, depth: u32) -> bool {
    if depth > 64 {
        return true;
    }
    match v_tag(v) {
        1 => {
            let c = v_clo_of(v);
            env_binds_ref(spine, c.env, name, depth) || tm_refs_decl_twin(c.body, name, 0)
        }
        2 => {
            let h = v_spine_of(v);
            let head = spine.spine_head(h);
            if v_tag(head) == 7 && matches!(v_xcell_of(head), XCell::Decl(n) if *n == name) {
                return true;
            }
            if self_ref_decl_v(spine, head, name, depth + 1) {
                return true;
            }
            let mut args = Vec::new();
            spine.collect_args(h, &mut args);
            args.iter()
                .any(|(a, _)| self_ref_decl_v(spine, *a, name, depth + 1))
        }
        4 => {
            let p = v_pi_of(v);
            self_ref_decl_v(spine, p.dom, name, depth + 1)
                || env_binds_ref(spine, p.env, name, depth)
                || tm_refs_decl_twin(p.body, name, 0)
        }
        7 => match v_xcell_of(v) {
            XCell::Decl(n) => *n == name,
            XCell::Lit(_) | XCell::Prim(_) => false,
            XCell::Obj { val, .. } => self_ref_decl_v(spine, *val, name, depth + 1),
            XCell::Sum { params, .. } => params.iter().any(|p| {
                self_ref_decl_v(spine, p.val, name, depth + 1)
                    || self_ref_decl_v(spine, p.ty, name, depth + 1)
            }),
            XCell::SumCase { typ, datas, .. } => {
                self_ref_decl_v(spine, *typ, name, depth + 1)
                    || datas
                        .iter()
                        .any(|d| self_ref_decl_v(spine, d.val, name, depth + 1))
            }
            XCell::Match {
                scrutinee,
                env,
                cases,
                pending,
            } => {
                self_ref_decl_v(spine, *scrutinee, name, depth + 1)
                    || env_binds_ref(spine, *env, name, depth)
                    || cases
                        .iter()
                        .any(|(_, b)| tm_refs_decl_twin(b, name, 0))
                    || {
                        let mut p = *pending;
                        let mut hit = false;
                        while let Some(c) = p {
                            if self_ref_decl_v(spine, c.arg.0, name, depth + 1) {
                                hit = true;
                                break;
                            }
                            p = c.next;
                        }
                        hit
                    }
            }
            XCell::VSub { val, sub } => {
                if self_ref_decl_v(spine, *val, name, depth + 1) {
                    return true;
                }
                let mut cur = sub.head.as_ref();
                while let Some(e) = cur {
                    if self_ref_decl_v(spine, e.val, name, depth + 1) {
                        return true;
                    }
                    cur = e.next.as_ref();
                }
                false
            }
        },
        _ => false,
    }
}

pub(super) fn simpl_decl(
    bump: &Bump,
    spine: &Spine,
    decls: &FxHashMap<String, DeclEntryF>,
) -> Rc<FxHashMap<String, DeclEntryF>> {
    let key = decls as *const _ as usize;
    if let Some((addr, cached)) = SIMPL_CACHE.with(|c| c.borrow().clone()) {
        if addr == key {
            return cached;
        }
    }
    let built: FxHashMap<String, DeclEntryF> = decls
        .iter()
        .map(|(k, e)| {
            let preserve = v_tag(e.val) == 6
                || (v_tag(e.val) == 7
                    && matches!(
                        v_xcell_of(e.val),
                        XCell::Sum { .. } | XCell::SumCase { .. } | XCell::Lit(_)
                    ))
                || is_ctor_like_v(e.val);
            let val = if preserve || !self_ref_decl_v(spine, e.val, k, 0) {
                e.val
            } else {
                v_xcell(bump.alloc(XCell::Decl(bump.alloc_str(k))))
            };
            (k.clone(), DeclEntryF { ty: e.ty, val, prim: e.prim, prim_names: e.prim_names })
        })
        .collect();
    let rc = Rc::new(built);
    SIMPL_CACHE.with(|c| *c.borrow_mut() = Some((key, rc.clone())));
    rc
}
