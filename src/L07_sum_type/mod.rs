//! L07：和类型（enum，带类型参数与索引）+ 依赖模式匹配。
//!
//! 相对 L06 新增：`enum` 声明（参数 `[A]` / 索引 `(len: Nat)`、构造子字段、
//! `-> ret` 索引返回）、`match`（编译为 (模式, 分支体) 列表 + 运行时首匹配）、
//! 索引精化（特化解入 `Subst` 显式替换 + `Val::VSub` 包裹，`force` 的 frcs
//! 臂在读点把 σ 推进值结构——dpm-nbe 对齐，见 README §1.2 与
//! `docs/l07-dpm-refactor-design.md`）、卡住的 match 作为中性值参与
//! unification / quote / rename / 应用（splice）。
//!
//! 设计说明见本目录 README.md。

use std::{
    cell::RefCell,
    ops::{Add, Sub},
    rc::Rc,
    sync::{
        atomic::{AtomicBool, Ordering},
        LazyLock,
    },
};
use rustc_hash::FxHashMap;

/// `L07_LOOP` 调试开关（进程级，只读一次；热路径零 env 访问）。
pub(crate) static LOOP_DEBUG: LazyLock<AtomicBool> =
    LazyLock::new(|| AtomicBool::new(std::env::var("L07_LOOP").is_ok()));

/// 负载画像探针（`L07_PROF=1` 时启用；关闭时每个打点只付一次 atomic 读 + 分支）。
///
/// 口径与 L13 的 `FUNC_PROF` 一致（计数 + 可选独占耗时这里先只做计数）：
/// 用于回答"一次 elaborate 里 force/eval/quote/unify 各被调多少次"——
/// 表示层重构（docs/smalltt-opt-techniques-analysis-2026-11-20.md §5 的
/// Phase A/B/C）之前必须先有这张账，否则无法判断改动打到的是哪一条链。
pub mod prof {
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

    /// 探针总闸：**普通 relaxed 原子**（不是 `LazyLock`——后者每次解引用都要走
    /// 一次状态机，几万次/毫秒的热路径上实测会吃掉 2–3%）。由入口（bench 的
    /// `--prof` 或显式 `prof::enable()`）置位，默认全关、零行为变化。
    pub static ON: AtomicBool = AtomicBool::new(false);

    /// 打开探针（入口调用一次；热路径只读 [`ON`]）。
    pub fn enable() {
        ON.store(true, Ordering::Relaxed);
    }

    #[inline]
    pub fn on() -> bool {
        ON.load(Ordering::Relaxed)
    }

    macro_rules! counters {
        ($($name:ident),* $(,)?) => {
            $(pub static $name: AtomicU64 = AtomicU64::new(0);)*
            /// 全部计数器的名字（`report` 的列序）。
            pub const NAMES: &[(&str, &AtomicU64)] = &[$((stringify!($name), &$name)),*];
        };
    }

    counters!(FORCE, EVAL, QUOTE, VAPP, UNIFY, UNIFY_SP, MATCH_RUN, DECL_FORCE, VSPAN_ALLOC, EVAL_SUM, QUOTE_SUM);

    #[inline]
    pub fn bump(c: &AtomicU64) {
        if on() {
            c.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// 清零（一次计时/一次 decl 之前调用）。
    pub fn reset() {
        for (_, c) in NAMES {
            c.store(0, Ordering::Relaxed);
        }
    }

    /// `k=v k=v ...` 单行报告（bench 直接打印）。
    pub fn report() -> String {
        let mut s = String::new();
        for (n, c) in NAMES {
            s.push_str(&format!("{}={} ", n.to_lowercase(), c.load(Ordering::Relaxed)));
        }
        s.trim_end().to_owned()
    }
}

/// match 编译的**分阶段计时**（只在 `prof::enable()` 后累加）。
///
/// 用来回答「同一份 match 负载，各章的时间都落在哪个阶段」：覆盖检查
/// （`fully_covered` + `covers` 扫描）、逐臂走查+体检查、嵌套覆盖检查。
/// 计时点在每次 `compile` 各一次，开销可忽略；计数点（`COVERS`）每次
/// `covers` 一次，只在探针打开时累加。
pub mod phases {
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
    use std::time::Instant;
    /// 覆盖检查（`fully_covered` + `covers` 扫描 + 缺构造子探测）。
    pub static COVER_NS: AtomicU64 = AtomicU64::new(0);
    /// 逐臂循环整体（walk + 臂上下文重锚 + 体检查）。
    pub static ARMS_NS: AtomicU64 = AtomicU64::new(0);
    /// 嵌套位置的覆盖检查。
    pub static NEST_NS: AtomicU64 = AtomicU64::new(0);
    /// 臂内：`walk`（模式走查 + 特化方程）。
    pub static WALK_NS: AtomicU64 = AtomicU64::new(0);
    /// 臂内：臂上下文重锚（`subst_cxt` + 期望类型 quote→eval）。
    pub static HEADCK_NS: AtomicU64 = AtomicU64::new(0);
    /// 臂内：分支体 `check`。
    pub static BODY_NS: AtomicU64 = AtomicU64::new(0);
    /// 分支体 `check` **内部**（连 `infer_expr`/`unify` 一起计入；用于与 L13 的
    /// `FUNC_PROF.check` 同口径对照）。
    pub static CHECK_NS: AtomicU64 = AtomicU64::new(0);
    /// `walk_con` 的前段：force 头类型 + decl 查构造子 + 绑 head 槽 + 构造子 Pi 链。
    pub static WC_SETUP_NS: AtomicU64 = AtomicU64::new(0);
    /// setup 细项：构造子限定名 `format!` + decl 查表。
    pub static WC_DECL_NS: AtomicU64 = AtomicU64::new(0);
    /// setup 细项：head 槽 `cxt.bind`。
    pub static WC_BIND_NS: AtomicU64 = AtomicU64::new(0);
    /// setup 细项：head 槽 `a_quote` 的 `Tm` 克隆（缓存命中也仍是**深拷**）。
    pub static WC_CLONE_NS: AtomicU64 = AtomicU64::new(0);
    /// setup 细项：构造子 Pi 链（`force` + `closure_apply`）。
    pub static WC_PICHAIN_NS: AtomicU64 = AtomicU64::new(0);
    /// `walk_con` 中段：索引方程 `unify_indices`。
    pub static WC_UNIFY_NS: AtomicU64 = AtomicU64::new(0);
    /// `walk_con` 末段：头部精化（构造 SumCase + 写 σ）。
    pub static WC_REFINE_NS: AtomicU64 = AtomicU64::new(0);
    /// 臂内：`subst_cxt`（σ 施加到上下文）。
    pub static SUBCXT_NS: AtomicU64 = AtomicU64::new(0);
    /// 臂内：期望类型重锚（force + quote + eval）。
    pub static REANCHOR_NS: AtomicU64 = AtomicU64::new(0);
    /// 重锚内部：`force(wrap_sub(σ, expected))`。
    pub static RE_FORCE_NS: AtomicU64 = AtomicU64::new(0);
    /// 重锚内部：`quote`（Val → Tm）。
    pub static RE_QUOTE_NS: AtomicU64 = AtomicU64::new(0);
    /// 重锚内部：`eval`（Tm → Val）。
    pub static RE_EVAL_NS: AtomicU64 = AtomicU64::new(0);
    /// 走查内部：`walk_con` 入口的 `force(wrap_sub(σ, head_ty))`。
    pub static WC_FORCE_NS: AtomicU64 = AtomicU64::new(0);
    /// 走查内部：`sum_cases()`（构造子名单展开）。
    pub static WC_CASES_NS: AtomicU64 = AtomicU64::new(0);
    /// `frcs` 里重建 `Val::Sum` / `Val::SumCase` 的耗时（逐节点 wrap 的分配）。
    pub static FRCS_SUM_NS: AtomicU64 = AtomicU64::new(0);
    /// `covers` 调用次数（不是时间）。
    pub static COVERS: AtomicU64 = AtomicU64::new(0);

    /// 阶段可嵌套（分支体里的嵌套 match 会再进一次 `compile`）：子阶段耗时
    /// 已计入父阶段的墙钟，若不扣掉就会重复统计（实测 depth=4 时累加值可达
    /// 墙钟的 2.3 倍）。这里用一条「子阶段已用时间」栈，退出时扣掉子阶段，
    /// 得到**独占**时间——各阶段之和因此 ≈ 墙钟。
    thread_local! {
        static CHILD: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(Vec::new()) };
    }

    pub struct G {
        ns: &'static AtomicU64,
        t: Option<Instant>,
    }

    /// 进入一个阶段；探针关闭时是空操作（只是返回一个零成本守卫）。
    pub fn enter(ns: &'static AtomicU64) -> G {
        if !on() {
            return G { ns, t: None };
        }
        CHILD.with(|c| c.borrow_mut().push(0));
        G { ns, t: Some(Instant::now()) }
    }

    impl Drop for G {
        fn drop(&mut self) {
            let Some(t) = self.t else { return };
            let e = t.elapsed().as_nanos() as u64;
            let child = CHILD.with(|c| c.borrow_mut().pop()).unwrap_or(0);
            self.ns.fetch_add(e.saturating_sub(child), Relaxed);
            CHILD.with(|c| {
                let mut c = c.borrow_mut();
                if let Some(p) = c.last_mut() { *p += e; }
            });
        }
    }

    /// `(名字, 累计独占纳秒/次数)`；调用方按前后两次读数做差分。
    pub fn report() -> Vec<(&'static str, u64)> {
        vec![
            ("COVER_NS", COVER_NS.load(Relaxed)),
            ("ARMS_NS", ARMS_NS.load(Relaxed)),
            ("WALK_NS", WALK_NS.load(Relaxed)),
            ("SUBCXT_NS", SUBCXT_NS.load(Relaxed)),
            ("REANCHOR_NS", REANCHOR_NS.load(Relaxed)),
            ("RE_FORCE_NS", RE_FORCE_NS.load(Relaxed)),
            ("RE_QUOTE_NS", RE_QUOTE_NS.load(Relaxed)),
            ("RE_EVAL_NS", RE_EVAL_NS.load(Relaxed)),
            ("WC_FORCE_NS", WC_FORCE_NS.load(Relaxed)),
            ("WC_CASES_NS", WC_CASES_NS.load(Relaxed)),
            ("FRCS_SUM_NS", FRCS_SUM_NS.load(Relaxed)),
            ("HEADCK_NS", HEADCK_NS.load(Relaxed)),
            ("BODY_NS", BODY_NS.load(Relaxed)),
            ("CHECK_NS", CHECK_NS.load(Relaxed)),
            ("WC_SETUP_NS", WC_SETUP_NS.load(Relaxed)),
            ("WC_DECL_NS", WC_DECL_NS.load(Relaxed)),
            ("WC_BIND_NS", WC_BIND_NS.load(Relaxed)),
            ("WC_CLONE_NS", WC_CLONE_NS.load(Relaxed)),
            ("WC_PICHAIN_NS", WC_PICHAIN_NS.load(Relaxed)),
            ("WC_UNIFY_NS", WC_UNIFY_NS.load(Relaxed)),
            ("WC_REFINE_NS", WC_REFINE_NS.load(Relaxed)),
            ("NEST_NS", NEST_NS.load(Relaxed)),
            ("COVERS", COVERS.load(Relaxed)),
        ]
    }
    /// 探针总闸（各章 `prof::enable()` 置位）。
    #[inline]
    pub fn on() -> bool {
        super::prof::on()
    }
}


use cxt::{Cxt, DeclEntry, Decls};
use pretty::pretty_tm;
use syntax::{Locals, Pruning, close_ty};

use crate::{list::List, parser_lib::Span};
use smol_str::SmolStr;

mod cxt;
mod struct_eq;
mod elaboration;
mod observe;
pub mod surface;
pub(crate) mod parser;
mod pattern_match;
mod pretty;
mod raw_pretty;
mod shape;
mod syntax;
mod unification;
// 硬封印（2026-11-24）：孪生引擎默认不编译，见 Cargo.toml `twins`。
#[cfg(feature = "l07-twin")]
pub(crate) mod bump_spine_iter;

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct MetaVar(u32);

#[derive(Debug, Clone)]
pub enum MetaEntry {
    Solved(Val, VTy),
    Unsolved(VTy),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ix(u32);

#[derive(Debug, Clone)]
pub enum DeclTm {
    Def,
    Println(Tm),
    Enum,
}

#[derive(Debug, Clone)]
pub enum Tm {
    Var(Ix),
    /// 全局引用（def / enum / 构造子），求值时查 decl 表。
    Decl(SmolStr),
    /// `x.field` 投影。
    Obj(Box<Tm>, Span<SmolStr>),
    Lam(Span<SmolStr>, Icit, Rc<Tm>),
    App(Box<Tm>, Box<Tm>, Icit),
    AppPruning(Box<Tm>, Pruning),
    U,
    Pi(Span<SmolStr>, Icit, Rc<Ty>, Rc<Ty>),
    Let(Span<SmolStr>, Box<Ty>, Box<Tm>, Box<Tm>),
    Meta(MetaVar),
    LiteralType,
    /// 字符串字面量内容（用户数据，保持 `String`）。
    LiteralIntro(Span<String>),
    /// 内建函数体标记（携带名字：求值时卡成 `Val::Prim(name, env_spine)`）。
    Prim(SmolStr),
    /// enum 类型本体（enum 声明 λ 链的体）。params = (参数名, 值项, 值的类型, icit)，
    /// 声明处值项即参数自身；实例化（`Vec[Nat] 3`）后值槽携带当前实参。
    Sum(Span<SmolStr>, Vec<(Span<SmolStr>, Tm, Ty, Icit)>, Vec<Span<SmolStr>>),
    /// 构造子值：typ 求值后必须是其所属的（已实例化的）`Val::Sum`，
    /// datas = 构造子自身绑定器的值（隐式在前，声明序）。
    SumCase {
        typ: Box<Tm>,
        case_name: Span<SmolStr>,
        datas: Vec<(Span<SmolStr>, Tm, Icit)>,
    },
    /// 已编译的 match：分支体是检查过的项，运行时按模式首匹配。
    Match(Box<Tm>, Vec<(PatternDetail, Tm)>),
}

/// 编译后的模式。bind_count = 该模式在运行时消耗的 env 槽数：
/// Any / Bind 各占 1 槽（整个 head 值），Con 占 1 槽（head 自身）加各子模式槽数。
#[derive(Clone, Debug, PartialEq)]
pub enum PatternDetail {
    Any(Span<()>),
    Bind(Span<SmolStr>),
    Con(Span<SmolStr>, Vec<PatternDetail>),
}

impl PatternDetail {
    pub fn bind_count(&self) -> u32 {
        match self {
            PatternDetail::Any(_) => 1,
            PatternDetail::Bind(_) => 1,
            PatternDetail::Con(_, subs) => 1 + subs.iter().map(|s| s.bind_count()).sum::<u32>(),
        }
    }

    /// **α-等价**：忽略 `Bind` 的源码名字，只比模式骨架（构造子身份 + 子模式
    /// 结构 + 通配位置）与 `bind_count` 隐含的槽位布局。
    ///
    /// 为什么必须用它替 `==`：`PatternDetail` 是 derived `PartialEq`，`Bind` 的
    /// `Span<SmolStr>` 会让**源码名字**参与比较——`case x => x` 与 `case y => y`
    /// 被当成不同模式。而 binder 名不是值的身份：模式在值层只贡献「骨架 + 槽位数」，
    /// 名字只进 pretty 的名字表，两臂的 `bind_count()` 由骨架唯一决定。
    ///
    /// 方向安全性：`Any` 与 `Bind` 之间**不**判等（二者 `bind_count` 同为 1、
    /// 分支体上下文同构，理论上可判等）。这里从严——只会**拒好程序**（记
    /// `Undecided`），不会把不等的两张 case 树判等。
    pub fn alpha_eq(&self, other: &PatternDetail) -> bool {
        match (self, other) {
            (PatternDetail::Any(_), PatternDetail::Any(_)) => true,
            (PatternDetail::Bind(_), PatternDetail::Bind(_)) => true,
            (PatternDetail::Con(n1, s1), PatternDetail::Con(n2, s2)) => {
                n1.data == n2.data
                    && s1.len() == s2.len()
                    && s1.iter().zip(s2.iter()).all(|(a, b)| a.alpha_eq(b))
            }
            _ => false,
        }
    }
    /// 为 match 的一臂在 cxt 上压入该模式的 binder（`bind_count` 与之同序）。
    ///
    /// **为什么需要它**（2026-12-02，L07–L12 同步修复）：`Match vs Match` 的
    /// 慢路径会把两条分支体各自求值后比较，层级已经推到 `l + count`。若传原
    /// cxt（其 `lvl == l`），分支体里对 binder 的引用在「层级」与「名字表」之
    /// 间错位——两侧打印出来完全一样（`ih vs ih`、`@22 vs @22`）却判不等。
    /// L13 早已用 `p1.bind_cxt(cxt)`，L07–L12 漏了这一步。
    fn bind_cxt(&self, cxt: &Cxt) -> Cxt {
        match self {
            // 通配在运行时也占一个 de Bruijn 槽（见 `bind_count`），压一个
            // 哑 binder 让 cxt.lvl 与调用点的层级保持一致。
            PatternDetail::Any(_) => {
                cxt.bind(empty_span(SmolStr::new("")), Rc::new(Tm::U), Val::U.into())
            }
            PatternDetail::Bind(name) => {
                cxt.bind(name.clone(), Rc::new(Tm::U), Val::U.into())
            }
            // `bind_count(Con) = 1 + Σ子模式`：head 槽（被匹配值本身）必须先压，
            // 否则 cxt.lvl 比调用点的 `l + count` 少 1，嵌套构造子逐层再少——
            // 分支体里的引用会在「层级」与「名字表」之间错位（实测表现为
            // `unbound de Bruijn index`）。
            PatternDetail::Con(_, subs) => {
                let cxt = cxt.bind(empty_span(SmolStr::new("")), Rc::new(Tm::U), Val::U.into());
                subs.iter().fold(cxt, |cxt, sub| sub.bind_cxt(&cxt))
            }
        }
    }
}

/// 已走查臂在某嵌套位置的覆盖贡献（参考版与孪生版共用，保证嵌套覆盖
/// 检查的判定与文案逐字节一致）：全覆盖（var/Any，含路径中途变变量）、
/// 贡献某构造子（路径末端是 Con）、不可达该位置（祖先选了别的构造子）。
pub(crate) enum PosCover {
    All,
    Ctor(String),
    None,
}

/// 沿 (构造子名, 字段下标) 路径下钻一棵已走查的 PatternDetail 树。
/// 字段下标与 `walk_con` 的 details 布局同源（望远镜中产槽绑定器的序数）。
pub(crate) fn cover_at(detail: &PatternDetail, path: &[(String, usize)]) -> PosCover {
    let mut cur = detail;
    for (ctor, field) in path {
        match cur {
            PatternDetail::Any(_) | PatternDetail::Bind(_) => return PosCover::All,
            PatternDetail::Con(n, subs) if n.data == *ctor => cur = &subs[*field],
            PatternDetail::Con(..) => return PosCover::None,
        }
    }
    match cur {
        PatternDetail::Any(_) | PatternDetail::Bind(_) => PosCover::All,
        PatternDetail::Con(n, _) => PosCover::Ctor(n.data.to_string()),
    }
}

/// 人读路径：`cons#2 → nil#1` 表示 cons 第二字段的 nil 第一字段处。
pub(crate) fn fmt_path(path: &[(String, usize)]) -> String {
    path.iter()
        .map(|(c, f)| format!("{c}#{}", f + 1))
        .collect::<Vec<_>>()
        .join(" → ")
}

type Ty = Tm;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd)]
pub struct Lvl(pub u32);

impl Add<u32> for Lvl {
    type Output = Lvl;
    fn add(self, rhs: u32) -> Lvl {
        Lvl(self.0 + rhs)
    }
}

impl Sub<u32> for Lvl {
    type Output = Lvl;
    fn sub(self, rhs: u32) -> Lvl {
        Lvl(self.0 - rhs)
    }
}

type Env = List<Val>;
type Spine = List<(Val, Icit)>;

/// 闭包体用 `Rc<Tm>` 共享（性能评审 P0-1 第 1 步）：`Val::Lam` / `Val::Pi`
/// 的克隆（v_app_sp 实参、force 展开、frcs 收集等站点）从整棵 `Box<Tm>`
/// 体的深拷贝降为引用计数自增 + env 的 O(1) `Rc` 共享。
#[derive(Clone)]
pub struct Closure(Env, Rc<Tm>);

impl std::fmt::Debug for Closure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Closure(..{}, {:?})", self.0.len(), self.1)
    }
}

/// Val 里的名字 span 用 `Rc<Span<String>>` 句柄（继承 L09 2026-11-13 实验 B）：
/// Val 克隆热路径（Nat 大值递归 / match 抽取每步若干次）不再为构造子/绑定器名
/// 做 String 堆分配，只加一次引用计数。Tm 侧仍用 `Span<String>`（项层克隆不在
/// 热路径）；twin `bump_spine_iter` 的 CTm 保持原表示，Debug 委托内层保证
/// parity 误差正文逐字节不变。
#[derive(Clone)]
pub struct VSpan(pub Rc<Span<SmolStr>>);

impl std::ops::Deref for VSpan {
    type Target = Span<SmolStr>;
    fn deref(&self) -> &Span<SmolStr> {
        &self.0
    }
}

impl VSpan {
    pub fn new(s: Span<SmolStr>) -> Self {
        VSpan(Rc::new(s))
    }
}

/// Debug 与内层 `Span<String>` 同形：错误正文/Debug 打印（含 parity 归一化口径）
/// 依赖 `"name" @ off` 形态，不能出现包装层名。
impl std::fmt::Debug for VSpan {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.0, f)
    }
}

pub fn vspan(s: Span<SmolStr>) -> VSpan {
    prof::bump(&prof::VSPAN_ALLOC);
    VSpan::new(s)
}

/// VSpan → Tm 侧 `Span<String>`（名字/显示/错误用；不在克隆热路径）。
pub fn tmspan(s: &VSpan) -> Span<SmolStr> {
    (*s.0).clone()
}

/// 跨表示名比较（Val 的 VSpan ↔ Tm/Raw 的 Span<String>）：只看名字，偏移无关。
impl PartialEq for VSpan {
    fn eq(&self, other: &VSpan) -> bool {
        self.0.data == other.0.data
    }
}
impl PartialEq<Span<SmolStr>> for VSpan {
    fn eq(&self, other: &Span<SmolStr>) -> bool {
        self.0.data == other.data
    }
}
impl PartialEq<VSpan> for Span<SmolStr> {
    fn eq(&self, other: &VSpan) -> bool {
        self.data == other.0.data
    }
}

#[derive(Debug, Clone)]
pub enum Val {
    Flex(MetaVar, Spine),
    Rigid(Lvl, Spine),
    /// 未展开的全局引用（递归定义的占位 / simplify 后的 decl 表）。
    Decl(SmolStr, Spine),
    /// 卡住的投影（被投影者还不是构造子值 / Sum 类型）。
    Obj(Rc<Val>, VSpan, Spine),
    Lam(VSpan, Icit, Closure),
    Pi(VSpan, Icit, Rc<VTy>, Closure),
    U,
    LiteralType,
    LiteralIntro(Span<String>),
    /// 卡住的内建应用：名字 + 已收实参 spine（头 = 最后应用的实参）。
    /// 全部实参字面量时在 `force` 归约（目前仅 string_concat），否则保持
    /// 中性参与 unify / quote / rename（名字 + 实参不可丢——丢实参的单元
    /// `Prim` 会把 `x ++ y ≡ x ++ z` 判成相等）。
    Prim(SmolStr, Spine),
    Sum(
        VSpan,
        Rc<Vec<(VSpan, Rc<Val>, Rc<VTy>, Icit)>>, // (参数名, 实参值, 实参的类型, icit)
        /// 构造子名单：**内联 `Span`**（不是 `VSpan`）。L13 从 L08 起就是这个表示，
        /// 这里对齐它是纯性能改动：宽 enum（width=128）下每次 `eval`/`frcs`/`quote`
        /// 重建 `Val::Sum` 都要按名单长度分配 `Rc`——128 个/次。基准实测
        /// `VSPAN_ALLOC` 与 `EVAL_SUM × width` 相差 1%，即分配量几乎全在这里。
        /// 名单元素从不共享、只读、且 `Span<SmolStr>` 已是 `Clone`（`SmolStr` 内联），
        /// 内联存储不增加搬运成本。
        Rc<Vec<Span<SmolStr>>>,
    ),
    SumCase {
        typ: Rc<Val>,
        case_name: VSpan,
        datas: Rc<Vec<(VSpan, Rc<Val>, Icit)>>,
    },
    /// 卡住的 match：scrutinee 不是构造子值，等待 scrutinee 归约后再选分支。
    /// `pending` = 卡住期间累积的应用实参（值层保存，分支选中后在值层应用
    /// ——项层 splice 把实参 quote 进分支体时，实参的自由变量会引用到
    /// 错误的上下文，见 `v_app` 的 Match 臂）。
    Match(Rc<Val>, Env, Rc<Vec<(PatternDetail, Tm)>>, Vec<(Val, Icit)>),
    /// 显式替换下的值（模式精化，dpm-nbe `VSub`）：特化解不改写既有值，
    /// 只把解包在外面；`force` 在读点把 σ 推进值的结构（`frcs`，对齐
    /// dpm-nbe 的 `frcS`）。不变式：`force` 的返回值顶层不会是 VSub。
    VSub(Rc<Val>, Rc<Subst>),
}

type VTy = Val;

/// 模式特化的解：层级 → 值 的**持久化单链**（dpm-nbe 的 explicit
/// substitution；链头 = 最新的解）。仅由模式编译器经 `Subst::extend` /
/// 特化合一的 `SpecSolve::acc` 构建；`Rc` 共享让臂边界回滚 = 指针赋值、
/// `Val::VSub` 包裹 = O(1)。
///
/// 表示选型（性能评审定稿）：**写入 O(1) cons、读取沿链扫描**，不做
/// "写时整表重建 + 逐条包裹"——那会把 n 条解变成 O(n³/6) 次深拷贝分配
/// （深嵌套模式实测 2.5×@depth40 回归，已废弃的 FxHashMap 写时包裹版）。
/// 与旧 `pm_defs` 事实表的对应：`extend` ≙ `pm_solve` + push（链头即
/// 最新，查询沿链首个命中 ≙ `rev().find` 取最新），`lookup` ≙ force 读点
/// 的查表展开——区别在于解只对**被包裹过的值**可见（读点显式），不再是
/// 全局查找表。
#[derive(Debug, Clone, Default)]
pub struct Subst {
    head: Option<Rc<SubEntry>>,
}

#[derive(Debug)]
struct SubEntry {
    lvl: Lvl,
    /// 解的原始值。不预先包裹"更新的解"——读取时 `lookup` 把整条 σ 包在
    /// 外面（见其文档），由 force 在读点一次性推开。
    val: Val,
    next: Option<Rc<SubEntry>>,
}

/// [`Subst::occurs_transitive`] 的三档结果（与 [`UnifyKind`] 同款诚实分档）：
/// 确有环 / 预算内扫完确认无环 / 预算耗尽判不出来。预算耗尽不得当"无环"
/// 接受（会放过循环解），也不得当"确定矛盾"报（会让仍可能可达的分支被
/// 判成不可达）——调用方按 `UnifyKind::Fuel` 消费后一档。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum OccursOutcome {
    Found,
    NotFound,
    Exhausted,
}

impl Subst {
    pub(crate) fn is_empty(&self) -> bool {
        self.head.is_none()
    }

    /// 命中返回 Some(展开前形态)：解值**不引用**任何已解层级时原样返回
    /// （读点热路径，零分配零 fuel）；引用时把整条 σ 包在解值外（解值不含
    /// x 自身——occurs 守卫，也不含更旧解的 bare 引用——solve 存值已
    /// force、头部精化值已 wrap，旧条目对它是恒等；比该条目更新的解恰好
    /// 借此对解值生效），由 force 在读点推开。未命中 None。
    pub(crate) fn lookup_hit(self: &Rc<Self>, x: Lvl) -> Option<Val> {
        let mut cur = self.head.clone();
        while let Some(e) = cur {
            if e.lvl == x {
                return Some(if !Self::mentions_level(&e.val, self) {
                    e.val.clone()
                } else {
                    Val::VSub(Rc::new(e.val.clone()), self.clone())
                });
            }
            cur = e.next.clone();
        }
        None
    }

    /// 未映射即 fresh rigid（dpm-nbe `lookupSub` 的恒等延拓）。
    pub(crate) fn lookup(self: &Rc<Self>, x: Lvl) -> Val {
        self.lookup_hit(x).unwrap_or_else(|| Val::vvar(x))
    }

    /// 解值的浅结构是否引用 σ 的某个已解层级。含闭包 **env 槽**（它们是
    /// 值，读点会流出）与 Match 的 scrutinee/captured env/pending；不含
    /// 闭包体 / Match 分支体（Tm，求值时才经 env 读到槽值）。VSub 保守记
    /// 为引用（已包过 σ 的值再包一层无害）。误报只多一次包裹，漏报才会
    /// 丢精化——扫描口径宁宽勿窄。
    fn mentions_level(v: &Val, sub: &Subst) -> bool {
        fn env_slots(env: &Env, sub: &Subst) -> bool {
            env.iter().any(|v| mentions_level(v, sub))
        }
        fn mentions_level(v: &Val, sub: &Subst) -> bool {
            match v {
                Val::Rigid(y, sp) => sub.has(*y) || sp.iter().any(|(u, _)| mentions_level(u, sub)),
                Val::Flex(_, sp) | Val::Decl(_, sp) | Val::Prim(_, sp) => {
                    sp.iter().any(|(u, _)| mentions_level(u, sub))
                }
                Val::Obj(o, _, sp) => mentions_level(o, sub) || sp.iter().any(|(u, _)| mentions_level(u, sub)),
                Val::Lam(_, _, cl) => env_slots(&cl.0, sub),
                Val::Pi(_, _, a, cl) => mentions_level(a, sub) || env_slots(&cl.0, sub),
                Val::Sum(_, params, _) => params.iter().any(|(_, v, t, _)| {
                    mentions_level(v, sub) || mentions_level(t, sub)
                }),
                Val::SumCase { typ, datas, .. } => {
                    mentions_level(typ, sub) || datas.iter().any(|(_, v, _)| mentions_level(v, sub))
                }
                Val::Match(s, env, _, pending) => {
                    mentions_level(s, sub)
                        || env_slots(env, sub)
                        || pending.iter().any(|(u, _)| mentions_level(u, sub))
                }
                // 已被包裹的值保守视为引用（内层结构不再探查）
                Val::VSub(..) => true,
                Val::U | Val::LiteralType | Val::LiteralIntro(_) => false,
            }
        }
        mentions_level(v, sub)
    }

    /// 解值是否（浅层）引用 σ 的**任一**已解层级。
    ///
    /// 传递 occurs 的前置筛选（见 unification.rs 的 rigid 解臂）：只有解值
    /// 真的挂在既有解链上时，才值得跑一次传递扫描；干净解零开销直通。
    pub(crate) fn mentions_any_solved(self: &Rc<Self>, v: &Val) -> bool {
        Self::mentions_level(v, self)
    }

    /// 传递 occurs：`v` 在 σ 之下是否**经已解层级**提到 `target`。
    ///
    /// 与 [`Self::mentions_level`] 同口径（只看浅结构 + 闭包 env 槽，不进
    /// 闭包体），区别是遇到 `Rigid y` 且 σ 解出 y 时**继续扫解值**——这正是
    /// 两跳环（`x := a`、`a := succ x`）的检测点。
    ///
    /// 读点语义与 `frcs` 逐层一致：`frcs(outer, VSub(v, inner)) =
    /// frcs(compose(outer, inner), v)`，而 `compose` 把 outer 的条目接到
    /// 链头 ⇒ 查同一层级时 **outer 先于 inner**。这里不物化 `compose`
    /// （每层嵌套都 clone 整条替换链 = 深链 O(n²) 分配），改用一个**替换
    /// 栈** `subs = [outer, …, inner]`：lookup 逐层扫描（层内仍按链头→链尾
    /// = 最新优先），命中值在**同一个组合视图**下继续递归；`VSub` 臂把
    /// `inner` 接到栈尾，正是 `compose(outer, inner)` 的查找序。旧实现只
    /// 保留内层 σ（丢外层），与 `frcs` 不等价，会漏掉外层 σ 才能看见的
    /// 环（review R2 已修）。
    ///
    /// 不能用 `force(σ, v)` 代替：槽位纪律是"只包裹不物化"（frcs 对 spine /
    /// Sum / SumCase 槽只 `wrap_sub`），force 不会把槽里的 `Rigid x` 化成
    /// 解值 `a`，因此 force + 浅扫描看不出链式环。
    ///
    /// 预算耗尽**不是**"未出现"：返回 [`OccursOutcome::Exhausted`]，调用方
    /// 按 `UnifyKind::Fuel` 记档并拒绝这一步解。把「算不完」当「无环」接受
    /// 会放过循环解（健全性），不能以"宁漏不误杀"换。
    pub(crate) fn occurs_transitive(self: &Rc<Self>, v: &Val, target: Lvl) -> OccursOutcome {
        // 2026-12-17：2048 → 65536。修复 R2 后扫描按 `frcs` 语义真的跟随组合 σ，
        // 深嵌套 cons 模式（d=400，既有 test_deep_pattern_fuel_budget_regression）
        // 的结构扫描超过 2048 步（此前因丢外层 σ 少扫/误判为无环而「侥幸通过」）。
        // 合法的 d=400 不应因预算被误报「无法判定」。仍是有界守卫；耗尽 → Exhausted。
        const BUDGET: u32 = 65536;
        // 组合替换的查找视图：层 0 最外层、逐层优先（同 compose 的链序）；
        // 命中返回解值**原值**，由 go 在同一个组合视图下继续（不预包 VSub）。
        fn lookup(subs: &[Rc<Subst>], x: Lvl) -> Option<Val> {
            for s in subs {
                let mut cur = s.head.as_ref();
                while let Some(e) = cur {
                    if e.lvl == x {
                        return Some(e.val.clone());
                    }
                    cur = e.next.as_ref();
                }
            }
            None
        }
        fn scan<'a, I: IntoIterator<Item = &'a Val>>(
            it: I,
            subs: &mut Vec<Rc<Subst>>,
            target: Lvl,
            budget: &mut u32,
        ) -> OccursOutcome {
            for u in it {
                match go(u, subs, target, budget) {
                    OccursOutcome::NotFound => {}
                    r => return r,
                }
            }
            OccursOutcome::NotFound
        }
        fn go(v: &Val, subs: &mut Vec<Rc<Subst>>, target: Lvl, budget: &mut u32) -> OccursOutcome {
            if *budget == 0 {
                return OccursOutcome::Exhausted;
            }
            *budget -= 1;
            match v {
                Val::Rigid(y, sp) => {
                    if *y == target {
                        return OccursOutcome::Found;
                    }
                    if let Some(hit) = lookup(subs, *y) {
                        match go(&hit, subs, target, budget) {
                            OccursOutcome::NotFound => {}
                            r => return r,
                        }
                    }
                    scan(sp.iter().map(|(u, _)| u), subs, target, budget)
                }
                Val::Flex(_, sp) | Val::Decl(_, sp) | Val::Prim(_, sp) => {
                    scan(sp.iter().map(|(u, _)| u), subs, target, budget)
                }
                Val::Obj(o, _, sp) => match go(o, subs, target, budget) {
                    OccursOutcome::NotFound => scan(sp.iter().map(|(u, _)| u), subs, target, budget),
                    r => r,
                },
                Val::Lam(_, _, cl) => scan(cl.0.iter(), subs, target, budget),
                Val::Pi(_, _, a, cl) => match go(a, subs, target, budget) {
                    OccursOutcome::NotFound => scan(cl.0.iter(), subs, target, budget),
                    r => r,
                },
                Val::Sum(_, params, _) => scan(
                    params.iter().flat_map(|(_, v, t, _)| [v.as_ref(), t.as_ref()]),
                    subs,
                    target,
                    budget,
                ),
                Val::SumCase { typ, datas, .. } => match go(typ, subs, target, budget) {
                    OccursOutcome::NotFound => {
                        scan(datas.iter().map(|(_, v, _)| v.as_ref()), subs, target, budget)
                    }
                    r => r,
                },
                Val::Match(s, env, _, pending) => match go(s, subs, target, budget) {
                    OccursOutcome::NotFound => match scan(env.iter(), subs, target, budget) {
                        OccursOutcome::NotFound => {
                            scan(pending.iter().map(|(u, _)| u), subs, target, budget)
                        }
                        r => r,
                    },
                    r => r,
                },
                // 组合视图 = 当前外层栈 + 内层 s2（外层在前，同 compose）。
                Val::VSub(inner, s2) => {
                    subs.push(s2.clone());
                    let r = go(inner, subs, target, budget);
                    subs.pop();
                    r
                }
                Val::U | Val::LiteralType | Val::LiteralIntro(_) => OccursOutcome::NotFound,
            }
        }
        let mut subs = vec![self.clone()];
        let mut budget = BUDGET;
        go(v, &mut subs, target, &mut budget)
    }

    /// x 是否已有解（旧 `pm_def(x).is_none()` 的否定形式）。
    pub(crate) fn has(&self, x: Lvl) -> bool {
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
    pub(crate) fn extend(sub: &Rc<Subst>, x: Lvl, v: Val) -> Rc<Subst> {
        Rc::new(Subst {
            head: Some(Rc::new(SubEntry {
                lvl: x,
                val: v,
                next: sub.head.clone(),
            })),
        })
    }

    /// 组合：内层 `inner` 先应用、外层 `outer` 后应用。外层条目接到链头
    /// （先被查到 = 覆盖同键）——对齐旧 `pm_def` 的"取最新"语义；dpm-nbe
    /// 的左偏 union 在其无冲突场景下与此等价。
    pub(crate) fn compose(outer: &Rc<Subst>, inner: &Rc<Subst>) -> Rc<Subst> {
        fn cons_all(
            entry: &Option<Rc<SubEntry>>,
            onto: Option<Rc<SubEntry>>,
        ) -> Option<Rc<SubEntry>> {
            match entry {
                None => onto,
                Some(e) => Some(Rc::new(SubEntry {
                    lvl: e.lvl,
                    val: e.val.clone(),
                    next: cons_all(&e.next, onto),
                })),
            }
        }
        Rc::new(Subst {
            head: cons_all(&outer.head, inner.head.clone()),
        })
    }
}

/// η 展开与 frcs 读点共用的可应用性守卫（L06 `unification::v_applicable`
/// 同款）：只有 `v_app` 能吃的形态（中性头 / Decl / 卡住投影 / 卡住内建 /
/// 卡住 match / VSub）允许应用。字面量/U/Π/Sum/SumCase 与实参相遇时无从
/// 应用——不加守卫会命中 `v_app` 的 `impossible apply` panic（L06 曾由
/// `string_to_global_type` 把 def 函数值当"动态类型"送进 unify 而踩中；
/// L07 的 st2g 只返回登记**类型**，该触发路径关闭，本守卫为同型加固）。
pub(crate) fn v_applicable(v: &Val) -> bool {
    matches!(
        v,
        Val::Flex(..)
            | Val::Rigid(..)
            | Val::Decl(..)
            | Val::Obj(..)
            | Val::Prim(..)
            | Val::Match(..)
            | Val::VSub(..)
    )
}

/// "解前构建、解后消费"的值的读点纪律：用当前精化替换包裹（O(1) Rc，
/// force 在消费点惰性推开）。σ 为空时零开销直通。
pub(crate) fn wrap_sub(sub: &Rc<Subst>, v: Val) -> Val {
    if sub.is_empty() {
        v
    } else {
        Val::VSub(Rc::new(v), sub.clone())
    }
}

/// 展开燃料：每个展开步骤消耗 1，耗尽即停止（防环）。force 的各展开臂
/// 与 frcs 的 lookup 命中点共用。
fn burn(cell: &std::cell::Cell<u32>) -> bool {
    let f = cell.get();
    if f == 0 {
        return false;
    }
    cell.set(f - 1);
    true
}

impl Val {
    fn vvar(x: Lvl) -> Self {
        Val::Rigid(x, List::new())
    }

    fn vmeta(m: MetaVar) -> Self {
        Val::Flex(m, List::new())
    }
}

fn lvl2ix(l: Lvl, x: Lvl) -> Ix {
    if x.0 >= l.0 {
        // 语义上不可达：值里出现了超出 quote 层级的 rigid。debug 构建下断言
        // 捕捉，release 保守降级到 0（只出现在显示路径上时会可见）。
        debug_assert!(false, "lvl2ix: {x:?} out of range at {l:?}");
        Ix(0)
    } else {
        Ix(l.0 - x.0 - 1)
    }
}

#[derive(Debug)]
pub(crate) struct UnifyError;

/// 合一失败的**原因分档**（对齐 dpm-nbe 的 `UnifyRes = USucc | UAbs | UIDK`）。
///
/// `UnifyError` 本身保持无字段：53 处构造点不动，分档挂在 [`Infer`] 上——
/// 每个顶层合一入口先 [`Infer::reset_unify_kind`]，失败臂按语义 `note`，
/// 调用方取 [`Infer::unify_kind`] 决定诊断与覆盖处理。这样既拿到三档信息，
/// 又不改 `unify` 的签名与所有既有调用点。
///
/// 默认值 = `Absurd`：**未被显式分档的失败沿用旧行为**（分支不可达）。
/// 这是有意的渐进策略——把"确定无解"与"判不出来"逐点分清需要逐个臂论证，
/// 目前只给"卡住 match 相等性"与"fuel 耗尽"两类标注（P3 第一刀）。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum UnifyKind {
    /// 结构性矛盾：确定无解（`zero ≐ succ _`、不同构造子、不同字面量）。
    Absurd,
    /// 无法判定：既不能证相等、也不是矛盾（卡住 match 的相等性、不可解中性值）。
    Undecided,
    /// 预算耗尽（fuel）：判定不可信，最保守。
    Fuel,
}

impl UnifyKind {
    fn rank(self) -> u8 {
        match self {
            UnifyKind::Absurd => 0,
            UnifyKind::Undecided => 1,
            UnifyKind::Fuel => 2,
        }
    }
}

fn empty_span<T>(data: T) -> Span<T> {
    Span {
        data,
        start_offset: 0,
        end_offset: 0,
        path_id: 0,
    }
}

/// Rc 槽位（Sum 参数 / SumCase typ+datas）的所有权取用：独占时零拷贝，
/// 共享时深拷贝——与迁 Rc 前"按值持有、克隆即深拷贝"的语义一致。
/// match 提取字段 / env 存槽走 Rc 引用计数（O(1)），消费型路径（quote /
/// rename / project）经此取值。
pub(crate) fn rc_take(v: Rc<Val>) -> Val {
    Rc::try_unwrap(v).unwrap_or_else(|v| (*v).clone())
}

/// 错误：人类可读文案 + **可选源码位置**（P10）。
///
/// 保持元组形状：字段 0 仍是文案（`e.0` 的既有用法与 `Display` 文案零漂移），
/// 字段 1 是错误对应的源码 span，供 LSP / 诊断渲染消费。构造用
/// [`Error::new`]（无位置）或 [`Error::at`]（带位置），`to_string()` 永远
/// 只打印文案。
pub struct Error(pub String, pub Option<Span<()>>);

impl Error {
    /// 无位置的错误（沿用旧口径：文案不含行号/列号）。
    pub fn new(msg: impl Into<String>) -> Self {
        Error(msg.into(), None)
    }

    /// 带位置的错误：`span` 指向触发错误的源码片段（通常是模式/构造子的 span）。
    pub fn at(msg: impl Into<String>, span: Span<()>) -> Self {
        Error(msg.into(), Some(span))
    }

    /// 错误对应的源码位置（无则 `None`）。
    pub fn span(&self) -> Option<Span<()>> {
        self.1
    }

    /// 补齐缺失的错误 span（内层已有更具体 span 时保留内层；空 span 不参与定位）。
    pub(crate) fn with_span_if_none(mut self, span: Option<Span<()>>) -> Self {
        if self.1.is_none() {
            if let Some(sp) = span {
                if sp.end_offset > sp.start_offset {
                    self.1 = Some(sp);
                }
            }
        }
        self
    }
}

impl std::fmt::Debug for Error {
    /// 与旧版 `Error(String)` 的 Debug 输出**逐字节一致**（`Error("…")`）：
    /// 多出来的 span 不进 Debug，避免既有 golden（黑盒套件用 `{:?}` 比较）
    /// 与用户可见输出漂移。span 走 [`Error::span`]。
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Error({:?})", self.0)
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

pub struct Infer {
    meta: Vec<MetaEntry>,
    /// meta 覆写的撤销轨迹（性能评审 P0-2）：每次把既有槽从 Unsolved 覆写为
    /// Solved 前，把旧条目 **move** 进这里（零拷贝）。快照 = 记录
    /// `(meta_undo.len(), meta.len())` 两个水位（O(1)，不再全量深拷贝已解
    /// meta 的解值树）；恢复 = 弹栈逆放 + 截断追加槽。只服务
    /// [`Infer::meta_snapshot`] / [`Infer::meta_restore`] 的回滚语义。
    meta_undo: Vec<(usize, MetaEntry)>,
    /// 可变全局表（create_global / change_mutable / get_global 族读写；
    /// L06 同款：单线程 RefCell。参考版随 `Infer` 每次调用新建）。
    pub(crate) mutable_map: RefCell<FxHashMap<SmolStr, Val>>,
    /// simplify decl 表的旁路缓存（性能评审 P1-2）：键 = 源表实例代数
    /// （`Decls::ver`，同 ver ⟹ 同实例同内容；简化表继承源 ver 且 `simpl`
    /// 幂等）。卡住 match 每次消费（quote / rename / unify 的 Match 臂）原
    /// 是 O(#decls) 键克隆 + 逐条 `ty` 深拷贝重建；命中时 O(1) 取共享表。
    /// 每 `Infer` 一份（随运行销毁，条目数 ≈ 处理过的 def 数）。
    simpl_cache: RefCell<FxHashMap<u64, Rc<Decls>>>,
    /// unify 递归深度防护（L13 同款做法）。每次外部配置（unify_catch /
    /// pattern 编译入口）充值；递归中递减，归零即 Err——防索引槽互相嵌入
    /// 的构造子值比较（SuccCase 的 typ 含索引、索引又是 SuccCase）无限递归。
    unify_fuel: std::cell::Cell<u32>,
    /// 卡住 match 相等性比较的**总次数**预算（与 fuel 无关；每顶层合一入口
    /// 重置）。`(Match, Match)` 臂在结构快路径失效后会逐分支在 fresh rigid 下
    /// 重求值；递归 def 的分支体每层再产生新的卡住 match，层级递增、永不结构
    /// 收敛（实测：4 个 def 的 `Eq (add x zero) (add y zero)` 要 256 s 才靠
    /// fuel 停下）。次数预算把它变成"有界失败"，并与孪生版
    /// `bump_spine_iter::MATCH_CMP_BUDGET = 256`（同一"每顶层调用 256 次"口径）
    /// 逐点对齐（review R3/R8：快路径先试，只有慢路径比较才计数）。
    match_cmp_budget: std::cell::Cell<u32>,
    /// 最近一次合一失败的**原因分档**（见 [`UnifyKind`]）。顶层入口 reset、
    /// 失败臂 note、调用方读取；`Cell` 让 `&self` 的 force/quote 路径也能标注。
    unify_kind: std::cell::Cell<UnifyKind>,
    /// 正在展开的 meta 链（跨 meta 环守卫，P5）：force 展开已解 meta 时压栈；
    /// 同一 meta 在栈上再次出现即判定环，返回卡住的 Flex，不再递归烧 fuel。
    /// RefCell 让 &self 的 force 路径可用；展开完成后显式弹栈。
    meta_expanding: RefCell<Vec<MetaVar>>,
    /// 读回（`quote`/`force`）是否发生过**有损降级**：fuel 耗尽后放弃推进替换 /
    /// meta 展开 / prim 归约 / 分支重选，或顶层 `VSub` 未被推开。这种读回会丢掉
    /// 尚未推进的信息，两侧可能被压成同一个项——因此"读回相同"只有在本标记为
    /// false 时才可作为定义相等的证据（见 `unification.rs` 的 Match/Match 臂）。
    lossy_readback: std::cell::Cell<bool>,
    // ── 观察面（LSP 引擎侧接线；docs/l07-lsp-port-2026-11-21.md）──
    /// 采集总闸（默认 false：L07 的 run/bench 口径不带渲染）。
    pub(crate) lsp_collect: bool,
    /// 悬浮表：(使用处 span, 定义处 span, 渲染串)。owned 快照，轮界清空。
    pub(crate) hover_table: Vec<surface::HoverEntry>,
    /// 补全表（当前恒空，契约字段保留）。
    pub(crate) completion_table: Vec<(Span<()>, String)>,
    /// inlay 表：(插入点偏移, ": <type>")。
    pub(crate) inlay_hint_table: Vec<(u32, String)>,
    /// println 通道：(println 体 span, 渲染串)。
    pub(crate) println_spans: Vec<(Span<()>, String)>,
    /// 自检行通道：(decl 下标, "code|module|signal|message")。
    pub(crate) check_issue_lines: Vec<(usize, String)>,
    /// CheckIssues 全局的已排水字节游标（只读排水）。
    issue_drained: usize,
    /// 本轮失败的 decl 名字（opt-in 继续驱动填充）。
    pub(crate) failed_decls: Vec<String>,
    /// 按偏移采集：Some(off) 时只渲染命中该偏移的悬停条目。
    pub(crate) hover_query: Option<usize>,
    /// inlay 可见区：Some((lo,hi)) 时只渲染锚点落在区间内的 inlay。
    pub(crate) inlay_query: Option<(u32, u32)>,
    /// 登记面旁表：全局名 → 定义处 span（def / enum / 构造子限定键）。
    pub(crate) decl_spans: FxHashMap<SmolStr, Span<()>>,
    /// 登记面旁表：全局名 → 登记期渲染串 + final 标记（使用处可直取）。
    pub(crate) decl_pretty: FxHashMap<SmolStr, (Rc<String>, bool)>,
    /// 形状登记（方案 3）：def 名 → 其返回类型里的 match 形状。显示层用它在展开出的
    /// `Val::Match` 上认回 def 名，打出 `g n` 而不是 `match n { … }`（无类型注解的 def 也能保真）。
    pub(crate) decl_shapes: std::cell::RefCell<FxHashMap<SmolStr, Vec<shape::MatchShape>>>,
    /// 构造子 hover 的渲染记忆化（限定键 → 串）。
    pub(crate) ctor_pretty: FxHashMap<SmolStr, Rc<String>>,
}

const UNIFY_FUEL: u32 = 4096;

/// 基准专用燃料覆盖：环境变量 `TYPORT_UNIFY_FUEL`（缺省 = [`UNIFY_FUEL`]）。
/// smalltt 迁移基准（NatConv / TreeConv 等 1e6 级 β 步的转换检查）远超 4096；
/// 显式设置该变量可放大单次合一池。未设置时行为与原来逐位一致。
fn unify_fuel_budget() -> u32 {
    static BUDGET: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    *BUDGET.get_or_init(|| {
        std::env::var("TYPORT_UNIFY_FUEL")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(UNIFY_FUEL)
    })
}

/// 卡住 match 相等性比较的**总次数**上限（每个顶层合一入口一份）。
///
/// 口径（2026-11-08 review R3/R8 修正）：结构快路径**先试**，只有快路径失效、
/// 真正逐分支重求值的比较才计入并消耗；一个顶层 `unify`（每个特化方程 / 每次
/// 分支体检查）最多做 64 次这样的比较，超出按"无法判定为相等"保守失败
/// （L07 P3 记为 `Undecided`）。
///
/// 与孪生 `bump_spine_iter::MATCH_CMP_BUDGET = 256` 完全同口径（此前参考版是
/// "递归深度 40、快路径前检查"，与孪生的"总次数 64、快路径后计数"不同构，
/// 会产生双向判定漂移——见 `docs/review-l07-hardening-2026-11-08/FINAL.md`
/// 的 R3）。256 次足以覆盖 `Vec`/`add` 这类教学负载；已知取舍：合法但
/// **>256 次比较**的深/宽嵌套会报"无法判定"（启发式上限，文档化）。
pub(crate) const MATCH_CMP_BUDGET: u32 = 256;

/// [`Infer::meta_snapshot`] 的回滚句柄：undo 轨迹与 meta 表的两个水位
/// （undo-log 方案，见 [`Infer::meta_snapshot`] 文档）。
#[derive(Debug, Clone, Copy)]
pub(crate) struct MetaSnapshot {
    undo_len: usize,
    meta_len: usize,
}

/// 词法上下文中的一项（外层→内层序）。meta 类型只需要对真正的绑定器
/// （`Bind`）抽象；`let` 定义（`Define`）已经被求值成值，绝不能把它
/// 的原始右端项重新包进 `Let` 再求值：那会在每次求解 meta 时重算整段
/// 局部定义（昂贵的字段表达式会烧光共享 fuel 池，却与 meta 类型无关）。
/// 这里保存两类条目，`close_tm_to_binds` 负责把引用到的 `Define` 内联为其项。
enum CloseLocal {
    Bind { name: Span<SmolStr>, ty: Rc<Tm> },
    Define { tm: Rc<Tm> },
}

fn collect_close_locals(l: &Locals, out: &mut Vec<CloseLocal>) {
    match l {
        Locals::Here => {}
        Locals::Bind(rest, name, ty) => {
            collect_close_locals(rest, out);
            out.push(CloseLocal::Bind {
                name: name.clone(),
                ty: ty.clone(),
            });
        }
        Locals::Define(rest, _name, _ty, tm) => {
            collect_close_locals(rest, out);
            out.push(CloseLocal::Define { tm: tm.clone() });
        }
    }
}

/// 把 `tm` 的自由 de Bruijn 变量从旧上下文（`old_n` 个槽）搬到只含
/// `Bind` 槽的新上下文（当前作用域里共 `target_n` 个保留绑定器）。
/// `slots` 是旧上下文的外层→内层槽表（长度 >= old_n）。
/// 返回 `None` 表示遇到无法表示的自由变量（调用方回退到旧的 close_ty，
/// 不允许静默改错作用域）。
fn close_tm_to_binds(
    tm: &Tm,
    old_n: u32,
    target_n: u32,
    slots: &[CloseLocal],
    depth: u32,
    inline_budget: &mut u32,
) -> Option<Tm> {
    let go = |t: &Tm,
              old_n: u32,
              target_n: u32,
              depth: u32,
              budget: &mut u32|
     -> Option<Tm> { close_tm_to_binds(t, old_n, target_n, slots, depth, budget) };
    match tm {
        Tm::Var(ix) => {
            if ix.0 < depth {
                return Some(Tm::Var(*ix));
            }
            let free = (ix.0 - depth) as i64;
            let level = (old_n as i64) - 1 - free;
            if level < 0 || level >= slots.len() as i64 || level >= old_n as i64 {
                return None;
            }
            let j = level as u32;
            match &slots[j as usize] {
                CloseLocal::Bind { .. } => {
                    // 保留绑定器的外层序下标：第 k 个 Bind 在外层序中的序号。
                    let kept_idx = slots[..=j as usize]
                        .iter()
                        .filter(|s| matches!(s, CloseLocal::Bind { .. }))
                        .count() as u32
                        - 1;
                    if kept_idx >= target_n {
                        return None;
                    }
                    Some(Tm::Var(Ix(target_n - 1 - kept_idx + depth)))
                }
                CloseLocal::Define { tm } => {
                    if *inline_budget == 0 {
                        return None;
                    }
                    *inline_budget -= 1;
                    // 定义的右端项是在“此前局部变量”的上下文中写的（大小 j）。
                    close_tm_to_binds(tm, j, target_n, slots, depth, inline_budget)
                }
            }
        }
        Tm::Decl(_) | Tm::U | Tm::Meta(_) | Tm::LiteralType | Tm::LiteralIntro(_)
        | Tm::Prim(_) => Some(tm.clone()),
        Tm::Obj(h, name) => Some(Tm::Obj(
            Box::new(go(h, old_n, target_n, depth, inline_budget)?),
            name.clone(),
        )),
        Tm::Lam(name, icit, body) => Some(Tm::Lam(
            name.clone(),
            *icit,
            Rc::new(go(body, old_n, target_n, depth + 1, inline_budget)?),
        )),
        Tm::App(f, a, icit) => Some(Tm::App(
            Box::new(go(f, old_n, target_n, depth, inline_budget)?),
            Box::new(go(a, old_n, target_n, depth, inline_budget)?),
            *icit,
        )),
        Tm::AppPruning(h, pr) => Some(Tm::AppPruning(
            Box::new(go(h, old_n, target_n, depth, inline_budget)?),
            pr.clone(),
        )),
        Tm::Pi(name, icit, a, b) => Some(Tm::Pi(
            name.clone(),
            *icit,
            Rc::new(go(a, old_n, target_n, depth, inline_budget)?),
            Rc::new(go(b, old_n, target_n, depth + 1, inline_budget)?),
        )),
        Tm::Let(name, ty, val, body) => Some(Tm::Let(
            name.clone(),
            Box::new(go(ty, old_n, target_n, depth, inline_budget)?),
            Box::new(go(val, old_n, target_n, depth, inline_budget)?),
            Box::new(go(body, old_n, target_n, depth + 1, inline_budget)?),
        )),
        Tm::Sum(name, params, cases) => {
            let mut ps = Vec::with_capacity(params.len());
            for (n, v, t, i) in params {
                ps.push((
                    n.clone(),
                    go(v, old_n, target_n, depth, inline_budget)?,
                    go(t, old_n, target_n, depth, inline_budget)?,
                    *i,
                ));
            }
            Some(Tm::Sum(name.clone(), ps, cases.clone()))
        }
        Tm::SumCase {
            typ,
            case_name,
            datas,
        } => {
            let mut ds = Vec::with_capacity(datas.len());
            for (n, v, i) in datas {
                ds.push((
                    n.clone(),
                    go(v, old_n, target_n, depth, inline_budget)?,
                    *i,
                ));
            }
            Some(Tm::SumCase {
                typ: Box::new(go(typ, old_n, target_n, depth, inline_budget)?),
                case_name: case_name.clone(),
                datas: ds,
            })
        }
        Tm::Match(scrut, cases) => {
            let scrut = go(scrut, old_n, target_n, depth, inline_budget)?;
            let mut cs = Vec::with_capacity(cases.len());
            for (p, b) in cases {
                let inner = depth + p.bind_count();
                cs.push((
                    p.clone(),
                    go(b, old_n, target_n, inner, inline_budget)?,
                ));
            }
            Some(Tm::Match(Box::new(scrut), cs))
        }
    }
}

/// 元变量类型的正确闭合：对真正的 `Bind` 槽做 Π，`Define` 槽不重新求值。
/// 旧实现用 `close_ty(cxt.locals, ...)`，把每个局部 let 的原始右端项包成
/// `Tm::Let`；求解时 `lams` 为取下一个 Π 会重新求值这些 Let，昂贵字段
/// 表达式会重算并耗尽共享 fuel（07-registers 的 `Vec[ModuleDef] 0` 求解）。
fn close_meta_ty(cxt: &Cxt, ty: Tm) -> Option<Tm> {
    let mut locals = Vec::new();
    collect_close_locals(&cxt.locals, &mut locals);
    if locals.len() as u32 != cxt.lvl.0 {
        return None;
    }
    let mut budget = 100_000u32;
    let mut binds: Vec<(Span<SmolStr>, Tm, u32)> = Vec::new();
    let mut slot = 0usize;
    let mut kept = 0u32;
    for l in &locals {
        if let CloseLocal::Bind { name, ty: bty } = l {
            // 该绑定器的类型项写在“此前局部变量”的旧上下文（大小 slot）里；
            // 新上下文里在它前面已有 kept 个保留绑定器。
            let dom = close_tm_to_binds(bty, slot as u32, kept, &locals[..slot], 0, &mut budget)?;
            binds.push((name.clone(), dom, kept));
            kept += 1;
        }
        slot += 1;
    }
    let body = close_tm_to_binds(&ty, cxt.lvl.0, kept, &locals, 0, &mut budget)?;
    let mut out = body;
    for (name, dom, _) in binds.into_iter().rev() {
        out = Tm::Pi(name, Icit::Expl, Rc::new(dom), Rc::new(out));
    }
    Some(out)
}

impl Infer {
    pub fn new() -> Self {
        Self {
            meta: vec![],
            meta_undo: vec![],
            mutable_map: RefCell::new(FxHashMap::default()),
            simpl_cache: RefCell::new(FxHashMap::default()),
            unify_fuel: std::cell::Cell::new(unify_fuel_budget()),
            match_cmp_budget: std::cell::Cell::new(MATCH_CMP_BUDGET),
            unify_kind: std::cell::Cell::new(UnifyKind::Absurd),
            meta_expanding: RefCell::new(Vec::new()),
            lossy_readback: std::cell::Cell::new(false),
            lsp_collect: false,
            hover_table: Vec::new(),
            completion_table: Vec::new(),
            inlay_hint_table: Vec::new(),
            println_spans: Vec::new(),
            check_issue_lines: Vec::new(),
            issue_drained: 0,
            failed_decls: Vec::new(),
            hover_query: None,
            inlay_query: None,
            decl_spans: FxHashMap::default(),
            decl_pretty: FxHashMap::default(),
            decl_shapes: std::cell::RefCell::new(FxHashMap::default()),
            ctor_pretty: FxHashMap::default(),
        }
    }

    fn new_meta(&mut self, a: VTy) -> MetaVar {
        self.meta.push(MetaEntry::Unsolved(a));
        MetaVar(self.meta.len() as u32 - 1)
    }

    /// 覆写既有 meta 槽为已解：旧条目 move 进撤销轨迹（零拷贝），快照回滚
    /// 时按 LIFO 逆放。所有 `self.meta[i]` 的覆写必须走这里（`new_meta` 的
    /// 追加槽由快照的 meta_len 水位覆盖，不入轨迹）。
    fn overwrite_meta(&mut self, m: MetaVar, entry: MetaEntry) {
        let old = std::mem::replace(&mut self.meta[m.0 as usize], entry);
        self.meta_undo.push((m.0 as usize, old));
    }

    /// 生成一个元变量：类型按当前上下文封口，项形如 `?m <pruning>`（只取可见参数）。
    fn fresh_meta(&mut self, decl: &Decls, cxt: &Cxt, a: VTy) -> Tm {
        let quoted = self.quote(decl, cxt.lvl, a);
        let closed = match close_meta_ty(cxt, quoted.clone()) {
            Some(closed) => closed,
            // 无法表示（例如类型真的引用了无法内联的局部定义）：回退到旧闭合，
            // 保持行为不变；不静默丢变量。
            None => close_ty(cxt.locals.clone(), quoted),
        };
        let m = self.new_meta(self.eval(decl, &List::new(), &closed));
        Tm::AppPruning(Box::new(Tm::Meta(m)), cxt.pruning.clone())
    }

    fn lookup_meta(&self, m: MetaVar) -> &MetaEntry {
        &self.meta[m.0 as usize]
    }

    /// 元变量快照 / 回滚：模式编译的可达性探测在"临时状态"里做合一，
    /// 探测期间解出的 meta 全部丢弃。
    ///
    /// 性能评审 P0-2：快照原是 `Vec<MetaEntry>` 全量深拷贝——`Solved(Val,
    /// VTy)` 条目带解值，每次快照 = 全部已解 meta 的解值树克隆
    /// （C 构造子 × O(M·size)，probe_accessible 逐构造子各来一次）。现为
    /// undo-log 水位：覆写走 [`Infer::overwrite_meta`]（旧条目 move 入
    /// `meta_undo`），追加槽由 `meta_len` 水位覆盖——快照 O(1)，恢复只逆放
    /// 快照后发生的覆写。
    pub(crate) fn meta_snapshot(&self) -> MetaSnapshot {
        MetaSnapshot {
            undo_len: self.meta_undo.len(),
            meta_len: self.meta.len(),
        }
    }

    pub(crate) fn meta_restore(&mut self, snap: MetaSnapshot) {
        // 先逆放覆写（轨迹 LIFO；后入的条目对应后发生的覆写——同槽多次覆写
        // 逐层还原），再截断快照后追加的槽。逆放可能触及 ≥ meta_len 的槽
        // （快照后 push 又被覆写的），随后 truncate 一并丢弃——顺序不可换
        // （先截断会越界写）。
        while self.meta_undo.len() > snap.undo_len {
            let (i, old) = self.meta_undo.pop().expect("meta_undo 水位不变式");
            self.meta[i] = old;
        }
        self.meta.truncate(snap.meta_len);
    }

    /// 给 unify/force 的共享 fuel 池充值（外层合一入口调用）。
    pub(crate) fn meta_refuel(&self) {
        self.unify_fuel.set(unify_fuel_budget());
    }

    /// fuel 是否已耗尽（本编译单元的共享池）。错误诊断用：特化方程失败
    /// 时区分"结构冲突（真 absurd）"与"预算耗尽（假 absurd）"。
    pub(crate) fn fuel_exhausted(&self) -> bool {
        self.unify_fuel.get() == 0
    }

    /// 顶层合一入口调用：每份"卡住 match 比较次数"预算重置（与孪生版
    /// "每次 `unify_iter` 调用一份"同口径，review R3）。
    pub(crate) fn reset_match_cmp_budget(&self) {
        self.match_cmp_budget.set(MATCH_CMP_BUDGET);
    }

    /// 进入一次"真正的"卡住 match 逐分支比较（结构快路径失效之后）时消耗
    /// 一次预算；返回 `false` 表示预算耗尽（调用方按"无法判定为相等"失败）。
    pub(crate) fn burn_match_cmp_budget(&self) -> bool {
        let b = self.match_cmp_budget.get();
        if b == 0 {
            false
        } else {
            self.match_cmp_budget.set(b - 1);
            true
        }
    }

    /// 顶层合一入口调用：把"失败原因"重置为中性值（`Absurd`，沿用旧口径）。
    pub(crate) fn reset_unify_kind(&self) {        self.unify_kind.set(UnifyKind::Absurd);
    }

    /// 失败臂调用：按"最不结论化"的语义累积（`Absurd < Undecided < Fuel`）。
    /// 一处判不出 ⇒ 整个方程判不出；一处预算耗尽 ⇒ 整个结果不可信。
    pub(crate) fn note_unify_kind(&self, k: UnifyKind) {
        let cur = self.unify_kind.get();
        if k.rank() > cur.rank() {
            self.unify_kind.set(k);
        }
    }

    /// 读取当前失败原因（只在 `unify` 返回 `Err` 后有意义）。
    pub(crate) fn unify_kind(&self) -> UnifyKind {
        self.unify_kind.get()
    }

    /// 合一器**参数视角**的 WHNF：与 `force` 相同，但不做 Match 重选。
    /// `invert` / `prune_vflex` 关心的是"元变量被应用在哪些**槽位**上"
    /// ——槽位引用（`Rigid(x)`）本身就是作用域事实，分支内的精化等式
    /// （x := zero）不改变槽位的存在；在它们身上展开反而会把可逆 spine
    /// 变成含构造子值的不可逆 spine。
    pub(crate) fn force_arg(&self, decl: &Decls, t: Val) -> Val {
        // 精化包裹的槽位：逐层解包看裸形态（subst_cxt 可叠加——嵌套 match
        // 的上下文被外层臂与内层臂各包一次）。解到底仍是 bare rigid ⇒ 槽位
        // 保留（对齐旧"pm_defs 不参与 invert"的行为——旧版此处读到的正是
        // 未展开的 Rigid(x)）；其余形态全量 force 推开。
        let mut cur = &t;
        while let Val::VSub(v, _) = cur {
            cur = v;
        }
        match cur {
            Val::Rigid(x, sp) if sp.is_empty() => Val::Rigid(*x, sp.clone()),
            Val::Rigid(..) | Val::Match(..) => t,
            _ => self.force(decl, t),
        }
    }

    /// 把值更新到 metacontext / 模式特化的当前状态：元变量探测 + decl 表
    /// 展开 + 卡住投影的再投影 + 模式精化展开。深度防护：meta 解链可能
    /// 形成间接环（solve 无跨 meta occurs check），展开会无限递归——只在
    /// **展开递归**时消耗 fuel（高频直通路径不消耗），fuel 耗尽时停止
    /// 展开，把值当作未解处理。
    pub fn force(&self, decl: &Decls, t: Val) -> Val {
        prof::bump(&prof::FORCE);
        match t {
            Val::Flex(m, sp) => {
                let solved = match self.lookup_meta(m) {
                    MetaEntry::Solved(v, _) => Some(v.clone()),
                    MetaEntry::Unsolved(_) => None,
                };
                match solved {
                    Some(t_solved) => {
                        // P5 跨 meta 环守卫：同一 meta 已在展开栈上 ⇒ 环。
                        // 返回卡住的 Flex（与 fuel 耗尽的降级同形），把
                        // "靠 fuel 兜底"变成确定性的有界终止。
                        if self.meta_expanding.borrow().contains(&m) {
                            if LOOP_DEBUG.load(Ordering::Relaxed) {
                                eprintln!("  force meta cycle at {}", m.0);
                            }
                            // 放弃展开 = 读回有损：解还没推进就被压成卡住 Flex。
                            self.lossy_readback.set(true);
                            return Val::Flex(m, sp);
                        }
                        if !burn(&self.unify_fuel) {
                            self.lossy_readback.set(true);
                            return Val::Flex(m, sp);
                        }
                        if LOOP_DEBUG.load(Ordering::Relaxed) && self.unify_fuel.get() < 2200 {
                            eprintln!("  force-expand meta {} (fuel {})", m.0, self.unify_fuel.get());
                        }
                        self.meta_expanding.borrow_mut().push(m);
                        let out = self.force(decl, self.v_app_sp(decl, t_solved, sp));
                        // 展开完成：弹出本次压栈的条目（rposition 容错嵌套）
                        let mut st = self.meta_expanding.borrow_mut();
                        if let Some(i) = st.iter().rposition(|x| *x == m) {
                            st.remove(i);
                        }
                        drop(st);
                        out
                    }
                    None => Val::Flex(m, sp),
                }
            }
            // 显式替换（dpm-nbe `frc`）：把模式精化的解推进值的结构。入口
            // 不烧 fuel——真正的精化传播只发生在被解变量的读点（frcs 的
            // Rigid 臂 lookup 命中时烧 1），对齐旧 pm_defs 时代
            // "force(Rigid) 查表展开烧 1"的燃烧剖面；包裹/组合的机械开销
            // 免费。fuel 耗尽的降级点也在 lookup 命中处（返回裸 rigid）。
            Val::VSub(v, sub) => self.frcs(decl, &sub, (*v).clone()),
            // 卡住的 match：scrutinee 是在 match 创建之后才被特化/解出时，
            // 这里重新尝试选分支。没有这一步，精化无法传播进"卡住 match
            // 里面"（期望类型 `Eq (add a zero) a` 的 `add a zero` 就是它）。
            Val::Match(s, env, cases, pending) => {
                let s2 = self.force(decl, (*s).clone());
                if let Val::SumCase { .. } = &s2 {
                    if burn(&self.unify_fuel) {
                        if let Some((tm, env2)) =
                            Compiler::eval_aux(self, decl, &s2, &env, &cases)
                        {
                            // 分支选中：先在值层应用卡住期累积的实参（值无需
                            // quote，作用域天然正确；项层 splice 会把实参的
                            // 自由变量引到错误上下文）。
                            let mut v = self.eval(decl, &env2, tm);
                            for (u, i) in pending.iter().cloned() {
                                v = self.v_app(decl, v, u, i);
                            }
                            return self.force(decl, v);
                        }
                    } else {
                        // fuel 耗尽、分支没选：scrutinee 已是构造子却被压成卡住 match。
                        self.lossy_readback.set(true);
                    }
                }
                // ★ case-tree 组合（2026-12-04，分配律）：scrutinee 本身是**另一个卡住
                // 匹配**时，把外层匹配下推进内层分支体：
                //     match (match u { inner }) { outer } ≡ match u { compose(inner, outer) }
                // 每组合一次嵌套层数**减少一层**，因此必然终止。
                // 层级推导见 `compose_case_trees`（env 相同，无需跨 env 重定位）。
                // 见 docs/l07-stuck-match-case-tree-composition.md。
                // **默认关闭**（L07_COMPOSE=1 才启用）：本轮实测该重写仍有层级错位
                // （`unbound de Bruijn index`），说明 `b2` 的 depth 处理还不正确。
                // 保持关闭 = 行为与修复前一致（健全性不受影响，只是完备性没提升）。
                // 见 docs/l07-stuck-match-case-tree-composition.md §4。
                if std::env::var_os("L07_COMPOSE").is_some() {
                    if let Val::Match(u2, env2, inner_cs, inner_pending) = &s2 {
                        // **长度必须相同**：`b2` 是在外层 `env` 下书写的，而组合结果
                        // 将在 `env2` 下求值（内层 match 的捕获环境）。两者的 de Bruijn
                        // 基准长度不等时，`b2` 的 env 引用会错位。
                        // 注意**内容**可以不同：`frcs` 精化会给 env 包 `VSub`，长度不变。
                        if env.len() != env2.len() {
                            return Val::Match(s, env, cases, pending);
                        }
                        if !burn(&self.unify_fuel) {
                            self.lossy_readback.set(true);
                            return Val::Match(Rc::new(s2), env, cases, pending);
                        }
                        let composed = compose_case_trees(inner_cs.as_ref(), cases.as_ref());
                        let mut merged = inner_pending.clone();
                        merged.extend(pending.iter().cloned());
                        return self.force(
                            decl,
                            Val::Match(u2.clone(), env2.clone(), Rc::new(composed), merged),
                        );
                    }
                }
                Val::Match(s, env, cases, pending)
            }
            Val::Decl(name, sp) => match decl.get(&name) {
                // L13 式 prim：归约函数挂在 decl 条目上；spine 是应用实参。
                Some(e) if e.prim.is_some() => {
                    if burn(&self.unify_fuel) {
                        let mut args: Vec<Val> =
                            sp.iter().map(|(v, _)| self.force(decl, v.clone())).collect();
                        args.reverse();
                        if let Some(v) = (e.prim.as_ref().unwrap().0)(self, decl, &args) {
                            return self.force(decl, v);
                        }
                    } else {
                        // fuel 耗尽：prim 未归约就返回卡住形态 = 读回有损。
                        self.lossy_readback.set(true);
                    }
                    Val::Decl(name, sp)
                }
                // unfold 前先检查自引用占位（递归 def 的占位值与 simpl_decl
                // 的中性条目都是 `Decl(自身名, [])`）：v_app_sp 后仍是原值，
                // unfold 永无进展，只会自旋烧光 fuel 池。直接按中性返回。
                Some(e)
                    if !matches!(&e.val, Val::Decl(n2, s2) if *n2 == *name && s2.is_empty())
                        && burn(&self.unify_fuel) =>
                {
                    let recursive = self_ref_decl(&e.val, name.as_str(), 0);
                    let unfolded = self.force(decl, self.v_app_sp(decl, e.val.clone(), sp.clone()));
                    // 递归调用在中性参数上展开后若只得到卡住的 match，保留调用
                    // 身份（Decl(name, spine)）而非匿名 case 树。
                    if recursive && matches!(unfolded, Val::Match(..)) {
                        Val::Decl(name, sp)
                    } else {
                        unfolded
                    }
                }
                None => Val::Decl(name, sp),
                // 自引用占位（递归 def 的占位值与 simpl_decl 的中性条目）：
                // unfold 永无进展，不展开是**正确**的，不算有损。
                Some(e) if matches!(&e.val, Val::Decl(n2, s2) if *n2 == *name && s2.is_empty()) => {
                    Val::Decl(name, sp)
                }
                // 其余 = guard 里的 burn 落空：本可展开的 def 因 fuel 耗尽没展开
                // ⇒ 读回有损（丢失的展开可能正是两侧的唯一差别）。
                _ => {
                    self.lossy_readback.set(true);
                    Val::Decl(name, sp)
                }
            },
            // 卡住的内建：实参按自然序（应用序）交给对应 builtin 体归约
            // （L06 builtin 注册表的全部函数体）；元数不足 / 实参不合 /
            // 缺名时保持卡住。名字 + 实参 spine 由 eval(Tm::Prim) 构造。
            // 实参先 force 再检查字面量：spine 槽可能存的是**未归约的嵌套
            // prim**（如 change_mutable 存的 `f old`、源码里的嵌套应用），
            // 不 force 则外层永远过不了字面量检查，prim 链失去可组合性
            // （与 Val::Obj 分支先 force 头部的纪律对齐）。
            Val::Prim(name, sp) => {
                if burn(&self.unify_fuel) {
                    let mut args: Vec<Val> =
                        sp.iter().map(|(v, _)| self.force(decl, v.clone())).collect();
                    args.reverse(); // spine 头 = 最后应用 → 自然序
                    if let Some(v) = self.prim_reduce(decl, &name, &args) {
                        return self.force(decl, v);
                    }
                } else {
                    // fuel 耗尽：prim 未归约。
                    self.lossy_readback.set(true);
                }
                Val::Prim(name, sp)
            }
            Val::Obj(v, name, sp) => {
                let v = self.force(decl, (*v).clone());
                match project(&v, &name) {
                    Some(p) if burn(&self.unify_fuel) => {
                        self.force(decl, self.v_app_sp(decl, p, sp))
                    }
                    Some(_) => {
                        // 投影本可展开，但 fuel 耗尽 ⇒ 卡住 = 有损。
                        self.lossy_readback.set(true);
                        Val::Obj(Rc::new(v), name, sp)
                    }
                    None => Val::Obj(Rc::new(v), name, sp),
                }
            }
            t => t,
        }
    }

    /// 把替换 `σ` 推进值 `v` 的结构（dpm-nbe `frcS`）。与 `force` 的分工：
    /// σ 是本次精化的局部解，只作用于**被包裹过**的值；头部与 scrutinee
    /// 推进、闭包 env 逐槽包裹（惰性，不进入闭包体重求值）；spine 槽与
    /// Sum/SumCase 槽**只包裹不物化**（见下各行内注释——槽位引用是作用域
    /// 事实，物化会破坏后续 solve 的 invert）。
    fn frcs(&self, decl: &Decls, sub: &Rc<Subst>, v: Val) -> Val {
        if sub.is_empty() {
            return self.force(decl, v);
        }
        match v {
            // 内层先应用、外层后应用：组合后一次推进（frcS (subst sb sb') v）
            Val::VSub(v2, sub2) => {
                let composed = Subst::compose(sub, &sub2);
                self.frcs(decl, &composed, (*v2).clone())
            }
            // 被解变量的读点：lookup 命中（真正的精化传播）烧 1 fuel——
            // 对齐旧 pm_defs 的 force(Rigid) 查表展开烧 1 剖面；fuel 耗尽
            // 按未解处理（返回裸 rigid，有界降级，防闭环无限推进，也断了
            // v_app ↔ force 在 fuel=0 角落的互递归）。未命中零成本直通。
            // 解出值按应用序（spine 尾到头）经 v_app 拼接（λ ⇒ β；Match ⇒
            // pending；中性头 ⇒ spine）——对应 dpm-nbe
            // `napp (lookupSub sb v) (frcS sb sp)`。解值带实参但头不可应用
            // （对非函数解变量做应用的 ill-typed 形态）时保持卡住，不进
            // v_app（η 臂的 v_applicable 守卫同款加固）。
            Val::Rigid(x, sp) => {
                let mut head = match sub.lookup_hit(x) {
                    Some(hit) => {
                        if !burn(&self.unify_fuel) {
                            return Val::Rigid(x, sp);
                        }
                        self.force(decl, hit)
                    }
                    None => Val::vvar(x),
                };
                // 头不可应用守卫：比 η 臂共用的 `v_applicable` **多放行 Lam**
                // ——解值是 λ 且读点带实参是良型形态（β 应用），卡住反而与
                // 孪生 `vapp_ok`（Clo tag 放行）分裂（D4-F1 对齐：只改 frcs
                // 读点，η 臂的 v_applicable 语义不变——λ 与不可应用值相遇
                // 在那里仍不展开）。
                if !sp.is_empty() && !matches!(head, Val::Lam(..)) && !v_applicable(&head) {
                    return Val::Rigid(x, sp);
                }
                let args: Vec<(Val, Icit)> = sp.iter().cloned().collect();
                for (u, i) in args.into_iter().rev() {
                    head = self.v_app(decl, head, wrap_sub(sub, u), i);
                }
                head
            }
            // 中性头的 spine 槽只**包裹**不推进——槽位引用是作用域事实，
            // 物化会破坏后续 solve 的 invert（与 force_arg 的分工同一理由；
            // 旧 force 也从不触碰 spine 槽）。包裹后交回 force 重走既有臂
            // （meta 解 / decl 展开 / prim 归约 / 投影），保持"σ 之下的值
            // force 到同一 WHNF 形态"的旧语义。
            Val::Flex(m, sp) => self.force(decl, Val::Flex(m, self.wrap_sp(sub, sp))),
            Val::Decl(name, sp) => self.force(decl, Val::Decl(name, self.wrap_sp(sub, sp))),
            Val::Prim(name, sp) => self.force(decl, Val::Prim(name, self.wrap_sp(sub, sp))),
            Val::Obj(o, name, sp) => self.force(decl, Val::Obj(
                Rc::new(self.frcs(decl, sub, (*o).clone())),
                name,
                self.wrap_sp(sub, sp),
            )),
            // 闭包 env 逐槽包裹（dpm-nbe `subst sb cl` 的惰性形态）
            Val::Lam(x, i, cl) => Val::Lam(x, i, Closure(self.frcs_env(sub, &cl.0), cl.1)),
            Val::Pi(x, i, a, cl) => Val::Pi(
                x,
                i,
                Rc::new(self.frcs(decl, sub, (*a).clone())),
                Closure(self.frcs_env(sub, &cl.0), cl.1),
            ),
            // Sum/SumCase 的槽位同样只包裹（旧 force 不进入这些结构）
            Val::Sum(name, params, cases) => {
                let _g = phases::enter(&phases::FRCS_SUM_NS);
                Val::Sum(
                name,
                Rc::new(
                    params
                        .iter()
                        .map(|(n, v, t, i)| {
                            (
                                n.clone(),
                                Rc::new(wrap_sub(sub, rc_take(v.clone()))),
                                Rc::new(wrap_sub(sub, rc_take(t.clone()))),
                                *i,
                            )
                        })
                        .collect::<Vec<_>>(),
                ),
                // 构造子名单只有**名字**（没有 `Val`），σ 永远影响不到它——直接共享
                // `Rc`，不再深拷 128 个 `Span`。改内联表示后这里曾误用
                // `Rc::new((*cases).clone())`，把 128 次廉价 `Rc` bump 变成 128 次
                // 元素拷贝（实测 frcs 3.3 → 17.8 ms），共享后归零。
                cases,
            )
            }
            Val::SumCase {
                typ,
                case_name,
                datas,
            } => Val::SumCase {
                typ: Rc::new(wrap_sub(sub, rc_take(typ))),
                case_name,
                datas: Rc::new(
                    datas
                        .iter()
                        .map(|(n, v, i)| {
                            (n.clone(), Rc::new(wrap_sub(sub, rc_take(v.clone()))), *i)
                        })
                        .collect::<Vec<_>>(),
                ),
            },
            // scrutinee **推进**（重选分支需要解出的构造子值）；捕获 env 与
            // pending 只包裹。交回 force：scrutinee 若已是构造子值，force 的
            // Match 臂按同一纪律重选分支
            Val::Match(s, env, cases, pending) => self.force(
                decl,
                Val::Match(
                    Rc::new(self.frcs(decl, sub, (*s).clone())),
                    self.frcs_env(sub, &env),
                    cases,
                    pending
                        .into_iter()
                        .map(|(u, i)| (wrap_sub(sub, u), i))
                        .collect(),
                ),
            ),
            t => t,
        }
    }

    fn wrap_sp(&self, sub: &Rc<Subst>, sp: Spine) -> Spine {
        if sp.is_empty() {
            return sp;
        }
        sp.map(|(v, i)| (wrap_sub(sub, v.clone()), *i))
    }

    fn frcs_env(&self, sub: &Rc<Subst>, env: &Env) -> Env {
        if sub.is_empty() {
            return env.clone();
        }
        env.map(|v| Val::VSub(Rc::new(v.clone()), sub.clone()))
    }

    /// 卡住内建的归约体（L06 builtin 注册表的逐句移植，force 时触发）。
    /// `args` 自然序（最先应用在前）；元数 / 字面量检查与 L06 的
    /// `PrimFunc` 逐条对应，不满足即 None 保持卡住。文件族 IO 失败同样
    /// 保持卡住（None，与实参非字面量同口径）——源码可达路径不 panic。
    pub(crate) fn prim_reduce(&self, decl: &Decls, name: &str, args: &[Val]) -> Option<Val> {
        let lit = |v: &Val| match v {
            Val::LiteralIntro(s) => Some(s.data.clone()),
            _ => None,
        };
        match name {
            "string_concat" => {
                if args.len() < 2 {
                    return None;
                }
                match (&args[0], &args[1]) {
                    (Val::LiteralIntro(a), Val::LiteralIntro(b)) => {
                        Some(Val::LiteralIntro(a.clone().map(|_| format!("{}{}", a.data, b.data))))
                    }
                    _ => None,
                }
            }
            "str_eq" => {
                if args.len() < 2 {
                    return None;
                }
                match (lit(&args[0]), lit(&args[1])) {
                    (Some(a), Some(b)) => {
                        let s = if a == b { "true" } else { "false" };
                        Some(Val::LiteralIntro(empty_span(s.to_string())))
                    }
                    _ => None,
                }
            }
            "str_indent2" => {
                if args.is_empty() {
                    return None;
                }
                match lit(&args[0]) {
                    Some(s) => Some(Val::LiteralIntro(empty_span(s.replace('\n', "\n  ")))),
                    None => None,
                }
            }
            "report_check_issue" => {
                if args.len() < 4 {
                    return None;
                }
                let get = |i: usize| lit(&args[i]).unwrap_or_default();
                let (code, module, signal, message) = (get(0), get(1), get(2), get(3));
                if code.is_empty() || module.is_empty() {
                    return Some(Val::U);
                }
                let line = format!("{}|{}|{}|{}", code, module, signal, message);
                let mut map = self.mutable_map.borrow_mut();
                let existing = match map.get("CheckIssues") {
                    Some(v) => lit(v).unwrap_or_default(),
                    None => String::new(),
                };
                if !existing.split('\n').any(|l| l == line) {
                    let next = if existing.is_empty() {
                        line
                    } else {
                        format!("{}\n{}", existing, line)
                    };
                    map.insert("CheckIssues".into(), Val::LiteralIntro(empty_span(next)));
                }
                Some(Val::U)
            }
            "string_to_global_type" => {
                if args.is_empty() {
                    return None;
                }
                match lit(&args[0]) {
                    // 登记名给登记**类型**（类型即值）；未登记名返回以其自身
                    // 名字的卡住 Decl——动态类型的逃逸舱口（L06 同款），后续
                    // unify 里按宽松臂处理
                    Some(a) => Some(match decl.get(a.as_str()) {
                        Some(e) => e.ty.clone(),
                        None => Val::Decl(SmolStr::new(a), List::new()),
                    }),
                    None => None,
                }
            }
            "create_global" => {
                if args.len() < 2 {
                    return None;
                }
                match lit(&args[0]) {
                    Some(a) => {
                        self.mutable_map.borrow_mut().insert(SmolStr::new(a), args[1].clone());
                        Some(Val::U)
                    }
                    None => None,
                }
            }
            "change_mutable" => {
                if args.len() < 2 {
                    return None;
                }
                match lit(&args[0]) {
                    Some(a) => {
                        // 先取旧值并结束借用，再求值 f——f 的求值可能再触发
                        // 任何 prim（get_global 等），持有借用会 BorrowError
                        let old = self.mutable_map.borrow().get(a.as_str()).cloned();
                        if let Some(old) = old {
                            let new = self.v_app(decl, args[1].clone(), old, Icit::Expl);
                            self.mutable_map.borrow_mut().insert(SmolStr::new(a), new);
                        }
                        Some(Val::U)
                    }
                    None => None,
                }
            }
            "get_global" => {
                if args.is_empty() {
                    return None;
                }
                // 缺名保持卡住（None），不 panic
                match lit(&args[0]) {
                    Some(a) => self.mutable_map.borrow().get(SmolStr::new(a).as_str()).cloned(),
                    None => None,
                }
            }
            "get_global_default" => {
                if args.len() < 2 {
                    return None;
                }
                match lit(&args[0]) {
                    Some(a) => Some(
                        self.mutable_map
                            .borrow()
                            .get(SmolStr::new(a).as_str())
                            .cloned()
                            .unwrap_or_else(|| args[1].clone()),
                    ),
                    None => None,
                }
            }
            "change_mutable_default" => {
                if args.len() < 3 {
                    return None;
                }
                match lit(&args[0]) {
                    Some(a) => {
                        let existing = self.mutable_map.borrow().get(a.as_str()).cloned();
                        match existing {
                            Some(old) => {
                                let new = self.v_app(decl, args[1].clone(), old, Icit::Expl);
                                self.mutable_map.borrow_mut().insert(SmolStr::new(a), new);
                            }
                            None => {
                                self.mutable_map.borrow_mut().insert(SmolStr::new(a), args[2].clone());
                            }
                        }
                        Some(Val::U)
                    }
                    None => None,
                }
            }
            "file_read_all_text" => {
                if args.is_empty() {
                    return None;
                }
                match lit(&args[0]) {
                    Some(path) => std::fs::read_to_string(&path)
                        .ok()
                        .map(|content| Val::LiteralIntro(empty_span(content))),
                    None => None,
                }
            }
            "file_write_all_text" => {
                if args.len() < 2 {
                    return None;
                }
                match (lit(&args[0]), lit(&args[1])) {
                    (Some(path), Some(content)) => {
                        std::fs::write(&path, &content).ok().map(|()| Val::U)
                    }
                    _ => None,
                }
            }
            "file_append_all_text" => {
                if args.len() < 2 {
                    return None;
                }
                match (lit(&args[0]), lit(&args[1])) {
                    (Some(path), Some(content)) => {
                        use std::io::Write;
                        std::fs::OpenOptions::new()
                            .append(true)
                            .create(true)
                            .open(&path)
                            .and_then(|mut file| write!(file, "{}", content))
                            .ok()
                            .map(|()| Val::U)
                    }
                    _ => None,
                }
            }
            "file_exists" => {
                if args.is_empty() {
                    return None;
                }
                match lit(&args[0]) {
                    Some(path) => {
                        let exists = std::path::Path::new(&path).exists();
                        Some(Val::LiteralIntro(empty_span(if exists {
                            "true".to_string()
                        } else {
                            "false".to_string()
                        })))
                    }
                    None => None,
                }
            }
            "file_delete" => {
                if args.is_empty() {
                    return None;
                }
                match lit(&args[0]) {
                    Some(path) => std::fs::remove_file(&path).ok().map(|()| Val::U),
                    None => None,
                }
            }
            _ => None,
        }
    }

    fn v_meta(&self, m: MetaVar) -> Val {
        match self.lookup_meta(m) {
            MetaEntry::Solved(v, _) => v.clone(),
            MetaEntry::Unsolved(_) => Val::vmeta(m),
        }
    }

    fn closure_apply(&self, decl: &Decls, closure: &Closure, u: Val) -> Val {
        // eval 借用化（P0-1 第 2 步）：直接走读 Rc 闭包体，β 不再深拷贝体
        self.eval(decl, &closure.0.prepend(u), &closure.1)
    }

    /// 把 `u` 应用到 `t`。卡住的 match 把实参收进 `pending`（值层保存）——
    /// scrutinee 归约选中分支后，由 `force` / `eval` 在**值层**逐个应用：
    /// 项层 splice 需要把实参 quote 成项，而实参的自由变量层级可能超出
    /// 捕获 env，无法引到正确上下文。
    fn v_app(&self, decl: &Decls, t: Val, u: Val, i: Icit) -> Val {
        prof::bump(&prof::VAPP);
        match t {
            // 精化包裹的值先推开再分发（eval(App) 等不经 force 的调用点
            // 会把 VSub 头送进来——如臂上下文里 Var 引用了被解槽）
            Val::VSub(..) => {
                let t = self.force(decl, t);
                self.v_app(decl, t, u, i)
            }
            Val::Lam(_, _, closure) => self.closure_apply(decl, &closure, u),
            Val::Flex(m, sp) => Val::Flex(m, sp.prepend((u, i))),
            Val::Rigid(x, sp) => Val::Rigid(x, sp.prepend((u, i))),
            Val::Decl(name, sp) => Val::Decl(name, sp.prepend((u, i))),
            Val::Obj(v, name, sp) => Val::Obj(v, name, sp.prepend((u, i))),
            Val::Prim(name, sp) => Val::Prim(name, sp.prepend((u, i))),
            Val::Match(val, env, cases, mut pending) => {
                pending.push((u, i));
                Val::Match(val, env, cases, pending)
            }
            x => panic!("impossible apply\n  {x:?}\nto\n  {u:?}"),
        }
    }

    fn v_app_sp(&self, decl: &Decls, t: Val, spine: Spine) -> Val {
        match spine {
            List { head: None, .. } => t,
            a => {
                let (u, i) = a.head().unwrap();
                self.v_app(decl, self.v_app_sp(decl, t, a.tail()), u.clone(), *i)
            }
        }
    }

    fn v_app_pruning(&self, decl: &Decls, env: &Env, v: Val, pr: &Pruning) -> Val {
        match (env, pr) {
            (List { head: None, .. }, List { head: None, .. }) => v,
            (a, b) if a.head().is_some() && matches!(b.head(), Some(Some(_))) => self.v_app(
                decl,
                self.v_app_pruning(decl, &a.tail(), v, &b.tail()),
                a.head().unwrap().clone(),
                b.head().unwrap().unwrap(),
            ),
            (a, b) if a.head().is_some() && matches!(b.head(), Some(None)) => {
                self.v_app_pruning(decl, &a.tail(), v, &b.tail())
            }
            _ => panic!("impossible {v:?}"),
        }
    }

    /// eval 借用化（性能评审 P0-1 第 2 步）：按 `&Tm` 求值——β 归约
    /// （`closure_apply`）直接走读 `Rc` 闭包体，**每次 β 的体深拷贝消失**。
    /// 两处代价（均远小于旧"每 β 深拷贝整个函数体"的常量）：
    /// - Lam/Pi 臂从"move Box 进闭包"变为 `Rc::new(体.clone())`——每次该
    ///   λ 项被求值时拷贝一次**体里的 λ 子树**（非 λ 结构零拷贝；无嵌套
    ///   λ 的分支体如 `succ (add n y)` 完全免拷贝）；
    /// - Match 臂把 cases move 进值变为卡住时 `cases.clone()`（选中分支
    ///   的 Some 路径不克隆）。
    fn eval(&self, decl: &Decls, env: &Env, tm: &Tm) -> Val {
        prof::bump(&prof::EVAL);
        match tm {
            Tm::Var(x) => match env.iter().nth(x.0 as usize) {
                Some(v) => v.clone(),
                None => panic!("unbound de Bruijn index {x:?}"),
            },
            Tm::Decl(name) => match decl.get(name) {
                Some(e) if e.prim.is_some() => Val::Decl(name.clone(), List::new()),
                Some(e) => e.val.clone(),
                None => panic!("unbound global {name}"),
            },
            Tm::Obj(tm, name) => {
                let v = self.eval(decl, env, tm);
                match project(&v, name) {
                    Some(p) => p,
                    None => Val::Obj(Rc::new(v), vspan(name.clone()), List::new()),
                }
            }
            Tm::App(t, u, i) => {
                let u_val = self.eval(decl, env, u);
                self.v_app(decl, self.eval(decl, env, t), u_val, *i)
            }
            Tm::Lam(x, i, t) => {
                // body 已是 Rc：closure 直接共享，不再深拷剩余 λ 链（O(n²)）。
                Val::Lam(vspan(x.clone()), *i, Closure(env.clone(), t.clone()))
            }
            Tm::Pi(x, i, a, b) => Val::Pi(
                vspan(x.clone()),
                *i,
                Rc::new(self.eval(decl, env, a)),
                Closure(env.clone(), b.clone()),
            ),
            Tm::Let(_, _, t, u) => {
                let t_val = self.eval(decl, env, t);
                self.eval(decl, &env.prepend(t_val), u)
            }
            Tm::U => Val::U,
            Tm::Meta(m) => self.v_meta(*m),
            Tm::AppPruning(t, pr) => self.v_app_pruning(decl, env, self.eval(decl, env, t), pr),
            Tm::LiteralIntro(x) => Val::LiteralIntro(x.clone()),
            Tm::LiteralType => Val::LiteralType,
            Tm::Prim(name) => {
                // 零元卡住头：实参一律经 App 到达（builtin 值的 λ 链体是
                // App 链，quote 产物也是 `Prim 实参` 应用形态）。**不读现场
                // env**——旧实现把 env 全槽收集进 spine，只在"builtin λ 链
                // 体"的正典路径下正确；quoted Prim 在其它 env 下重求值
                // （fresh_meta 的 close_ty 闭包体、solve 的 lams、prune 的
                // 类型重求值）会捕获无关 env 槽、spine 长度失真，unify_sp
                // 长度失配即误报。归约统一在 force（prim_reduce）。
                Val::Prim(name.clone(), List::new())
            }
            Tm::Sum(name, params, cases) => {
                prof::bump(&prof::EVAL_SUM);
                let new_params = params
                    .iter()
                    .map(|(n, v, t, i)| {
                        (
                            vspan(n.clone()),
                            Rc::new(self.eval(decl, env, v)),
                            Rc::new(self.eval(decl, env, t)),
                            *i,
                        )
                    })
                    .collect();
                Val::Sum(
                    vspan(name.clone()),
                    Rc::new(new_params),
                    // 名单在项层就是 `Vec<Span<SmolStr>>`，直接共享克隆（O(1) 元素搬运，
                    // 不再逐个 `vspan` 分配 `Rc`）。
                    Rc::new(cases.clone()),
                )
            }
            Tm::SumCase {
                typ,
                case_name,
                datas,
            } => {
                let typ = self.eval(decl, env, typ);
                let datas = datas
                    .iter()
                    .map(|(n, v, i)| (vspan(n.clone()), Rc::new(self.eval(decl, env, v)), *i))
                    .collect();
                Val::SumCase {
                    typ: Rc::new(typ),
                    case_name: vspan(case_name.clone()),
                    datas: Rc::new(datas),
                }
            }
            Tm::Match(tm, cases) => {
                let val = self.force(decl, self.eval(decl, env, tm));
                match val {
                    Val::SumCase { .. } => {
                        match Compiler::eval_aux(self, decl, &val, env, cases) {
                            Some((body, env)) => self.eval(decl, &env, body),
                            None => Val::Match(
                                Rc::new(val),
                                env.clone(),
                                Rc::new(cases.clone()),
                                Vec::new(),
                            ),
                        }
                    }
                    neutral => Val::Match(
                        Rc::new(neutral),
                        env.clone(),
                        Rc::new(cases.clone()),
                        Vec::new(),
                    ),
                }
            }
        }
    }

    fn quote_sp(&self, decl: &Decls, l: Lvl, t: Tm, spine: Spine) -> Tm {
        match spine {
            List { head: None, .. } => t,
            a => {
                let (u, i) = a.head().unwrap();
                Tm::App(
                    Box::new(self.quote_sp(decl, l, t, a.tail())),
                    Box::new(self.quote(decl, l, u.clone())),
                    *i,
                )
            }
        }
    }

    fn quote(&self, decl: &Decls, l: Lvl, t: Val) -> Tm {
        prof::bump(&prof::QUOTE);
        let t = self.force(decl, t);
        match t {
            // 深链形态（Sum/SumCase/Obj 可按值深度自嵌，如 `succ^N zero`）
            // 交给帧式收集器；其余形态（Lam/Pi/Match/spine 头，结构嵌套浅）
            // 回落 `quote_arm`（README §7.6，2026-11-01 与 rename_deep 同构）。
            Val::Sum(..) | Val::SumCase { .. } | Val::Obj(..) => self.quote_deep(decl, l, t),
            Val::VSub(v, _) => {
                // force 后顶层不应是 VSub；fuel 耗尽时会。解包继续（同旧版）。
                // 必须 **move**（不能 clone）：深 Box 链的 clone 是递归深拷贝，
                // 与 quote_deep 的 move 纪律一致（review R11）。
                self.quote(decl, l, (*v).clone())
            }
            _ => self.quote_arm(decl, l, t),
        }
    }

    /// quote 的深链收集器：**Sum / SumCase / Obj** 帧式下降/组装（与
    /// [`Self::rename_deep`] 同构）。深值按值深递归会爆栈（参考版 README
    /// §7.6：`quote` 曾是仅剩的递归路径之一）；子件回落 [`Self::quote_arm`]。
    fn quote_deep(&self, decl: &Decls, l: Lvl, root: Val) -> Tm {
        enum FrameKind {
            Sum {
                name: VSpan,
                /// 构造子名单：直接持有 `Val::Sum` 的 `Rc`（名单不可变，无需重建）。
                cases: Rc<Vec<Span<SmolStr>>>,
                metas: Vec<(VSpan, Icit)>,
            },
            SumCase {
                case_name: VSpan,
                datas_metas: Vec<(VSpan, Icit)>,
            },
            Obj {
                name: VSpan,
            },
        }
        struct Frame {
            pending: Vec<Val>,
            icits: Vec<Icit>,
            kind: FrameKind,
            done: Vec<Tm>,
            idx: usize,
        }
        fn frame_new(v: Val) -> Frame {
            match v {
                Val::Sum(name, params, cases) => {
                    prof::bump(&prof::QUOTE_SUM);
                    let mut pending = Vec::with_capacity(params.len() * 2);
                    let mut metas = Vec::with_capacity(params.len());
                    for (n, v, t, i) in params.iter() {
                        pending.push(rc_take(v.clone()));
                        pending.push(rc_take(t.clone()));
                        metas.push((n.clone(), *i));
                    }
                    let n_all = pending.len();
                    Frame {
                        pending,
                        icits: Vec::new(),
                        kind: FrameKind::Sum { name, cases, metas },
                        done: Vec::with_capacity(n_all),
                        idx: 0,
                    }
                }
                Val::SumCase {
                    typ,
                    case_name,
                    datas,
                } => {
                    let mut pending = Vec::with_capacity(datas.len() + 1);
                    pending.push(rc_take(typ));
                    let mut datas_metas = Vec::with_capacity(datas.len());
                    for (n, v, i) in datas.iter() {
                        pending.push(rc_take(v.clone()));
                        datas_metas.push((n.clone(), *i));
                    }
                    let n_all = pending.len();
                    Frame {
                        pending,
                        icits: Vec::new(),
                        kind: FrameKind::SumCase {
                            case_name,
                            datas_metas,
                        },
                        done: Vec::with_capacity(n_all),
                        idx: 0,
                    }
                }
                Val::Obj(x, name, sp) => {
                    // pending = [被投影者, spine 实参…]；实参按 List 头→尾序入列
                    let mut pending = vec![(*x).clone()];
                    let mut icits = Vec::new();
                    for (u, i) in sp.iter() {
                        pending.push(u.clone());
                        icits.push(*i);
                    }
                    let n_all = pending.len();
                    Frame {
                        pending,
                        icits,
                        kind: FrameKind::Obj { name },
                        done: Vec::with_capacity(n_all),
                        idx: 0,
                    }
                }
                _ => unreachable!("quote_deep 只接受 Sum/SumCase/Obj"),
            }
        }
        fn frame_assemble(frame: Frame) -> Tm {
            match frame.kind {
                FrameKind::Sum { name, cases, metas } => {
                    let mut it = frame.done.into_iter();
                    let params = metas
                        .into_iter()
                        .map(|(n, i)| {
                            let v = it.next().unwrap();
                            let t = it.next().unwrap();
                            (tmspan(&n), v, t, i)
                        })
                        .collect();
                    Tm::Sum(tmspan(&name), params, cases.iter().cloned().collect())
                }
                FrameKind::SumCase {
                    case_name,
                    datas_metas,
                } => {
                    let mut it = frame.done.into_iter();
                    let typ = it.next().unwrap();
                    let datas = datas_metas
                        .into_iter()
                        .map(|(n, i)| (tmspan(&n), it.next().unwrap(), i))
                        .collect();
                    Tm::SumCase {
                        typ: Box::new(typ),
                        case_name: tmspan(&case_name),
                        datas,
                    }
                }
                FrameKind::Obj { name } => {
                    let mut it = frame.done.into_iter();
                    let head = Tm::Obj(Box::new(it.next().unwrap()), tmspan(&name));
                    let args: Vec<Tm> = it.collect();
                    let mut acc = head;
                    // spine 头 = 最后应用 ⇒ 逆序折叠（与 quote_sp 应用序一致）
                    for (u, i) in args.into_iter().zip(frame.icits).rev() {
                        acc = Tm::App(Box::new(acc), Box::new(u), i);
                    }
                    acc
                }
            }
        }
        let mut frames: Vec<Frame> = vec![frame_new(root)];
        let mut result: Option<Tm> = None;
        while let Some(frame) = frames.last_mut() {
            if frame.idx == frame.pending.len() {
                let frame = frames.pop().unwrap();
                let tm = frame_assemble(frame);
                match frames.last_mut() {
                    Some(parent) => {
                        parent.done.push(tm);
                        parent.idx += 1;
                    }
                    None => result = Some(tm),
                }
                continue;
            }
            // **move 出**待处理槽（不能 clone）：深链的原始值若留在 frame 里，
            // 帧弹栈时的 Drop 会沿 Rc 链递归 → 10 万层直接爆栈（实测
            // 0xC00000FD）。replace 成廉价占位后，值被逐层搬走、无深递归 Drop。
            let w = std::mem::replace(&mut frame.pending[frame.idx], Val::U);
            let w = self.force(decl, w);
            match w {
                // fuel 耗尽窗口：force 原样返回 VSub——解包后原地重试
                Val::VSub(v, _) => {
                    let frame = frames.last_mut().unwrap();
                    frame.pending[frame.idx] = (*v).clone();
                }
                Val::Sum(..) | Val::SumCase { .. } | Val::Obj(..) => {
                    frames.push(frame_new(w));
                }
                _ => {
                    let tm = self.quote_arm(decl, l, w);
                    let frame = frames.last_mut().unwrap();
                    frame.done.push(tm);
                    frame.idx += 1;
                }
            }
        }
        result.expect("quote_deep 至少产出一个 Tm")
    }

    /// quote 的浅结构臂（入口已 force、已分派掉深链形态）。
    fn quote_arm(&self, decl: &Decls, l: Lvl, t: Val) -> Tm {
        match t {
            // 正常路径 force 后顶层不会是 VSub；fuel 耗尽时 force 原样返回
            // VSub——解包打印内层（σ 未推开，保真度同旧版"打印未展开 rigid"），
            // 链式 VSub 由递归消化，不会产生 Tm::U 垃圾
            Val::VSub(v, _) => self.quote(decl, l, (*v).clone()),
            Val::Flex(m, sp) => self.quote_sp(decl, l, Tm::Meta(m), sp),
            Val::Rigid(x, sp) => self.quote_sp(decl, l, Tm::Var(lvl2ix(l, x)), sp),
            Val::Decl(name, sp) => {
                if let Some(e) = decl.get(&name) {
                    if let Some(names) = &e.prim_names {
                        let have = sp.len();
                        let arity = names.len();
                        if have < arity {
                            let base = self.quote_sp(decl, l, Tm::Decl(name), sp);
                            let rem = (arity - have) as u32;
                            let mut tm = shift_tm(base, rem, 0);
                            for i in 0..rem {
                                tm = Tm::App(
                                    Box::new(tm),
                                    Box::new(Tm::Var(Ix(rem - 1 - i))),
                                    Icit::Expl,
                                );
                            }
                            for n in names[have..].iter().rev() {
                                tm = Tm::Lam(n.clone(), Icit::Expl, Rc::new(tm));
                            }
                            return tm;
                        }
                    }
                }
                self.quote_sp(decl, l, Tm::Decl(name), sp)
            }
            Val::Obj(v, name, sp) => {
                self.quote_sp(decl, l, Tm::Obj(Box::new(self.quote(decl, l, (*v).clone())), tmspan(&name)), sp)
            }
            Val::Lam(x, i, closure) => Tm::Lam(
                tmspan(&x),
                i,
                Rc::new(self.quote(decl, l + 1, self.closure_apply(decl, &closure, Val::vvar(l)))),
            ),
            Val::Pi(x, i, a, closure) => Tm::Pi(
                tmspan(&x),
                i,
                Rc::new(self.quote(decl, l, (*a).clone())),
                Rc::new(self.quote(decl, l + 1, self.closure_apply(decl, &closure, Val::vvar(l)))),
            ),
            Val::U => Tm::U,
            Val::LiteralIntro(x) => Tm::LiteralIntro(x.clone()),
            Val::LiteralType => Tm::LiteralType,
            Val::Prim(name, sp) => self.quote_sp(decl, l, Tm::Prim(name), sp),
            Val::Sum(name, params, cases) => Tm::Sum(
                tmspan(&name),
                params
                    .iter()
                    .map(|(n, v, t, i)| {
                        (
                            tmspan(&n),
                            self.quote(decl, l, rc_take(v.clone())),
                            self.quote(decl, l, rc_take(t.clone())),
                            *i,
                        )
                    })
                    .collect(),
                // 名单已是内联 `Span<SmolStr>`，原样 clone。
                cases.iter().cloned().collect(),
            ),
            Val::SumCase {
                typ,
                case_name,
                datas,
            } => Tm::SumCase {
                typ: Box::new(self.quote(decl, l, rc_take(typ))),
                case_name: tmspan(&case_name),
                datas: datas
                    .iter()
                    .map(|(n, v, i)| {
                        (tmspan(&n), self.quote(decl, l, rc_take(v.clone())), *i)
                    })
                    .collect(),
            },
            Val::Match(val, env, cases, pending) => {
                // 分支体在"捕获 env + fresh rigid 槽"下重新求值再 quote：
                // 这样 quote → eval 往返是恒等的（旧实现未做往返一致，此处
                // 是现架构补齐的关键点）。求值用简化 decl 表（全局值换成
                // 中性 Decl 引用），避免分支体里的递归调用被重展开（正确性
                // + 性能；P1-2：旁表缓存，同实例只构建一次）。
                let declb = self.simpl_decl_cached(decl);
                let tm_cases = cases
                    .iter()
                    .map(|(p, b)| {
                        let count = p.bind_count();
                        let env = (0..count).fold(env.clone(), |env, i| env.prepend(Val::vvar(l + i)));
                        let tm = self.eval(&declb, &env, b);
                        // 分支体的 quote 也要用简化表：eval 产生的中性
                        // Decl(f, spine)（递归调用占位）若用真实表 quote，
                        // 入口 force 会再展开一层——每层 quote 多展开一层，
                        // 递归函数的卡住 match 直接发散。
                        (p.clone(), self.quote(&declb, l + count, tm))
                    })
                    .collect();
                // 卡住期累积的实参按应用序包在 Match 外（值层应用在
                // force/eval 的分支选中后做；quote → eval 往返由此保持）。
                // 实参的自由层级属当前上下文，quote 在调用方的 l 下正确。
                let m = Tm::Match(Box::new(self.quote(decl, l, (*val).clone())), tm_cases);
                pending.into_iter().fold(m, |acc, (u, i)| {
                    Tm::App(Box::new(acc), Box::new(self.quote(decl, l, u)), i)
                })
            }
        }
    }

    pub fn nf(&self, decl: &Decls, env: &Env, t: Tm) -> Tm {
        // quote → eval 会 force；一次 nf 充值 fuel 防循环解
        self.unify_fuel.set(unify_fuel_budget());
        let l = Lvl(env.len() as u32);
        self.quote(decl, l, self.eval(decl, env, &t))
    }

    fn close_val(&self, decl: &Decls, cxt: &Cxt, t: Val) -> Closure {
        Closure(cxt.env.clone(), Rc::new(self.quote(decl, cxt.lvl + 1, t)))
    }

    fn unify_catch(&mut self, decl: &Decls, cxt: &Cxt, t: Val, t_prime: Val) -> Result<(), Error> {
        self.unify_fuel.set(unify_fuel_budget());
        self.reset_match_cmp_budget();
        self.reset_unify_kind();
        self.unify(decl, cxt.lvl, cxt, t.clone(), t_prime.clone(), None)
            .map_err(|_| {
                // 分支体检查（常规转换）只需"成不成立"：Undecided 与 Absurd 都
                // 是失败，文案保持旧口径（`can't unify …` + fuel 尾注），避免
                // 把内部三档泄漏到普通转换错误里。分档的消费方是模式编译
                // （可达性 / 覆盖 / "无法判定"文案），见 pattern_match.rs。
                let fuel_note = if self.unify_fuel.get() == 0 {
                    " (fuel exhausted)"
                } else {
                    ""
                };
                // **渲染前先充值**：错误文案要 quote 两侧，而 quote→force 也吃同一 fuel
                // 池。池空时渲染出来的两侧会是「一处已 δ 展开、一处停在 Decl 应用」的
                // 假差异；充值后两侧按同样预算归约，文案可信（fuel_note 已先读走）。
                self.unify_fuel.set(unify_fuel_budget());

                Error::new(format!(
                    "can't unify{} {} == {}",
                    fuel_note,
                    pretty_tm(0, cxt.names(), &self.quote(decl, cxt.lvl, t)),
                    pretty_tm(0, cxt.names(), &self.quote(decl, cxt.lvl, t_prime)),
                ))
            })
    }
}

/// 内联容量 N 的小栈（热路径零分配；溢出转 Vec）。`T: Copy` 让内联数组
/// 可用 seed 初始化——深值遍历与结构比较的任务栈在浅结构（绝大多数调用）
/// 下完全不碰堆：旧递归"零分配"的剖面在新实现里保持；溢出（宽 spine /
/// 深链）只多一次 Vec 分配，与无内联版同阶。
pub(crate) struct InlineStack<T: Copy, const N: usize> {
    buf: [T; N],
    len: usize,
    spill: Vec<T>,
}

impl<T: Copy, const N: usize> InlineStack<T, N> {
    fn with_first(seed: T) -> Self {
        let mut s = InlineStack {
            buf: [seed; N],
            len: 0,
            spill: Vec::new(),
        };
        s.push(seed);
        s
    }
    #[inline]
    fn push(&mut self, v: T) {
        if self.len < N {
            self.buf[self.len] = v;
            self.len += 1;
        } else {
            self.spill.push(v);
        }
    }
    #[inline]
    fn pop(&mut self) -> Option<T> {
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
    fn extend<I: IntoIterator<Item = T>>(&mut self, it: I) {
        for v in it {
            self.push(v);
        }
    }
}

/// 值树里是否出现某层级（浅层结构扫描；闭包跳过——那里的环由 force 的
/// fuel 兜底）。特化解的环守卫（`Subst::extend` 的调用方）用。
///
/// 迭代实现（2026-09-18，README §7.6）：`succ^N zero` 型深值可由 eval 不烧
/// fuel 地构造（def 倍增链），occurs 守卫若按值深度递归会在万级深度爆栈
/// （常规栈 1–8 MB）。显式工作栈按与旧递归完全相同的遍历面展开——存在性
/// 判定对访问顺序不敏感，语义不变。栈内联化（2026-09-18 性能轮）：本函数
/// 在 match 编译热路径（每次头部精化）逐次调用，堆分配从每次一 malloc
/// 降为零（浅值不溢出）。
fn val_mentions_lvl(v: &Val, x: Lvl) -> bool {
    let mut stack = InlineStack::<&Val, 16>::with_first(v);
    while let Some(v) = stack.pop() {
        match v {
            Val::Rigid(y, sp) => {
                if *y == x {
                    return true;
                }
                stack.extend(sp.iter().map(|(v, _)| v));
            }
            Val::Flex(_, sp) | Val::Decl(_, sp) | Val::Prim(_, sp) => {
                stack.extend(sp.iter().map(|(v, _)| v));
            }
            Val::Obj(o, _, sp) => {
                stack.push(o);
                stack.extend(sp.iter().map(|(v, _)| v));
            }
            Val::VSub(v, _) => {
                // 只扫解值自身的结构，**不扫 σ 的映射值**：σ 的其它条目（如头部
                // 精化的构造子值）合法引用别的模式变量，扫进来会把无害的解误判
                // 成环。σ 槽位若真引用 x，解包后的 v 结构里自会以 Rigid(x) 出现
                // （对齐旧世界"occurs 只看解的裸值"的语义；更深的间接环仍由
                // force 的 fuel 兜底）。
                stack.push(v);
            }
            Val::Sum(_, params, _) => {
                stack.extend(params.iter().flat_map(|(_, v, t, _)| [v.as_ref(), t.as_ref()]));
            }
            Val::SumCase { typ, datas, .. } => {
                stack.push(typ);
                stack.extend(datas.iter().map(|(_, v, _)| v.as_ref()));
            }
            Val::Match(s, env, _, pending) => {
                stack.push(s);
                stack.extend(env.iter());
                stack.extend(pending.iter().map(|(v, _)| v));
            }
            Val::Lam(..) | Val::Pi(..) | Val::U | Val::LiteralType | Val::LiteralIntro(_) => {}
        }
    }
    false
}

/// `v.field` 的值级投影：Sum 取索引参数的值；SumCase 先查 typ 的参数（索引）再查构造子字段。
/// 其余（Rigid / Flex / Decl / 卡住的 Obj / 函数……）返回 None → 卡住成 `Val::Obj`。
fn project(v: &Val, name: &Span<SmolStr>) -> Option<Val> {
    match v {
        Val::Sum(_, params, _) => params
            .iter()
            .find(|(n, ..)| n == name)
            .map(|(_, v, _, _)| (**v).clone()),
        Val::SumCase { typ, datas, .. } => {
            // 先查类型索引参数，再查构造子字段。**`typ` 不一定是裸 `Sum`**
            // （经 σ 包裹后是 `VSub(Sum, σ)`）：以前 `_ => return None` 直接放弃
            // ——连字段名都不再查，于是「已匹配成构造子值的元组」的第二字段投影
            // 失败（2026-12-10，L13a 的 `adder_proof` 基例实测；各层同码）。
            if let Val::Sum(_, params, _) = typ.as_ref() {
                if let Some(v) = params
                    .iter()
                    .find(|(n, ..)| n == name)
                    .map(|(_, v, _, _)| (**v).clone())
                {
                    return Some(v);
                }
            }
            datas
                .iter()
                .find(|(n, _, _)| n == name)
                .map(|(_, v, _)| (**v).clone())
        }
        _ => None,
    }
}

/// 该全局值是否是**构造子函数**：`λ(隐式参数, 字段) → SumCase{…}`。
///
/// enum 的构造子登记为「对 binders 折叠的 `Raw::Lam`，体是 `Raw::SumCase`」。
/// 空构造子（`false`/`true`/`zero`）折叠后不带 `Lam`，值就是 `Val::SumCase`；
/// 带参构造子（`succ`/`cons`/`nil`）的值是 `Val::Lam`。
///
/// **存根表不得 stub 它**（2026-12-10 跨章修复，L13a 实测归因）：
/// 存根表的唯一目的是阻断**递归定义**的无界 δ 展开；构造子函数不是递归定义、
/// 体是规范形、再展开也不增长。把它 stub 成中性 `Decl` 只会让
/// `match (succ k) {…}` 这类**以构造子为 scrutinee 的 ι-redex 在存根表下永远
/// 归约不了** ⇒ `quote` 读回成「卡在构造子上的 match」，与已归约形态差恰好
/// 一步 ι，判等永远失败；`quote` 也因此**不是同余**，读回规则随之失效。
/// 值里是否出现 `Decl(本名, …)`（直接自引用）；`Closure` 的 **Tm 体**也扫。
/// 深度上限防病态大值遍历；超过上限按「可能自引用」处理（保守：冻结）。
fn self_ref_decl(v: &Val, name: &str, depth: u32) -> bool {
    if depth > 64 {
        return true;
    }
    match v {
        Val::Decl(n, sp) => {
            if n.as_str() == name {
                return true;
            }
            sp.iter().any(|(x, _)| self_ref_decl(x, name, depth + 1))
        }
        Val::Flex(_, sp) | Val::Rigid(_, sp) | Val::Prim(_, sp) => {
            sp.iter().any(|(x, _)| self_ref_decl(x, name, depth + 1))
        }
        Val::Obj(o, _, sp) => {
            self_ref_decl(o, name, depth + 1)
                || sp.iter().any(|(x, _)| self_ref_decl(x, name, depth + 1))
        }
        Val::Lam(_, _, c) => closure_self_ref(c, name, depth),
        Val::Pi(_, _, a, c) => {
            self_ref_decl(a, name, depth + 1) || closure_self_ref(c, name, depth)
        }
        Val::Sum(_, ps, _) => ps.iter().any(|(_, v2, t2, _)| {
            self_ref_decl(v2, name, depth + 1) || self_ref_decl(t2, name, depth + 1)
        }),
        Val::SumCase { typ, datas, .. } => {
            self_ref_decl(typ, name, depth + 1)
                || datas.iter().any(|(_, v2, _)| self_ref_decl(v2, name, depth + 1))
        }
        Val::Match(s2, env, cases, pending) => {
            self_ref_decl(s2, name, depth + 1)
                || env.iter().any(|x| self_ref_decl(x, name, depth + 1))
                || cases.iter().any(|(_, t)| tm_refs_decl(t, name, 0))
                || pending.iter().any(|(x, _)| self_ref_decl(x, name, depth + 1))
        }
        Val::VSub(v2, _) => self_ref_decl(v2, name, depth + 1),
        _ => false,
    }
}

/// `Closure`（env + Tm）里查自引用：**env 值与 Tm 体都扫**。
/// 只看 env 会把 `pow2`（递归只出现在 Tm 体的 `Decl(pow2)` 上）误判成非递归，
/// 冻结策略随之失效、求值发散（2026-12-14 实测栈溢出）。
fn closure_self_ref(c: &Closure, name: &str, depth: u32) -> bool {
    c.0.iter().any(|x| self_ref_decl(x, name, depth + 1))
        || tm_refs_decl(&c.1, name, 0)
}

/// Tm 里是否引用全局名（含 `Decl` 与 `Obj` 头）。
fn tm_refs_decl(t: &Tm, name: &str, depth: u32) -> bool {
    if depth > 64 {
        return true;
    }
    match t {
        Tm::Decl(n) => n.as_str() == name,
        Tm::Obj(h, _) => tm_refs_decl(h, name, depth + 1),
        Tm::App(f, a, _) => tm_refs_decl(f, name, depth + 1) || tm_refs_decl(a, name, depth + 1),
        Tm::AppPruning(h, _) => tm_refs_decl(h, name, depth + 1),
        Tm::Lam(_, _, b) => tm_refs_decl(b, name, depth + 1),
        Tm::Pi(_, _, a, b) => tm_refs_decl(a, name, depth + 1) || tm_refs_decl(b, name, depth + 1),
        Tm::Let(_, a, v, b) => tm_refs_decl(a, name, depth + 1)
            || tm_refs_decl(v, name, depth + 1)
            || tm_refs_decl(b, name, depth + 1),
        Tm::Sum(_, ps, _) => ps.iter().any(|(_, v, ty, _)| {
            tm_refs_decl(v, name, depth + 1) || tm_refs_decl(ty, name, depth + 1)
        }),
        Tm::SumCase { typ, datas, .. } => {
            tm_refs_decl(typ, name, depth + 1)
                || datas.iter().any(|(_, v, _)| tm_refs_decl(v, name, depth + 1))
        }
        Tm::Match(s2, cases) => {
            tm_refs_decl(s2, name, depth + 1)
                || cases.iter().any(|(_, b)| tm_refs_decl(b, name, depth + 1))
        }
        _ => false,
    }
}

fn is_ctor_like(v: &Val) -> bool {
    let Val::Lam(_, _, clos) = v else {
        return false;
    };
    let mut tm: &Tm = &clos.1;
    loop {
        match tm {
            Tm::Lam(_, _, body) => tm = body,
            Tm::SumCase { .. } => return true,
            _ => return false,
        }
    }
}

/// quote/rename 卡住 match 的分支体时用的 decl 表：把**可展开的递归定义**换成
/// 指向自身的中性 `Val::Decl`，防止其在求值分支体时被重展开。
///
/// **规范形一律保留**（和类型头 `Sum`、空构造子值 `SumCase`、字面量）以及
/// **构造子函数**（见 [`is_ctor_like`]）——它们不含 redex，保留既是 ι 能进行
/// 的前提，也无 δ 风险。幂等性不变：递归定义归一为 `Decl(自身名, [])`，
/// 对简化表再简化逐项不变（缓存安全）。
///
/// 生产入口走 [`Infer::simpl_decl_cached`]（按 `Decls::ver` 旁表缓存）；本
/// 函数保持纯构建语义（供缓存 miss 与直接调用）。
fn simpl_decl(decl: &Decls) -> Decls {
    let map = decl
        .iter()
        .map(|(k, e)| {
            let val = if matches!(e.val, Val::Sum(..))
                || is_ctor_like(&e.val)
                || matches!(e.val, Val::SumCase { .. } | Val::LiteralIntro(_) | Val::LiteralType)
            {
                e.val.clone()
            } else if self_ref_decl(&e.val, k.as_str(), 0) {
                // 只冻结自引用（递归）def；非递归 def 仍照常 δ 展开。
                Val::Decl(k.clone(), List::new())
            } else {
                e.val.clone()
            };
            (k.clone(), Rc::new(DeclEntry { prim: None, eta: None, prim_names: None, ty: e.ty.clone(), val }))
        })
        .collect();
    Decls {
        map,
        // 简化表继承源表代数：simpl 幂等（非 Sum 条目已归一为
        // Decl(自身名, [])），对简化表再简化内容不变——缓存命中安全
        ver: decl.ver,
    }
}

impl Infer {
    /// [`simpl_decl`] 的缓存版：同代数（同实例）的表只构建一次。简化结果
    /// 以 `Rc<Decls>` 共享——调用方（quote / rename / unify 的 Match 臂）拿
    /// 到同一张表，后续递归（分支体内的嵌套卡住 match）直接命中。
    fn simpl_decl_cached(&self, decl: &Decls) -> Rc<Decls> {
        if let Some(cached) = self.simpl_cache.borrow().get(&decl.ver) {
            return Rc::clone(cached);
        }
        let built = Rc::new(simpl_decl(decl));
        self.simpl_cache
            .borrow_mut()
            .insert(decl.ver, Rc::clone(&built));
        built
    }
}

/// 文件 IO builtin 的固定文件名串行锁（L06 同款：Windows 并行测试线程
/// 的句柄竞争会让删除报 os error 5）。
pub static FILE_IO_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// 逐 decl 调试打印开关（`L07_DEBUG=1`）：**一次读取**——逐次 `env::var_os`
/// 会锁进程环境（Windows 上 ~µs/次），而这里每条声明都要判一次。
static L07_DEBUG_ON: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("L07_DEBUG").is_some());

pub fn run(input: &str, path_id: u32) -> Result<String, Error> {
    let mut infer = Infer::new();
    // P10 第二步：解析错误也带位置（文案契约不变：`parse error` / 残余 token）
    let ast = parser::parser_with_span(&preprocess(input), path_id).map_err(|(msg, span)| {
        match span {
            Some(s) => Error::at(msg, s),
            None => Error::new(msg),
        }
    })?;
    let mut cxt = Cxt::new(&infer);
    let mut ret = String::new();
    for tm in ast {
        if *L07_DEBUG_ON {
            eprintln!("> {}", parser::syntax::Decl::name(&tm));
        }
        let (x, _, new_cxt) = infer.infer_owned(cxt, tm)?;
        cxt = new_cxt;
        if let DeclTm::Println(x) = x {
            ret += &pretty_tm(0, cxt.names(), &infer.nf(cxt.decl(), &cxt.env, x));
            ret += "\n";
        }
    }
    Ok(ret)
}

// ── LSP 引擎侧入口（观察面；docs/l07-lsp-port-2026-11-21.md）──────────────

/// 带观察面的 run：Ok 输出与 run 逐字节一致，另返回 owned 快照。
pub fn run_with_surface(input: &str, path_id: u32) -> Result<(String, surface::LspSurface), Error> {
    run_with_surface_query(input, path_id, surface::SurfaceQuery::default())
}

/// 按光标偏移采集（惰性 hover）：只有使用处 span 含 offset 的悬停条目被渲染。
pub fn run_with_surface_at(
    input: &str,
    path_id: u32,
    offset: usize,
) -> Result<(String, surface::LspSurface), Error> {
    run_with_surface_query(input, path_id, surface::SurfaceQuery::hover_only(offset))
}

/// 按查询口径采集（惰性 hover + inlay 可见区）。
pub fn run_with_surface_query(
    input: &str,
    path_id: u32,
    q: surface::SurfaceQuery,
) -> Result<(String, surface::LspSurface), Error> {
    run_surface_impl(input, path_id, true, q)
}

/// 带观察面的继续型检查驱动：遇错记失败 decl 名字后继续（错误文案不变）。
pub fn check_with_surface(input: &str, path_id: u32) -> (Option<Error>, surface::LspSurface) {
    let ast = match parser::parser_with_span(&preprocess(input), path_id) {
        Ok(a) => a,
        Err((msg, span)) => {
            let e = match span {
                Some(s) => Error::at(msg, s),
                None => Error::new(msg),
            };
            return (Some(e), surface::LspSurface::default());
        }
    };
    let mut infer = Infer::new();
    infer.lsp_collect = true;
    let mut cxt = Cxt::new(&infer);
    let mut first_err: Option<Error> = None;
    for (idx, d) in ast.iter().enumerate() {
        match infer.infer_owned(cxt.clone(), d.clone()) {
            Ok((x, _, new_cxt)) => {
                cxt = new_cxt;
                if let DeclTm::Println(t) = x {
                    let rendered = pretty_tm(0, cxt.names(), &infer.nf(cxt.decl(), &cxt.env, t));
                    let span = match d {
                        parser::syntax::Decl::Println(r) => surface::raw_span(r),
                        _ => empty_span(()),
                    };
                    infer.push_println_span(span, &rendered);
                }
            }
            Err(e) => {
                infer.note_failed_decl(d);
                if first_err.is_none() {
                    first_err = Some(e);
                }
            }
        }
        infer.drain_check_issues(idx);
    }
    (first_err, infer.lsp_surface())
}

/// 观察面驱动的公共实现（Ok 输出与 run 同管线）。
fn run_surface_impl(
    input: &str,
    path_id: u32,
    collect: bool,
    q: surface::SurfaceQuery,
) -> Result<(String, surface::LspSurface), Error> {
    let ast = parser::parser_with_span(&preprocess(input), path_id).map_err(|(msg, span)| {
        match span {
            Some(s) => Error::at(msg, s),
            None => Error::new(msg),
        }
    })?;
    let mut infer = Infer::new();
    infer.lsp_collect = collect;
    infer.set_surface_query(q);
    let mut cxt = Cxt::new(&infer);
    let mut ret = String::new();
    for (idx, d) in ast.into_iter().enumerate() {
        let println_span = match &d {
            parser::syntax::Decl::Println(r) => Some(surface::raw_span(r)),
            _ => None,
        };
        if *L07_DEBUG_ON {
            eprintln!("> {}", parser::syntax::Decl::name(&d));
        }
        let (x, _, new_cxt) = infer.infer_owned(cxt, d)?;
        cxt = new_cxt;
        if let DeclTm::Println(t) = x {
            let rendered = pretty_tm(0, cxt.names(), &infer.nf(cxt.decl(), &cxt.env, t));
            ret += &rendered;
            ret += "\n";
            if let Some(span) = println_span {
                infer.push_println_span(span, &rendered);
            }
        }
        infer.drain_check_issues(idx);
    }
    Ok((ret, infer.lsp_surface()))
}

/// 内嵌 `test` 与性能版互检共用的演示源：enum + 依赖 match + String
/// 字面量 + builtin 注册表（str_eq / str_indent2 / 文件 IO）+ decl 表
/// 按名取值 + 可变全局（L06 DEMO 的 L07 版：补 enum/match 段）。
pub(crate) const DEMO_SRC: &str = r#"
def Eq[A : U](x: A, y: A): U = (P : A -> U) -> P x -> P y
def refl[A : U, x: A]: Eq[A] x x = _ => px => px
def the(A : U)(x: A): A = x

enum Nat {
    zero
    succ(x: Nat)
}

def two : Nat = succ (succ zero)
def four : Nat = succ (succ two)

def add(x: Nat, y: Nat): Nat =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def six : Nat = add four two
println six

def pr1 = f => x => f x
println pr1

def mystr = "hello world"
println mystr

def add_tail(x: String): String = string_concat x "!"

def mystr2 = add_tail mystr
println mystr2

def eq1 = str_eq "foo" "foo"
println eq1

def eq2 = str_eq "foo" "bar"
println eq2

def ind = str_indent2 "line1\nline2"
println ind

def demo_path = "l07_builtin_demo.txt"
def demo_write : U = file_write_all_text demo_path "hello file"
def demo_append : U = file_append_all_text demo_path "!"
def read_back : String = file_read_all_text demo_path
println read_back

def exists1 : String = file_exists demo_path
println exists1

def demo_delete : U = file_delete demo_path
def exists2 : String = file_exists demo_path
println exists2

def st : U = string_to_global_type "String"
println st

def st_nat : U = string_to_global_type "Nat"
println st_nat

def store1 : U = create_global "greeting" "hi"
def upd1 : U = change_mutable "greeting" (s => string_concat s "!")
def g1 : String = get_global "greeting"
println g1

def g2 : String = get_global_default "greeting" "fallback"
println g2

def g3 : String = get_global_default "missing_name" "fallback"
println g3

def upd2 : U = change_mutable_default "greeting" (s => string_concat s "?") "x"
def g4 : String = get_global "greeting"
println g4

def rep1 : U = report_check_issue "E1" "demo_mod" "sig" "message"
def issues : String = get_global "CheckIssues"
println issues

"#;

/// 参考版基准口径：全量 elaborate（def/enum 注册），返回是否通过。
pub(crate) fn bench_check(decls: &[parser::syntax::Decl]) -> bool {
    let mut infer = Infer::new();
    let mut cxt = Cxt::new(&infer);
    for d in decls {
        match infer.infer_owned(cxt, d.clone()) {
            Ok((_, _, nc)) => cxt = nc,
            Err(_) => return false,
        }
    }
    true
}

/// 参考版项的节点数（与性能版 `tm_size` 同口径）。
fn tm_size_ref(t: &Tm) -> u64 {
    let mut stack: Vec<&Tm> = vec![t];
    let mut n = 0u64;
    while let Some(x) = stack.pop() {
        n += 1;
        match x {
            Tm::Var(_) | Tm::U | Tm::Meta(_) | Tm::LiteralType | Tm::LiteralIntro(_)
            | Tm::Decl(_) | Tm::Prim(_) => {}
            Tm::Obj(h, _) => stack.push(h),
            Tm::Lam(_, _, b) => stack.push(b),
            Tm::App(f, a, _) => {
                stack.push(f);
                stack.push(a);
            }
            Tm::AppPruning(h, pr) => {
                stack.push(h);
                n += pr.len() as u64;
            }
            Tm::Pi(_, _, a, b) => {
                stack.push(a);
                stack.push(b);
            }
            Tm::Let(_, a, t, u) => {
                stack.push(a);
                stack.push(t);
                stack.push(u);
            }
            Tm::Sum(_, params, _) => {
                for (_, v, ty, _) in params {
                    stack.push(v);
                    stack.push(ty);
                }
            }
            Tm::SumCase { typ, datas, .. } => {
                stack.push(typ);
                for (_, v, _) in datas {
                    stack.push(v);
                }
            }
            Tm::Match(s, cases) => {
                stack.push(s);
                for (p, b) in cases {
                    n += p.bind_count() as u64;
                    stack.push(b);
                }
            }
        }
    }
    n
}

/// 参考版基准口径：elaborate 全部 decl 后，取**最后一个 def** 在 decl 表里
/// 登记的值，空层级引读并数节点（深 Box 树的递归析构会爆栈，基准里
/// `mem::forget`——L03/L04/L05/L06 同款处理）。
pub(crate) fn bench_check_nf(decls: &[parser::syntax::Decl]) -> u64 {
    bench_check_nf_impl(decls, false, surface::SurfaceQuery::default())
}

/// 基准口径 + 观察面采集（与 [`bench_check_nf`] 同一工作量，只是打开采集闸；
/// `q` 走查询口径：hover 按光标、inlay 按可见区）。
pub(crate) fn bench_check_nf_observe(
    decls: &[parser::syntax::Decl],
    q: surface::SurfaceQuery,
) -> u64 {
    bench_check_nf_impl(decls, true, q)
}

fn bench_check_nf_impl(
    decls: &[parser::syntax::Decl],
    collect: bool,
    q: surface::SurfaceQuery,
) -> u64 {
    let mut infer = Infer::new();
    infer.lsp_collect = collect;
    infer.set_surface_query(q);
    let mut cxt = Cxt::new(&infer);
    let mut last: Option<String> = None;
    for d in decls {
        if let parser::syntax::Decl::Def { name, .. } = d {
            last = Some(name.data.to_string());
        }
        match infer.infer_owned(cxt, d.clone()) {
            Ok((_, _, nc)) => cxt = nc,
            Err(_) => return 0,
        }
    }
    let Some(name) = last else { return 0 };
    let Some(entry) = cxt.decl_get(&name) else { return 0 };
    let q = infer.quote(cxt.decl(), Lvl(0), entry.val.clone());
    let n = tm_size_ref(&q);
    std::mem::forget(q);
    n
}

/// 注释剥离(行 `//` 与块 `/* */`),**字符串字面量内不生效**——旧版对
/// `//` / `/*` 做纯文本剥离,会把 `"http://…"` 之类的字面量截成未闭合
/// 字符串导致解析失败。现按词法规则跳过字符串区间(含 `\` 转义);注释
/// 内容只替换为空白,且**保持字节长度**:非 ASCII 注释字符按 `len_utf8`
/// 个空格替换,使后续 token 的 span 偏移相对原文本保持稳定（LSP range
/// 消费,review R7）。块注释不嵌套;未闭合的块注释剥到 EOF(历史行为)。
pub fn preprocess(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    let mut in_string = false;
    let mut escaped = false;
    // 把注释字符替换为**等字节数**的空白，保持后续偏移不变。
    fn push_blank(out: &mut String, c: char) {
        for _ in 0..c.len_utf8() {
            out.push(' ');
        }
    }
    while let Some(c) = chars.next() {
        if in_string {
            out.push(c);
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                in_string = false;
            }
            continue;
        }
        match c {
            '"' => {
                in_string = true;
                out.push(c);
            }
            '/' if chars.peek() == Some(&'/') => {
                chars.next();
                out.push_str("  ");
                // 行注释:换行前的内容替换为等字节空白(保留换行符)
                for rc in chars.by_ref() {
                    if rc == '\n' {
                        out.push('\n');
                        break;
                    }
                    push_blank(&mut out, rc);
                }
            }
            '/' if chars.peek() == Some(&'*') => {
                chars.next();
                out.push_str("  ");
                // 块注释:到 `*/` 为止的内容替换为等字节空白
                while let Some(rc) = chars.next() {
                    if rc == '*' && chars.peek() == Some(&'/') {
                        chars.next();
                        out.push_str("  ");
                        break;
                    }
                    push_blank(&mut out, rc);
                }
            }
            _ => out.push(c),
        }
    }
    out
}

use pattern_match::Compiler;

use parser::syntax::Icit;
#[cfg(test)]
mod tests;



/// **case-tree 组合**（2026-12-04）：把 `Match(Match(u, inner), outer)` 归一到
/// `Match(u, compose(inner, outer))`。这是 `match` 对 `match` 的分配律——
/// 对任一 `u` 两侧都是同一次归约，属**可靠重写**，不是放宽判等。
///
/// **层级推导**（唯一容易写错的地方，务必读完）：
///
/// `Val::Match(s, env, cases, _)` 的 `env` 是**求值该 match 时的整个环境**
/// （见 `eval` 的 Match 臂：`Val::Match(scrut, env.clone(), cases, …)`）。
/// 因此内层 match 作为 scrutinee 时，其捕获 env **就是**外层 env。层级不变，
/// 组合**无需跨 env 重定位**。
///
/// 设 env 有 `n` 槽，`|p1| = p1.bind_count()`（组合后 p1 的 binder 位于
/// `[0, |p1|)`，env 位于 `[|p1|, |p1|+n)`）：
///
/// - `b1` 原本在 `env + p1` 下求值，组合后仍在 `env + p1` 下 ⇒ **索引不变**。
/// - `b2` 原本在 `env + p2` 下求值，组合后进入 `env + p1 + p2`：
///   - `[0, |p2|)` 是 p2 自己的 binder ⇒ **不动**；
///   - `[|p2|, ∞)` 是 env 引用 ⇒ **+ |p1|**。
///
/// 合起来就是 `shift_tm(b2, |p1|, |p2|)`：`depth = |p2|` 恰好在 p2 的 binder
/// 边界处截止。写成 `depth = 0` 会把 p2 的 binder 引用也上移（越界 panic）。
fn compose_case_trees(
    inner: &[(PatternDetail, Tm)],
    outer: &[(PatternDetail, Tm)],
) -> Vec<(PatternDetail, Tm)> {
    inner
        .iter()
        .map(|(p1, b1)| {
            let inner_slots = p1.bind_count();
            let shifted_outer: Vec<(PatternDetail, Tm)> = outer
                .iter()
                .map(|(p2, b2)| {
                    // depth = |p2|：p2 binder 的引用保持原位，只把 env 引用上移 |p1|。
                    (p2.clone(), shift_tm(b2.clone(), inner_slots, p2.bind_count()))
                })
                .collect();
            (p1.clone(), Tm::Match(Box::new(b1.clone()), shifted_outer))
        })
        .collect()
}

fn shift_tm(t: Tm, amount: u32, depth: u32) -> Tm {
    match t {
        Tm::Var(Ix(i)) => Tm::Var(Ix(if i >= depth { i + amount } else { i })),
        Tm::Decl(n) => Tm::Decl(n),
        Tm::U => Tm::U,
        Tm::Meta(m) => Tm::Meta(m),
        Tm::LiteralType => Tm::LiteralType,
        Tm::LiteralIntro(x) => Tm::LiteralIntro(x),
        Tm::Prim(name) => Tm::Prim(name),
        Tm::Obj(h, n) => Tm::Obj(Box::new(shift_tm(*h, amount, depth)), n),
        Tm::App(f, a, i) => Tm::App(
            Box::new(shift_tm(*f, amount, depth)),
            Box::new(shift_tm(*a, amount, depth)),
            i,
        ),
        Tm::AppPruning(h, pr) => Tm::AppPruning(Box::new(shift_tm(*h, amount, depth)), pr),
        Tm::Lam(x, i, b) => Tm::Lam(x, i, Rc::new(shift_tm((*b).clone(), amount, depth + 1))),
        Tm::Pi(x, i, a, b) => Tm::Pi(
            x,
            i,
            Rc::new(shift_tm((*a).clone(), amount, depth)),
            Rc::new(shift_tm((*b).clone(), amount, depth + 1)),
        ),
        Tm::Let(x, a, t, u) => Tm::Let(
            x,
            Box::new(shift_tm(*a, amount, depth)),
            Box::new(shift_tm(*t, amount, depth)),
            Box::new(shift_tm(*u, amount, depth + 1)),
        ),
        Tm::Sum(name, params, cases) => Tm::Sum(
            name,
            params
                .into_iter()
                .map(|(n, v, ty, i)| (n, shift_tm(v, amount, depth), shift_tm(ty, amount, depth), i))
                .collect(),
            cases,
        ),
        Tm::SumCase { typ, case_name, datas } => Tm::SumCase {
            typ: Box::new(shift_tm(*typ, amount, depth)),
            case_name,
            datas: datas.into_iter().map(|(n, v, i)| (n, shift_tm(v, amount, depth), i)).collect(),
        },
        Tm::Match(s, cases) => Tm::Match(
            Box::new(shift_tm(*s, amount, depth)),
            cases
                .into_iter()
                .map(|(p, b)| {
                    let d = depth + p.bind_count();
                    (p, shift_tm(b, amount, d))
                })
                .collect(),
        ),
    }
}
