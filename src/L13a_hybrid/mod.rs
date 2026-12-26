//! **L13a**：由「当前 L12 实现」整体搬入的编译器（parser + elaborator + prelude 装载）。
//!
//! 2026-12-13 重定位：旧 L13a（L13 parser + L12 编译器 + `bridge` 混成）已原样备份到
//! [`crate::L13b_hybrid`]；本层改为**单一实现**（不再走 bridge），并把 L12 上补齐的
//! 表面/语义能力（运算符、调用语法、`by` 关键字、class/derive、索引族命名空间派发、
//! `Raw::Quoted` 预检查等）与 **core prelude 装载器**一并带进来。
//!
//! 以下为搬入前的原文（描述该实现本身的层次与继承关系）：
//!
//! L12：canonical 层——trait 求解 Val 级重写 + Call 内联节点。
//!
//! **2026-11-17 重建**：按“上一章实现思路 + 本章增量”直接承接 L11——
//! decl 表 + σ 显式替换 + 逐臂 match + P1–P11 + Type N 宇宙 + trait/typeclass
//! + macro_rules + 可变全局/IO builtin + 层内 tests.rs + bump 孪生全部继承；
//! 本层叠加：typeclass.rs 去 Typ 桥接改为 Val 级断言/单向一阶匹配（孪生经
//! v_to_val 交同一 Synth）、Tm::Call/Val::Call 内联节点（值层透明外衣）。
//! 旧 L12 的 canonical iddfs/search、SmolStr 化、算符中缀与 namespace 不在
//! 本次继承面内（偏差见 README §3）。设计说明见本目录 README.md。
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

/// `L12_LOOP` 调试开关（进程级，只读一次；热路径零 env 访问）。
pub(crate) static LOOP_DEBUG: LazyLock<AtomicBool> =
    LazyLock::new(|| AtomicBool::new(std::env::var("L12_LOOP").is_ok()));


/// 逐函数探针（L07 的 `prof` 模块平移继承）：回答"一次 elaborate 里
/// force/eval/quote/unify 各被调多少次"——表示层重构之前必须先有这张账。
/// 总闸是普通 relaxed 原子（不是 `LazyLock`：状态机开销会吃掉 2–3% 热路径），
/// 默认全关、零行为变化；入口 `prof::enable()` 或 bench 的 `--prof` 置位。
pub mod prof {
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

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

    counters!(FORCE, EVAL, QUOTE, VAPP, UNIFY, UNIFY_SP, MATCH_RUN, DECL_FORCE);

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
/// 与 L07 `prof::phases` 同口径（逐章重放升级时一起复制下来）：用来回答
/// 「同一份 match 负载，各章的时间都落在哪个阶段」——覆盖检查
/// （`fully_covered` + `covers` 扫描）、逐臂走查+体检查、嵌套覆盖检查。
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
    /// 臂内：`subst_cxt`（σ 施加到上下文）。
    pub static SUBCXT_NS: AtomicU64 = AtomicU64::new(0);
    /// 臂内：期望类型重锚（force + quote + eval）。
    pub static REANCHOR_NS: AtomicU64 = AtomicU64::new(0);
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
            ("HEADCK_NS", HEADCK_NS.load(Relaxed)),
            ("BODY_NS", BODY_NS.load(Relaxed)),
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

pub(crate) use cxt::Cxt;
use cxt::{CxtScope, DeclEntry, Decls};
use parser::syntax::Raw;
use typeclass::{Assertion, Synth};
use pretty::pretty_tm;
use syntax::{Locals, Pruning, close_ty};

use crate::{list::List, parser_lib::Span};
use smol_str::SmolStr;

mod cxt;
mod canonical;
mod struct_eq;
mod termination;
mod elaboration;
mod observe;
pub(crate) mod parser;
pub mod prelude;
mod pattern_match;
pub(crate) mod pretty;
mod raw_pretty;
pub mod shape;
pub mod surface;
mod syntax;
mod typeclass;
mod unification;
// 硬封印（2026-11-24）：孪生引擎默认不编译，见 Cargo.toml `twins`。
#[cfg(feature = "l12-twin")]
pub(crate) mod bump_spine_iter;
/// 组合环检测纯核（L13 `cxt.rs` 同名函数原样移植）。
pub(crate) mod comb_cycles;

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct MetaVar(u32);

#[derive(Debug, Clone)]
pub enum MetaEntry {
    Solved(Val, VTy),
    Unsolved(VTy),
}

/// trait 期望类型 meta 的创建处信息（Nat 参数冻结修复，方案 A）。
///
/// `goal` 是创建处的原 trait Sum 目标（`solve_trait` 以 `Val::Sum` 头判形；
/// 不能用 `MetaEntry::Unsolved` 里闭合后的 Π 型代替）。`scope` 是创建处
/// 局部作用域（env/lvl/locals/pruning）的快照：实例必须在创建处的 env 里
/// `eval`（否则宽度等实参仍是定义处的 Rigid），抽象也要用创建处
/// `AppPruning` 的同一个 spine。不含 decl（见 [`CxtScope`] 注释）。
#[derive(Debug, Clone)]
pub(crate) struct TraitMetaInfo {
    pub(crate) goal: VTy,
    pub(crate) scope: CxtScope,
    /// 闭解「模板」：Some 时该 meta 的 `Solved` 里存的是**创建处 open val**（带创建处
    /// Bind 的 Rigid），而不是闭 λ。force / 出现点 eval 用这里的 (创建处 Lvl, spine
    /// 下标) 映射经 `subst_lvls_once` 做一次性 level 替换（不 rename/quote 值本体——rename 的 Lam
    /// 臂会 closure_apply 强制字典方法体，把 mkReg 里的 createSignalExpr 副作用在求解
    /// 时提前跑掉）。None = 普通闭解（闭 λ）或未解。
    pub(crate) template: Option<Vec<(Lvl, usize)>>,
}

/// 临时测量探针（`L13A_TW_PROBE`）：一次「不可判定接收者 + 多候选」派发的现场，
/// 在声明收尾时把「最终接收者类型 / 候选实例匹配 / 头部 meta 解出形态」一并
/// 打印。只用于采集证据（docs/l13a-deferred-dispatch.md），不参与任何语义判定。
#[derive(Debug, Clone)]
pub(crate) struct TwProbeEntry {
    pub(crate) method: SmolStr,
    /// 按 trait 名排序后的候选（确定性顺序的候选集合）。
    pub(crate) cands_sorted: Vec<String>,
    /// 当前代码实际选中的候选（收集序第一个）。
    pub(crate) chosen: String,
    /// 若对不可判定接收者也排序，会先选的候选。
    pub(crate) sorted_first: String,
    /// 派发时的接收者类型值。
    pub(crate) recv: Val,
    /// 接收者若是 `Val::Flex`，记下头部 meta 下标（观察它如何被解）。
    pub(crate) head_meta: Option<u32>,
    pub(crate) reported: std::cell::Cell<bool>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ix(u32);

#[derive(Debug, Clone)]
pub enum DeclTm {
    Def,
    Println(Tm),
    Enum,
    /// trait 声明（脱糖为单构造子 enum 的登记结果）。
    Trait,
    /// impl 声明（实例登记结果）。
    TraitImpl,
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
    U(u32),
    Pi(Span<SmolStr>, Icit, Rc<Ty>, Rc<Ty>),
    Let(Span<SmolStr>, Box<Ty>, Box<Tm>, Box<Tm>),
    Meta(MetaVar),
    LiteralType,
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
    /// 结构 + 通配位置）。
    ///
    /// 为什么必须用它替 `==`：`PatternDetail` 是 derived `PartialEq`，`Bind` 的
    /// span 会让**源码名字**参与比较——`case x => x` 与 `case y => y` 被当成不同
    /// 模式。而 binder 名不是值的身份：模式在值层只贡献「骨架 + 槽位数」，名字
    /// 只进 pretty 的名字表，两臂的 `bind_count()` 由骨架唯一决定。
    ///
    /// 方向安全性：`Any` 与 `Bind` 之间**不**判等。二者 `bind_count` 同为 1、
    /// 分支体上下文同构，理论上可判等；这里从严——只会**拒好程序**，不会把
    /// 不等的两张 case 树判等。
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
    U(u32),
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
        /// 构造子名单：**内联 `Span`**（不是 `VSpan`）。宽 enum（width=128）下
        /// 每次 `eval`/`frcs`/`quote` 重建 `Val::Sum` 都要按名单长度分配 `Rc`——
        /// 128 个/次。名单元素从不共享、只读、且 `Span<SmolStr>` 已是 `Clone`，
        /// 内联存储不增加搬运成本。L13 从 L08 起就是这个表示。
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
        let mut cur = self.head.as_deref();
        while let Some(e) = cur {
            if e.lvl == x {
                return Some(if !Self::mentions_level(&e.val, self) {
                    e.val.clone()
                } else {
                    Val::VSub(Rc::new(e.val.clone()), self.clone())
                });
            }
            cur = e.next.as_deref();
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
                Val::U(_) | Val::LiteralType | Val::LiteralIntro(_) => false,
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
                Val::U(_) | Val::LiteralType | Val::LiteralIntro(_) => OccursOutcome::NotFound,
            }
        }
        let mut subs = vec![self.clone()];
        let mut budget = BUDGET;
        go(v, &mut subs, target, &mut budget)
    }

    /// x 是否已有解（旧 `pm_def(x).is_none()` 的否定形式）。
    pub(crate) fn has(&self, x: Lvl) -> bool {
        let mut cur = self.head.as_deref();
        while let Some(e) = cur {
            if e.lvl == x {
                return true;
            }
            cur = e.next.as_deref();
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
    // 语义上不可达：值里出现了超出 quote 层级的 rigid。这是内部不变量破坏，
    // 不是可以静默降级的边界——debug 与 release 都必须 panic（此前
    // debug_assert + release 返回 Ix(0) 会把错位变量静默显示成 0 号变量）。
    assert!(x.0 < l.0, "lvl2ix: {x:?} out of range at {l:?}");
    Ix(l.0 - x.0 - 1)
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
///
/// canonical quickfix 的惰性候选闭包**不放在 Error 里**（那会让每个
/// `Result<_, Error>` 从 40 字节涨到 64 字节并失去 `Send`）：它由出错时的
/// `Infer::quickfix_records` 旁挂，`elaborate_l13a` 用 message 取出后放进
/// `quickfix_map`（见 [`Infer::take_quickfix_for`]）。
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

    /// 补齐缺失的错误 span（内层错误已有更具体 span 时保留内层）。
    /// 空 span（合成节点没有源码区间）不参与定位。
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
    /// 不可判定接收者派发的**确定性候选搜索**状态（见 [`elaboration::DefSearch`] 与
    /// docs/l13a-deferred-dispatch.md §4 修订）：`infer_def_with_search` 在 def 的多次尝试
    /// 期间置 Some，`trait_wrap` 据此按 trait 名字典序取候选并在失败尝试后换下一个。
    /// 只在该 def 的尝试之间存活（进出 def 时 save/restore），不参与已登记语义。
    pub(crate) def_search: Option<Box<elaboration::DefSearch>>,
    /// 歧义方法名缓存：key = `trait_table_gen`。名字被 ≥2 个 trait 声明时才是
    /// 潜在派发歧义点；用于 def 体的保守预扫描（决定是否进入可重试路径）。
    pub(crate) ambiguous_method_cache: RefCell<Option<(usize, Rc<Vec<SmolStr>>)>>,
    /// `trait_definition` 内容代数：任何 TraitDecl 插入后 +1（歧义方法名缓存失效）。
    pub(crate) trait_table_gen: usize,
    /// 临时测量探针（`L13A_TW_PROBE`）：不可判定接收者 + 多候选派发点。
    /// 与 `meta` 同水位（声明收尾按 watermark 报告）；只增不减、不参与语义。
    pub(crate) tw_probe: Vec<TwProbeEntry>,
    meta: Vec<MetaEntry>,
    /// meta 覆写的撤销轨迹（性能评审 P0-2）：每次把既有槽从 Unsolved 覆写为
    /// Solved 前，把旧条目 **move** 进这里（零拷贝）。快照 = 记录
    /// `(meta_undo.len(), meta.len())` 两个水位（O(1)，不再全量深拷贝已解
    /// meta 的解值树）；恢复 = 弹栈逆放 + 截断追加槽。只服务
    /// [`Infer::meta_snapshot`] / [`Infer::meta_restore`] 的回滚语义。
    meta_undo: Vec<(usize, MetaEntry, Option<Vec<(Lvl, usize)>>)>,
    /// 可变全局表（create_global / change_mutable / get_global 族读写；
    /// L06 同款：单线程 RefCell。参考版随 `Infer` 每次调用新建）。
    pub(crate) mutable_map: RefCell<FxHashMap<SmolStr, Val>>,
    /// simplify decl 表的旁路缓存（性能评审 P1-2）：键 = 源表实例代数
    /// （`Decls::ver`，同 ver ⟹ 同实例同内容；简化表继承源 ver 且 `simpl`
    /// 幂等）。卡住 match 每次消费（quote / rename / unify 的 Match 臂）原
    /// 是 O(#decls) 键克隆 + 逐条 `ty` 深拷贝重建；命中时 O(1) 取共享表。
    /// 每 `Infer` 一份（随运行销毁，条目数 ≈ 处理过的 def 数）。
    simpl_cache: Rc<RefCell<FxHashMap<u64, Rc<Decls>>>>,
    /// unify 递归深度防护（L13 同款做法）。每次外部配置（unify_catch /
    /// pattern 编译入口）充值；递归中递减，归零即 Err——防索引槽互相嵌入
    /// 的构造子值比较（SuccCase 的 typ 含索引、索引又是 SuccCase）无限递归。
    unify_fuel: std::cell::Cell<u32>,
    /// 卡住 match 相等性比较的**总次数**预算（与 fuel 无关；每顶层合一入口
    /// 重置）。`(Match, Match)` 臂在结构快路径失效后会逐分支在 fresh rigid 下
    /// 重求值；递归 def 的分支体每层再产生新的卡住 match。次数预算把它变成
    /// 有界失败（快路径先试，只有慢路径比较才计数；review R3/R8）。
    match_cmp_budget: std::cell::Cell<u32>,
    /// 最近一次合一失败的**原因分档**（见 [`UnifyKind`]）。顶层入口 reset、
    /// 失败臂 note、调用方读取；`Cell` 让 `&self` 的 force/quote 路径也能标注。
    unify_kind: std::cell::Cell<UnifyKind>,
    /// 正在展开的 meta 链（跨 meta 环守卫，P5）：force 展开已解 meta 时压栈；
    /// 同一 meta 在栈上再次出现即判定环，返回卡住的 Flex，不再递归烧 fuel。
    /// RefCell 让 &self 的 force 路径可用；展开完成后显式弹栈。
    meta_expanding: RefCell<Vec<MetaVar>>,
    // ── 观察面（LSP 引擎侧接线；L07 平移继承，docs/l07-lsp-port-2026-11-21.md）──
    /// 采集总闸（默认 false：run/bench 口径不带渲染）。
    /// L10 trait 实例求解器（表驱动 Prolog；与孪生共用同一算法）。
    pub(crate) trait_solver: Synth,
    /// trait 名 → (参数表, out 掩码, 方法表)（TraitDecl 登记，trait_wrap 查询）。
    pub(crate) trait_definition: Rc<FxHashMap<
        String,
        (
            Vec<(Span<SmolStr>, Raw, Icit)>,
            Vec<bool>,
            // 方法表：(名字, 参数, 返回类型, **默认体**)。默认体是特性 #11：
            // impl 未提供该方法时按 trait 声明序补齐（记录按位置应用）。
            Vec<(Span<SmolStr>, Vec<(Span<SmolStr>, Raw, Icit)>, Raw, Option<Raw>)>,
        ),
    >>,
    /// trait 名 → out 参数掩码（solve_trait 过滤 out 位；同时是“按名判 trait”的
    /// 依据——trait 与 enum 共用 Sum 表示，不进 Val/Tm）。
    pub(crate) trait_out_param: Rc<FxHashMap<String, Vec<bool>>>,
    /// trait 名 → 它的 supertrait 名（特性 #13）：用于**传递合并**方法表与
    /// **继承环检测**（`trait A: B`、`trait B: A` 必须报错而不是无限递归）。
    pub(crate) trait_supertraits: Rc<FxHashMap<String, Vec<String>>>,
    /// inherent impl 块序号：同名 `$inherent$<T>` 需要唯一后缀（一个类型可有多个块）。
    pub(crate) inherent_seq: usize,
    /// 预检查项表（缺口特性 #5 的 Phase A 载体）：`Raw::Quoted(idx)` 指进来。
    /// 条目 = (项, 类型值)，两都在 intern 时的上下文层级下。只增不减。
    /// 预检查项表（`Raw::Quoted(idx)` 指进来）。
    ///
    /// - `Term(tm, kind)`：命名空间派发的**实参项**（只在同一上下文里立即使用）；
    /// - `Type(v)`：class Phase A 推断出的**字段类型值**——存 **Val** 而不是 Tm：
    ///   Tm 的 de Bruijn 索引是层级相对的，而字段类型会被**任意层级**的后续声明复用
    ///   （27-blackbox 的 `unbound de Bruijn index Ix(11)` 即此），Val 与层级无关，
    ///   使用处按当前层级 quote 即可。
    pub(crate) quoted: std::cell::RefCell<Vec<QEntry>>, 
    /// trait 名 → 关联类型声明（特性 #12）：(名字, 默认类型)。
    /// impl 里 `type X = T` 覆盖默认；两边都没有 ⇒ 报错（不得静默留洞）。
    pub(crate) trait_assoc: Rc<FxHashMap<String, Vec<(SmolStr, Option<Raw>)>>>,
    /// 期望类型定向的投影派发提示（2026-12-09，旧 L13a 修法回移植）：
    /// `check` 在投影位置设置 `(方法名, 期望类型)`，`trait_wrap` 只在同名方法上用它，
    /// 且仅当该 trait 恰有一个 out 位时生效。
    pub(crate) out_hint: Option<(SmolStr, Val)>,
    /// 当前 let/字段绑定名（L13 `cxt.binding_name` 的同位）：
    /// 隐式 `BindingName` 参数合成时取它（`newUIntInput` 之类的工厂靠这条拿到信号名）。
    pub(crate) binding_name: Option<SmolStr>,
    /// 最近一次 trait 求解失败的原因（UnifyError 为无字段 unit，原因旁存；
    /// Def 臂把它转成 Error 文案）。
    pub(crate) trait_error: RefCell<Option<String>>,
    /// 与 trait_error 配对：失败 trait 元变量创建时对应的源码 span。
    pub(crate) trait_error_span: RefCell<Option<Span<()>>>,
    /// 每个 meta 创建时的源码 span（与 `meta` 下标一一对齐；用于把 trait
    /// 求解失败定位到引入该约束的表达式）。
    pub(crate) meta_spans: Vec<Option<Span<()>>>,
    /// 与 `meta` 下标对齐：该 meta 是否由源码 `_`（Raw::Hole）创建。
    /// Def 体收尾的「未求解 hole」检查只认这些（见 observe.rs）。
    pub(crate) meta_hole: Vec<bool>,
    /// 与 `meta` 下标对齐：trait 期望类型 meta 的创建处信息（`goal` + 作用域
    /// 快照）。非 trait meta 为 None。已解后条目保留——`meta_restore` 可能把
    /// 槽回滚回 Unsolved，仍需原 goal 才能再解。水位与 `meta_spans` 相同：
    /// `new_meta` 追加、`meta_restore` 截断、`Clone` 复制。
    pub(crate) trait_meta: Vec<Option<TraitMetaInfo>>,
    /// `meta_hole` 里 true 的个数（单调计数）。Def 臂用它判「本次 def 期间是否
    /// 新增过 `_` 洞的 meta」——没新增就不必走整棵 t_tm 的扫描（绝大多数 def）。
    hole_meta_count: usize,
    /// 宏调用区间 (start_offset, end_offset)：`splice_transcriber` 把模板字面量
    /// token 的 span 改写为整个宏调用区间（错误定位用），这类 span 不是源码
    /// token。观察面的 inlay 锚点必须跳过它们——否则 calc 展开出的 `_c` let
    /// 会在 calc 块末尾冒出一堆莫名其妙的 `: 类型`。
    pub(crate) macro_invocation_spans: Vec<(u32, u32)>,
    /// 当前正在检查的 Raw 源码 span（供 fresh_meta 记录 meta_origins）。
    pub(crate) current_span: Option<Span<()>>,
    /// 当前用户源文件的 path_id（诊断 span 只取该文件的 token，避免
    /// 宏展开时混入 prelude 宏定义文件里的大偏移）。
    pub(crate) source_path_id: Option<u32>,
    // ── 观察面（L07/L08 移植，2026-11-23）───────────────────────────────────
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
    /// match 分支体等收集到的「首条以外的」错误（L13 `accumulated_errors` 同款）。
    /// `Compiler::compile` 在返回 Err(first) 前把其余错误推进来，由 LSP 文件轮
    /// 逐 decl drain 成独立诊断。
    pub(crate) accumulated_errors: Vec<Error>,
    /// effect 分类（def-replay）：名字是否（传递）调用了非纯 builtin。
    /// 声明时算一次（见 `tm_has_effect`），后续扫描 O(1) 命中，不在 eval 热路径重扫。
    pub(crate) def_effectful: rustc_hash::FxHashSet<SmolStr>,
    /// 无参且 effectful 的 def → 其 elaborated body。每次 `Tm::Decl` lookup
    /// 重放 body（`def-replay`，语义见 docs/hdl-def-body-hardware-statements.md）。
    pub(crate) def_replay_body: FxHashMap<SmolStr, Rc<Tm>>,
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
    pub(crate) decl_shapes: RefCell<FxHashMap<SmolStr, Vec<shape::MatchShape>>>,
    /// 构造子 hover 的渲染记忆化（限定键 → 串）。
    pub(crate) ctor_pretty: FxHashMap<SmolStr, Rc<String>>,
    // ── canonical quickfix 旁挂（2026-12-18 移植）──────────────────────────
    // 放结构体末尾是为了不动旧字段的偏移：前面保持原布局，热字段不因这次新增
    // 而跨 cache line。
    /// 源码洞 meta → 捕获的 (search cxt, open target type)，供 canonical
    /// quickfix 的惰性搜索闭包使用（L13 把这组数据放在 MetaEntry 里；
    /// L13a 的 MetaEntry 只存闭合后的类型，所以按 meta 下标稀疏旁挂）。
    /// 只有 `mark_hole_meta` 记录的 `_` 洞有条目；`Clone` 不携带（搜索闭包
    /// 只需要 meta 状态，不需要它；避免快照名字表被跨 clone 共享）。
    pub(crate) meta_search: FxHashMap<u32, (Cxt, VTy)>,
    /// (出错 message, canonical search 闭包) 旁挂队列：Error 保持 2 字段 40 字节
    /// 且 `Send`；`elaborate_l13a` 在拿到 Err 后用 message 从队列取回闭包。
    /// 仅 `quickfix_collect == true` 时才会 push（CLI/prelude 装载默认为关，
    /// 因此 prelude 里的 5100 个 `_` 不付 detached snapshot 成本）。`Clone` 清空。
    pub(crate) quickfix_records: Vec<(String, Box<dyn Fn() -> Option<String>>)>,
    /// 是否收集 canonical quickfix 的 hole 上下文（只有 LSP `elaborate_l13a`
    /// 置 true；CLI/prelude 装载及其它 API 保持 false）。
    pub(crate) quickfix_collect: bool,
    /// canonical 搜索的候选探测预算（`iddfs` 进入时重置）：一次搜索最多处理
    /// `canonical::CANONICAL_SEARCH_BUDGET` 个候选。耗尽是 `SearchError::BudgetExhausted`，
    /// 不当作「目标无解」。`clone` 复制当前值（搜索前 `iddfs` 总会重置）。
    pub(crate) canonical_search_budget: std::cell::Cell<u32>,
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
/// 分支体检查）最多做这么多次比较，超出按"无法判定为相等"保守失败
/// （L07 P3 记为 `Undecided`）。
///
/// 2026-12-15：64 → 256。递归定义在中性参数上保留调用身份后，转换比较会做
/// 少量按需 δ / 常量 case 树比较；`adder_proof` 需要 >64 次（128 已通过，
/// 256 留余量）。有界性测试钉住「耗尽 ⇒ Undecided」，不把判不出来当相等。
/// 已知取舍：更深的合法比较仍可能报无法判定（文档化启发式上限）。
pub(crate) const MATCH_CMP_BUDGET: u32 = 256;

/// [`Infer::meta_snapshot`] 的回滚句柄：undo 轨迹与 meta 表的两个水位
/// （undo-log 方案，见 [`Infer::meta_snapshot`] 文档）。
#[derive(Debug, Clone, Copy)]
pub(crate) struct MetaSnapshot {
    undo_len: usize,
    meta_len: usize,
    /// canonical-quickfix 旁挂记录的水位（回滚探测里 Err 若产生过记录要丢掉）。
    quickfix_len: usize,
}

/// `Raw::Quoted` 的两种载荷（见 `Infer::quoted` 的注释）。
#[derive(Clone)]
pub(crate) enum QEntry {
    Term(Tm, Val),
    Type(Val),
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
    kept_before: &[u32],
    depth: u32,
    inline_budget: &mut u32,
) -> Option<Tm> {
    let go = |t: &Tm,
              old_n: u32,
              target_n: u32,
              depth: u32,
              budget: &mut u32|
     -> Option<Tm> { close_tm_to_binds(t, old_n, target_n, slots, kept_before, depth, budget) };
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
                    // 保留绑定器的外层序下标：由 `kept_before` 前缀和 O(1) 查出（原为 O(j) 扫描）。
                    let kept_idx = kept_before.get(j as usize).copied()?;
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
                    close_tm_to_binds(tm, j, target_n, slots, kept_before, depth, inline_budget)
                }
            }
        }
        Tm::Decl(_) | Tm::U(_) | Tm::Meta(_) | Tm::LiteralType | Tm::LiteralIntro(_)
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
fn close_meta_ty(cxt: &Cxt, ty: &Tm) -> Option<Tm> {
    let mut locals = Vec::new();
    collect_close_locals(&cxt.locals, &mut locals);
    if locals.len() as u32 != cxt.lvl.0 {
        return None;
    }
    let mut kept_before = Vec::with_capacity(locals.len());
    let mut k = 0u32;
    for l in &locals {
        kept_before.push(k);
        if matches!(l, CloseLocal::Bind { .. }) {
            k += 1;
        }
    }
    let mut budget = 100_000u32;
    let mut binds: Vec<(Span<SmolStr>, Tm, u32)> = Vec::new();
    let mut slot = 0usize;
    let mut kept = 0u32;
    for l in &locals {
        if let CloseLocal::Bind { name, ty: bty } = l {
            let dom = close_tm_to_binds(bty, slot as u32, kept, &locals[..slot], &kept_before[..slot], 0, &mut budget)?;
            binds.push((name.clone(), dom, kept));
            kept += 1;
        }
        slot += 1;
    }
    let body = close_tm_to_binds(ty, cxt.lvl.0, kept, &locals, &kept_before, 0, &mut budget)?;
    let mut out = body;
    for (name, dom, _) in binds.into_iter().rev() {
        out = Tm::Pi(name, Icit::Expl, Rc::new(dom), Rc::new(out));
    }
    Some(out)
}

impl Infer {
    pub fn new() -> Self {
        Self {
            def_search: None,
            ambiguous_method_cache: RefCell::new(None),
            trait_table_gen: 0,
            tw_probe: Vec::new(),
            meta: vec![],
            meta_undo: vec![],
            meta_spans: vec![],
            meta_hole: vec![],
            trait_meta: vec![],
            hole_meta_count: 0,
            macro_invocation_spans: vec![],
            current_span: None,
            source_path_id: None,
            mutable_map: RefCell::new(FxHashMap::default()),
            simpl_cache: Rc::new(RefCell::new(FxHashMap::default())),
            unify_fuel: std::cell::Cell::new(unify_fuel_budget()),
            match_cmp_budget: std::cell::Cell::new(MATCH_CMP_BUDGET),
            unify_kind: std::cell::Cell::new(UnifyKind::Absurd),
            meta_expanding: RefCell::new(Vec::new()),
            trait_solver: Synth::new(),
            trait_definition: Rc::new(FxHashMap::default()),
            trait_supertraits: Rc::new(FxHashMap::default()),
            trait_assoc: Rc::new(FxHashMap::default()),
            out_hint: None,
            binding_name: None,
            quoted: std::cell::RefCell::new(Vec::new()),
            inherent_seq: 0,
            trait_out_param: Rc::new(FxHashMap::default()),
            trait_error: RefCell::new(None),
            trait_error_span: RefCell::new(None),
            lsp_collect: false,
            hover_table: Vec::new(),
            completion_table: Vec::new(),
            inlay_hint_table: Vec::new(),
            println_spans: Vec::new(),
            check_issue_lines: Vec::new(),
            issue_drained: 0,
            failed_decls: Vec::new(),
            accumulated_errors: Vec::new(),
            def_effectful: Default::default(),
            def_replay_body: FxHashMap::default(),
            hover_query: None,
            inlay_query: None,
            decl_spans: FxHashMap::default(),
            decl_pretty: FxHashMap::default(),
            decl_shapes: RefCell::new(FxHashMap::default()),
            ctor_pretty: FxHashMap::default(),
            meta_search: FxHashMap::default(),
            quickfix_records: Vec::new(),
            quickfix_collect: false,
            canonical_search_budget: std::cell::Cell::new(0),
        }
    }
}

impl Clone for Infer {
    /// 浅层状态克隆（LSP 每文件一轮 / prelude 缓存快照用）：保留 prelude
    /// 的 decl 旁表与形状登记，清空观察表、临时 solver 字段与渲染缓存——
    /// 新的一轮从干净的观察面开始，Prelude 定义仍可 hover/goto。
    fn clone(&self) -> Self {
        Infer {
            def_search: None,
            ambiguous_method_cache: RefCell::new(None),
            trait_table_gen: self.trait_table_gen,
            tw_probe: Vec::new(),
            meta: self.meta.clone(),
            meta_undo: self.meta_undo.clone(),
            meta_spans: self.meta_spans.clone(),
            meta_hole: self.meta_hole.clone(),
            trait_meta: self.trait_meta.clone(),
            hole_meta_count: self.hole_meta_count,
            macro_invocation_spans: self.macro_invocation_spans.clone(),
            current_span: None,
            source_path_id: self.source_path_id,
            mutable_map: RefCell::new(self.mutable_map.borrow().clone()),
            simpl_cache: Rc::clone(&self.simpl_cache),
            unify_fuel: std::cell::Cell::new(self.unify_fuel.get()),
            match_cmp_budget: std::cell::Cell::new(self.match_cmp_budget.get()),
            unify_kind: std::cell::Cell::new(self.unify_kind.get()),
            meta_expanding: RefCell::new(Vec::new()),
            trait_solver: self.trait_solver.clone(),
            trait_definition: self.trait_definition.clone(),
            trait_out_param: self.trait_out_param.clone(),
            trait_supertraits: self.trait_supertraits.clone(),
            inherent_seq: self.inherent_seq,
            quoted: RefCell::new(self.quoted.borrow().clone()),
            trait_assoc: self.trait_assoc.clone(),
            out_hint: None,
            binding_name: None,
            trait_error: RefCell::new(None),
            trait_error_span: RefCell::new(None),
            lsp_collect: self.lsp_collect,
            hover_table: Vec::new(),
            completion_table: Vec::new(),
            inlay_hint_table: Vec::new(),
            println_spans: Vec::new(),
            check_issue_lines: Vec::new(),
            issue_drained: self.issue_drained,
            failed_decls: Vec::new(),
            accumulated_errors: Vec::new(),
            def_effectful: self.def_effectful.clone(),
            def_replay_body: self.def_replay_body.clone(),
            hover_query: self.hover_query,
            inlay_query: self.inlay_query,
            decl_spans: self.decl_spans.clone(),
            decl_pretty: self.decl_pretty.clone(),
            decl_shapes: RefCell::new(self.decl_shapes.borrow().clone()),
            ctor_pretty: FxHashMap::default(),
            meta_search: FxHashMap::default(),
            quickfix_records: Vec::new(),
            quickfix_collect: self.quickfix_collect,
            canonical_search_budget: std::cell::Cell::new(self.canonical_search_budget.get()),
        }
    }
}

impl Infer {
    fn new_meta(&mut self, a: VTy) -> MetaVar {
        self.meta.push(MetaEntry::Unsolved(a));
        self.meta_spans.push(self.current_span);
        self.meta_hole.push(false);
        self.trait_meta.push(None);
        MetaVar(self.meta.len() as u32 - 1)
    }

    /// 覆写既有 meta 槽为已解：旧条目 move 进撤销轨迹（零拷贝），快照回滚
    /// 时按 LIFO 逆放。所有 `self.meta[i]` 的覆写必须走这里（`new_meta` 的
    /// 追加槽由快照的 meta_len 水位覆盖，不入轨迹）。
    fn overwrite_meta(&mut self, m: MetaVar, entry: MetaEntry) {
        let old = std::mem::replace(&mut self.meta[m.0 as usize], entry);
        // trait 模板也随 meta 状态一起进 undo 轨迹（Solved 值可能是 template 形式的 open val；
        // 回滚若只回 meta 不回 template，会把旧的 level→spine 映射配给一份别种形式的解）。
        let old_template = self
            .trait_meta
            .get(m.0 as usize)
            .and_then(|x| x.as_ref())
            .and_then(|i| i.template.clone());
        self.meta_undo.push((m.0 as usize, old, old_template));
    }

    /// 生成一个元变量：类型按当前上下文封口，项形如 `?m <pruning>`（只取可见参数）。
    ///
    /// L10 增量：期望类型是 **trait Sum**（按名字在 `trait_out_param` 判形）
    /// 时先尝试即时实例合成；无实例则挂未解 meta（**不走 pruning**），
    /// 等 def 体检查完的 `solve_multi_trait` 统一求解/报错。期望类型可能被
    /// 精化 σ 包裹，先 force 推开再判形。
    /// 未解 trait meta 与普通 meta 完全同形：闭 Π 类型 + `AppPruning`，
    /// 原 Sum goal 与创建处作用域在 `trait_meta` 旁表里等 `solve_multi_trait`。
    /// 期望类型可能被精化 σ 包裹，先 force 推开再判形。
    fn fresh_meta(&mut self, decl: &Decls, cxt: &Cxt, a: VTy) -> Tm {
        let a = self.force(decl, a);
        // Nat 参数冻结修复：即时试解失败后不再返回裸 `Tm::Meta(m)`（没有 Π 型
        // 闭合、没有 pruning，`Solved` 里的创建处开值会被调用点原样冻结）。
        // 与普通 meta 同一条路：close_meta_ty 闭合 + AppPruning；原 Sum goal 与
        // 创建处作用域记入 `trait_meta` 旁表，solve_multi_trait 用侧表 goal
        // 求解后按出现处 spine 抽象成闭 λ。
        let mut trait_goal = None;
        if let Val::Sum(name, ..) = &a {
            if self.trait_out_param.contains_key(name.data.as_str()) {
                if let Ok(Some((tm, _))) = self.solve_trait(decl, cxt, a.clone(), false) {
                    return tm;
                }
                trait_goal = Some(a.clone());
            }
        }
        let quoted = self.quote(decl, cxt.lvl, a);
        let closed = match close_meta_ty(cxt, &quoted) {
            Some(closed) => closed,
            // 无法表示（例如类型真的引用了无法内联的局部定义）：回退到旧闭合，
            // 保持行为不变；不静默丢变量。只在 fallback 时 move 原 `quoted`。
            None => close_ty(cxt.locals.clone(), quoted),
        };
        let m = self.new_meta(self.eval(decl, &List::new(), &closed));
        if let Some(goal) = trait_goal {
            self.trait_meta[m.0 as usize] = Some(TraitMetaInfo {
                goal,
                scope: cxt.scope_snapshot(),
                template: None,
            });
        }
        Tm::AppPruning(Box::new(Tm::Meta(m)), cxt.pruning.clone())
    }

    /// 深 force：把 σ/VSub 推进 Sum/SumCase/Obj 的嵌套槽（trait 断言转
    /// `Typ` 前的展开；新 L09 的 force 已在读点推开顶层，此函数只补结构槽）。
    pub(crate) fn force_deep(&self, decl: &Decls, v: Val) -> Val {
        match self.force(decl, v) {
            Val::Sum(name, params, cases) => Val::Sum(
                name,
                Rc::new(
                    params
                        .iter()
                        .map(|(n, v, t, i)| {
                            (
                                n.clone(),
                                Rc::new(self.force_deep(decl, (**v).clone())),
                                Rc::new(self.force_deep(decl, (**t).clone())),
                                *i,
                            )
                        })
                        .collect(),
                ),
                cases,
            ),
            Val::SumCase { typ, case_name, datas } => Val::SumCase {
                typ: Rc::new(self.force_deep(decl, (*typ).clone())),
                case_name,
                datas: Rc::new(
                    datas
                        .iter()
                        .map(|(n, v, i)| (n.clone(), Rc::new(self.force_deep(decl, (**v).clone())), *i))
                        .collect(),
                ),
            },
            Val::Obj(o, n, sp) => Val::Obj(Rc::new(self.force_deep(decl, (*o).clone())), n, sp),
            other => other,
        }
    }

    /// 取走最近一次 trait 求解失败的原因（Def 臂把 UnifyError 转 Error 文案）。
    pub(crate) fn take_trait_error(&self) -> Option<String> {
        self.trait_error.borrow_mut().take()
    }

    pub(crate) fn take_trait_error_span(&self) -> Option<Span<()>> {
        self.trait_error_span.borrow_mut().take()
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
    pub(crate) fn meta_len_now(&self) -> usize {
        self.meta.len()
    }

    pub(crate) fn meta_snapshot(&self) -> MetaSnapshot {
        MetaSnapshot {
            undo_len: self.meta_undo.len(),
            meta_len: self.meta.len(),
            quickfix_len: self.quickfix_records.len(),
        }
    }

    pub(crate) fn meta_restore(&mut self, snap: MetaSnapshot) {
        // 先逆放覆写（轨迹 LIFO；后入的条目对应后发生的覆写——同槽多次覆写
        // 逐层还原），再截断快照后追加的槽。逆放可能触及 ≥ meta_len 的槽
        // （快照后 push 又被覆写的），随后 truncate 一并丢弃——顺序不可换
        // （先截断会越界写）。
        while self.meta_undo.len() > snap.undo_len {
            let (i, old, old_template) = self.meta_undo.pop().expect("meta_undo 水位不变式");
            self.meta[i] = old;
            if let Some(Some(info)) = self.trait_meta.get_mut(i) {
                info.template = old_template;
            }
        }
        self.meta.truncate(snap.meta_len);
        self.meta_spans.truncate(snap.meta_len);
        self.meta_hole.truncate(snap.meta_len);
        self.trait_meta.truncate(snap.meta_len);
        self.meta_search.retain(|i, _| (*i as usize) < self.meta.len());
        self.quickfix_records.truncate(snap.quickfix_len);
    }

    /// 取走与 `msg` 匹配的最早一条 canonical-quickfix 闭包。`Error` 只有
    /// message+span（保持 40 字节且 Send），所以 `elaborate_l13a` 在 Err 之后
    /// 用 message 从旁挂队列里取回。
    pub(crate) fn take_quickfix_for(
        &mut self,
        msg: &str,
    ) -> Option<Box<dyn Fn() -> Option<String>>> {
        let i = self.quickfix_records.iter().position(|(m, _)| m == msg)?;
        Some(self.quickfix_records.remove(i).1)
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
                        if self.meta_expanding.borrow().iter().any(|x| *x == m) {
                            if LOOP_DEBUG.load(Ordering::Relaxed) {
                                eprintln!("  force meta cycle at {}", m.0);
                            }
                            return Val::Flex(m, sp);
                        }
                        if !burn(&self.unify_fuel) {
                            return Val::Flex(m, sp);
                        }
                        if LOOP_DEBUG.load(Ordering::Relaxed) && self.unify_fuel.get() < 2200 {
                            eprintln!("  force-expand meta {} (fuel {})", m.0, self.unify_fuel.get());
                        }
                        self.meta_expanding.borrow_mut().push(m);
                        let applied = match self.trait_template_apply(decl, m, &t_solved, &sp) {
                            Some(v) => v,
                            None => self.v_app_sp(decl, t_solved, sp),
                        };
                        let out = self.force(decl, applied);
                        // 展开完成：弹出本次压栈的条目（LIFO 快路径 O(1) swap/pop，避免 Vec::remove 整体搬移）
                        let mut st = self.meta_expanding.borrow_mut();
                        if st.last() == Some(&m) {
                            st.pop();
                        } else if let Some(i) = st.iter().rposition(|x| *x == m) {
                            st.swap_remove(i);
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
                    let recursive = e.is_self_ref(name.as_str());
                    let unfolded = self.force(decl, self.v_app_sp(decl, e.val.clone(), sp.clone()));
                    if recursive && matches!(unfolded, Val::Match(..)) {
                        Val::Decl(name, sp)
                    } else {
                        unfolded
                    }
                }
                None => Val::Decl(name, sp),
                _ => Val::Decl(name, sp),
            },
            // 卡住的内建：实参按自然序（应用序）交给对应 builtin 体归约
            // （L06 builtin 注册表的全部函数体）；元数不足 / 实参不合 /
            // 缺名时保持卡住。名字 + 实参 spine 由 eval(Tm::Prim) 构造。
            // 实参先 force 再检查字面量：spine 槽可能存的是**未归约的嵌套
            // prim**（如 change_mutable 存的 `f old`、源码里的嵌套应用），
            // 不 force 则外层永远过不了字面量检查，prim 链失去可组合性
            // （与 Val::Obj 分支先 force 头部的纪律对齐）。
            Val::Prim(name, sp) => {
                if sp.len() < Self::prim_min_arity(name.as_str()) {
                    return Val::Prim(name, sp);
                }
                if burn(&self.unify_fuel) {
                    let mut args: Vec<Val> =
                        sp.iter().map(|(v, _)| self.force(decl, v.clone())).collect();
                    args.reverse(); // spine 头 = 最后应用 → 自然序
                    if let Some(v) = self.prim_reduce(decl, &name, &args) {
                        return self.force(decl, v);
                    }
                }
                Val::Prim(name, sp)
            }
            Val::Obj(v, name, sp) => {
                let v = self.force(decl, (*v).clone());
                match project(&v, &name) {
                    Some(p) if burn(&self.unify_fuel) => {
                        self.force(decl, self.v_app_sp(decl, p, sp))
                    }
                    _ => Val::Obj(Rc::new(v), name, sp),
                }
            }
            // 构造子值不是"已经算完的叶子"：它的字段里可能有待归约的 prim
            // （HDL class create 的每个 `let _ = change_mutable` 最终都以构造子
            // 字段的形式躺在这里）。参考版 force 会强制每个 data（"side effects
            // must run regardless"）；L13a 旧实现直接返回 SumCase，导致类体的
            // 全局登记/变更在 create 求值期永不执行，get_global 卡住、Verilog
            // 输出退化成未归约的 case 树。这里按字段顺序强制并写回已归约字段，
            // 保证副作用只随值的建立执行一次，后续 force 读回稳定形态。
            Val::SumCase { typ, case_name, datas } => {
                // 构造子字段在 eval（Tm::SumCase）时已经逐个求值；fully applied
                // def 应用与 prim 应用也在 v_app 点执行（本层 eager prim_reduce +
                // closure_apply）。旧实现无条件递归 force 全部字段会在每次 force
                // 时重建整棵 ModuleTree/record 树，共享子值被重复遍历，实测
                // 19-stream 从 ~2.7s 退化到 12.5s、18-utils 到 70s、20-misc 到
                // 37.6s。字段已是 eager 求值产物，此处直接返回 WHNF 形态；
                // 如未来引入惰性字段，应在构造点强制，而不是每次 force 全树。
                Val::SumCase { typ, case_name, datas }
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
                if sp.is_empty() {
                    return head;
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
            Val::Sum(name, params, cases) => Val::Sum(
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
                // 构造子名单只有**名字**，σ 永远影响不到它——直接共享 `Rc`。
                cases,
            ),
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

/// Verilog-compat 命名端口连接（`child u1 (.a(x))`）：从子模块自己的树里判定端口方向，
/// 再经 prelude 的 `vconnEmit` 发出赋值。移植自 L13 `cxt::vconn_builtin`（`SumCase` 用
/// `case_name` 而不是 `index`）。
fn vconn_builtin(infer: &Infer, decl: &Decls, args: &[Val]) -> Option<Val> {
    let noop = || Some(Val::U(0));
    if args.len() < 3 { return None; }
    let child_tree = args[0].clone();
    let port = args[1].clone();
    let sig = args[2].clone();
    let ctor_name = |v: &Val| -> Option<String> {
        match v {
            Val::SumCase { case_name, .. } => Some(case_name.data.to_string()),
            _ => None,
        }
    };
    if ctor_name(&port).as_deref() != Some("subSignal") { return noop(); }
    let pdata = match &port { Val::SumCase { datas, .. } => datas, _ => return noop() };
    let lit_str = |v: &Val| -> Option<String> {
        match v { Val::LiteralIntro(s) => Some(s.data.clone()), _ => None }
    };
    let pname = match pdata.get(1).and_then(|d| lit_str(&d.1)) { Some(x) => x, None => return noop() };
    let field = |v: &Val, name: &str| -> Option<Val> {
        match v {
            Val::SumCase { datas, .. } => datas.iter().find(|d| d.0.data == name).map(|d| (*d.1).clone()),
            _ => None,
        }
    };
    let field_str = |v: &Val, name: &str| -> Option<String> {
        field(v, name).and_then(|x| lit_str(&x))
    };
    let forced = infer.force(decl, child_tree);
    let data = match field(&forced, "data") { Some(v) => infer.force(decl, v), None => return noop() };
    let head_def = match field(&data, "x") { Some(v) => infer.force(decl, v), None => return noop() };
    let mut is_input = false;
    let mut cur = match field(&head_def, "expr") { Some(v) => infer.force(decl, v), None => return noop() };
    while let Some("cons") = ctor_name(&cur).as_deref() {
        let (x, xs) = match (field(&cur, "x"), field(&cur, "xs")) { (Some(x), Some(xs)) => (x, xs), _ => break };
        let xf = infer.force(decl, x);
        let cn = ctor_name(&xf).unwrap_or_default();
        if matches!(cn.as_str(), "createIn" | "createInWidth" | "createSIntInWidth")
            && field_str(&xf, "name").as_deref() == Some(pname.as_str())
        {
            is_input = true;
            break;
        }
        cur = infer.force(decl, xs);
    }
    let bool_name = if is_input { "Boolean.true" } else { "Boolean.false" };
    let b = match decl.get(&SmolStr::new(bool_name)).map(|e| e.val.clone()) { Some(v) => v, None => return noop() };
    if let Some(emit) = decl.get(&SmolStr::new("vconnEmit")).map(|e| e.val.clone()) {
        let e = infer.v_app(decl, emit, b, Icit::Expl);
        let e = infer.v_app(decl, e, port, Icit::Expl);
        let _ = infer.v_app(decl, e, sig, Icit::Expl);
    }
    noop()
}
    /// 把 succ 链数出 u64（本层没有原生 `Val::Nat`）。
    /// 非 ground（尾上挂着 Rigid/Flex/其它形态）返回 0——与 L13 `count_nat_forced` 同口径。
    fn count_nat_forced(&self, decl: &Decls, val: &Val) -> u64 {
        let mut count = 0u64;
        let mut current = self.force(decl, val.clone());
        loop {
            match &current {
                Val::SumCase { case_name, datas, .. }
                    if datas.is_empty() && case_name.data == "zero" =>
                {
                    return count;
                }
                Val::SumCase { case_name, datas, .. }
                    if datas.len() == 1 && case_name.data == "succ" =>
                {
                    match datas.first() {
                        Some((_, prev, _)) => {
                            count = match count.checked_add(1) {
                                Some(c) => c,
                                None => return 0,
                            };
                            current = self.force(decl, (**prev).clone());
                        }
                        None => return 0,
                    }
                }
                _ => return 0,
            }
        }
    }

    /// succ 链是否**完全 ground**（能数到 zero）；卡住（Rigid/Flex/其它）为 false。
    fn nat_is_ground(&self, decl: &Decls, val: &Val) -> bool {
        let mut current = self.force(decl, val.clone());
        loop {
            match &current {
                Val::SumCase { case_name, datas, .. }
                    if datas.is_empty() && case_name.data == "zero" =>
                {
                    return true;
                }
                Val::SumCase { case_name, datas, .. }
                    if datas.len() == 1 && case_name.data == "succ" =>
                {
                    match datas.first() {
                        Some((_, prev, _)) => current = self.force(decl, (**prev).clone()),
                        None => return false,
                    }
                }
                _ => return false,
            }
        }
    }
    /// 纯 builtin 白名单：不读/写全局可变状态、不碰文件系统、不动态求值其他 def。
    /// `tm_has_effect` 用「prim 且不在纯名单 ⇒ effectful」的保守分类：
    /// 以后新增 effect prim 不需要记得登记（自然按 effectful 处理），新增纯 prim
    /// 则必须加到这里（漏了只是保守地多 replay，不会漏 effect）。
    pub(crate) fn prim_is_pure(name: &str) -> bool {
        matches!(
            name,
            "string_concat" | "str_eq" | "str_indent2" | "nat_to_dec" | "width_range"
                | "nat_is_ground"
        )
    }

    /// 扫一颗已 elaborated 的项：是否（传递）会调用 effectful builtin。
    /// `def_effectful` 是声明时逐 def 填的集合（见 Def 臂）：遇到已分类的 def 名
    /// O(1) 命中，不在每次 `Tm::Decl` lookup 重扫。当前正在声明的 def 还不在集合里
    /// （自引用按 false 处；其它分支里的直接 effect 仍能找到）。
    pub(crate) fn tm_has_effect(&self, decl: &Decls, t: &Tm) -> bool {
        let mut stack: Vec<&Tm> = vec![t];
        while let Some(x) = stack.pop() {
            match x {
                Tm::Var(_)
                | Tm::U(_)
                | Tm::Meta(_)
                | Tm::LiteralType
                | Tm::LiteralIntro(_)
                | Tm::Prim(_) => {}
                Tm::Decl(n) => {
                    if self.def_effectful.contains(n.as_str()) {
                        return true;
                    }
                    if let Some(e) = decl.get(n.as_str()) {
                        if e.prim.is_some() && !Self::prim_is_pure(n.as_str()) {
                            return true;
                        }
                    }
                }
                Tm::Obj(h, _) | Tm::AppPruning(h, _) => stack.push(h),
                Tm::Lam(_, _, b) => stack.push(b),
                Tm::App(f, a, _) => {
                    stack.push(f);
                    stack.push(a);
                }
                Tm::Pi(_, _, a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                Tm::Let(_, a, b, c) => {
                    stack.push(a);
                    stack.push(b);
                    stack.push(c);
                }
                Tm::Sum(_, ps, _) => {
                    for (_, v, ty, _) in ps.iter() {
                        stack.push(v);
                        stack.push(ty);
                    }
                }
                Tm::SumCase { typ, datas, .. } => {
                    stack.push(typ);
                    for (_, v, _) in datas.iter() {
                        stack.push(v);
                    }
                }
                Tm::Match(s, arms) => {
                    stack.push(s);
                    for (_, b) in arms.iter() {
                        stack.push(b);
                    }
                }
            }
        }
        false
    }

    /// `prim_reduce` 所需的最少参数个数（少于该数时 `prim_reduce` 必返回 `None`）。
    /// 未列出的名字保守返回 0（不做预判，行为与原先完全一致）。
    #[inline]
    pub(crate) fn prim_min_arity(name: &str) -> usize {
        match name {
            "string_concat" | "str_eq" | "check_comb_cycles" | "create_global"
            | "change_mutable" | "get_global_default" => 2,
            "str_indent2" | "string_to_global_type" | "nat_to_dec" | "width_range"
            | "nat_is_ground" | "get_global" => 1,
            "report_check_issue" | "change_mutable_default" | "vconnT" => {
                if name == "report_check_issue" { 4 } else if name == "vconnT" { 0 } else { 3 }
            }
            _ => 0,
        }
    }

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
                        // 结果形式**跟随当前注册的签名**：
                        // - 裸上下文（`Cxt::new`）注册的是旧契约 `String → String`；
                        // - prelude 装载在 `bool.typort` 之后重注册成 `String → Boolean`
                        //   （见 `Cxt::register_str_eq_bool`），HDL prelude 要拿它 match。
                        // 两种情形下 impl 与签名一致：Boolean 已定义就返回构造子值，
                        // 否则返回字符串字面量。
                        let key = if a == b { "Boolean.true" } else { "Boolean.false" };
                        Some(match decl.get(key) {
                            Some(e) => e.val.clone(),
                            None => Some(Val::LiteralIntro(empty_span(
                                if a == b { "true".to_string() } else { "false".to_string() },
                            ))).unwrap(),
                        })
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
                    return Some(Val::U(0));
                }
                let line = format!("{}|{}|{}|{}", code, module, signal, message);
                let mut map = self.mutable_map.borrow_mut();
                if let Some(Val::LiteralIntro(s)) = map.get_mut("CheckIssues") {
                    // 原地查重与追加：不再每次全串 clone + format! 重建（O(N^2) 拷贝）。
                    if !s.data.split('\n').any(|l| l == line) {
                        if !s.data.is_empty() {
                            s.data.push('\n');
                        }
                        s.data.push_str(&line);
                    }
                } else {
                    map.insert("CheckIssues".into(), Val::LiteralIntro(empty_span(line)));
                }
                Some(Val::U(0))
            }
            "string_to_global_type" => {
                if args.is_empty() {
                    return None;
                }
                match lit(&args[0]) {
                    // 登记名给登记**类型**（类型即值）；未登记名返回以其自身
                    // 名字的卡住 Decl——动态类型的逃逸舱口（L06 同款），后续
                    // unify 里按宽松臂处理
                    // 登记名给**它的值**（对 enum/type 声明来说，「值」就是那个类型本身）：
                    // 在空环境里求值 `Decl(name)`。给 `e.ty`（该声明的类型）会让
                    // `create_global "WhenStack" whenStackEmpty` 的第二参数类型算成 `Type 0`，
                    // 与实参的 `WhenStack` 判不等 ⇒ `can not unify Type 0 == WhenStack`。
                    // 已登记名 ⇒ 求值 `Decl(name)` 拿到**它的值**（enum/type 的值就是那个类型）；
                    // 未登记名 ⇒ 卡住 `Val::Decl` 逃逸舱口（`eval` 对缺失全局会 panic，必须先查表）。
                    Some(a) => match decl.get(a.as_str()) {
                        Some(_) => Some(self.eval(decl, &List::new(), &Tm::Decl(SmolStr::new(a)))),
                        None => Some(Val::Decl(SmolStr::new(a), List::new())),
                    },
                    None => None,
                }
            }
            // Nat 基元（succ 链口径；与 L13 的 `nat_to_dec`/`width_range`/`nat_is_ground` 同位）。
            // 只补**本层没有同名 def** 的三个名字：算术族沿用 prelude 的递归 def，
            // 因为本层无原生 `Val::Nat`，换基元会改变卡住 match 的形状、破坏既有证明。
            // 组合环检测（hdl-check-graph）：把报告逐条追加进 CheckIssues 通道。
            "check_comb_cycles" => {
                if args.len() < 2 {
                    return None;
                }
                let get = |i: usize| args.get(i).and_then(|v| lit(v)).unwrap_or_default();
                let (module, blob) = (get(0), get(1));
                if module.is_empty() || blob.is_empty() {
                    return Some(Val::U(0));
                }
                for (code, m, sig, msg) in comb_cycles::comb_cycle_reports(&module, &blob) {
                    let line = format!("{}|{}|{}|{}", code, m, sig, msg);
                    let mut map = self.mutable_map.borrow_mut();
                    if let Some(Val::LiteralIntro(s)) = map.get_mut("CheckIssues") {
                        s.data.push('\n');
                        s.data.push_str(&line);
                    } else {
                        map.insert("CheckIssues".into(), Val::LiteralIntro(empty_span(line)));
                    }
                }
                Some(Val::U(0))
            }
            // Verilog-compat 命名端口连接（L13 `register_vconn_builtin` 的 Rust prim）
            "vconnT" => Self::vconn_builtin(self, decl, args),
            "nat_to_dec" => {
                let n = self.count_nat_forced(decl, args.first()?);
                Some(Val::LiteralIntro(empty_span(n.to_string())))
            }
            "width_range" => {
                let w = self.count_nat_forced(decl, args.first()?);
                let s = if w <= 1 { String::new() } else { format!("[{}:0] ", w - 1) };
                Some(Val::LiteralIntro(empty_span(s)))
            }
            "nat_is_ground" => {
                let ground = self.nat_is_ground(decl, args.first()?);
                let key = if ground { "Boolean.true" } else { "Boolean.false" };
                Some(match decl.get(key) {
                    Some(e) => e.val.clone(),
                    None => Val::Decl(SmolStr::new(key), List::new()),
                })
            }
            "create_global" => {
                if args.len() < 2 {
                    return None;
                }
                match lit(&args[0]) {
                    Some(a) => {
                        self.mutable_map.borrow_mut().insert(SmolStr::new(a), args[1].clone());
                        Some(Val::U(0))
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
                        Some(Val::U(0))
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
                        Some(Val::U(0))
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
                        std::fs::write(&path, &content).ok().map(|()| Val::U(0))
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
                            .map(|()| Val::U(0))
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
                    Some(path) => std::fs::remove_file(&path).ok().map(|()| Val::U(0)),
                    None => None,
                }
            }
            _ => None,
        }
    }

    /// 方案 A 的「不 force」解应用：trait meta 的 `Solved` 里存的是创建处 open val，
    /// 用 (创建处 Lvl → spine 下标) 模板 + 出现处 spine 做**一次性** level 替换。
    /// 返回 None = 无模板（普通 Solved 闭 λ 或未解），调用方走 `v_app_sp`。
    ///
    /// 这里不能用 `Subst`/`frcs`：它的 lookup 对「解值提到任一被解 level」会再包
    /// VSub 递归替换；而 spine 值里含该 level 的刚性（Spine 常见：调用点同层）会
    /// 无限递归。β 语义本来就是「一次同时代入」，所以手写 subst_lvls_once。
    fn trait_template_apply(&self, decl: &Decls, m: MetaVar, t_solved: &Val, sp: &Spine) -> Option<Val> {
        let tpl = self.trait_meta.get(m.0 as usize)?.as_ref()?.template.as_ref()?;
        let mut vs: Vec<Val> = sp.iter().map(|(v, _)| v.clone()).collect();
        vs.reverse(); // spine 头=最后应用；invert 的下标 0 = tail（最外层 λ）
        let mut map: FxHashMap<u32, Val> = FxHashMap::default();
        for (lvl, idx) in tpl.iter() {
            map.insert(lvl.0, vs.get(*idx)?.clone());
        }
        Some(self.force(decl, self.subst_lvls_once(decl, &map, t_solved.clone())))
    }

    fn subst_sp_once(&self, decl: &Decls, map: &FxHashMap<u32, Val>, sp: &Spine) -> Spine {
        sp.map(|(u, i)| (self.subst_lvls_once(decl, map, u.clone()), *i))
    }

    fn subst_env_once(&self, decl: &Decls, map: &FxHashMap<u32, Val>, env: &Env) -> Env {
        env.map(|u| self.subst_lvls_once(decl, map, u.clone()))
    }

    /// 一次性（simultaneous）level 替换：把 `v` 的 free `Rigid(lvl)` 换成 map[lvl]，
    /// **不**再改写被换入的值（β 代入语义；区别于 Subst/frcs 的递归重写）。
    /// 闭包只替 env；Match 的 scrutinee/pending 替，分支 Tm 保持。
    fn subst_lvls_once(&self, decl: &Decls, map: &FxHashMap<u32, Val>, v: Val) -> Val {
        match v {
            Val::Flex(m, sp) => Val::Flex(m, self.subst_sp_once(decl, map, &sp)),
            Val::Rigid(x, sp) => match map.get(&x.0) {
                Some(hit) => {
                    let mut head = hit.clone();
                    let args: Vec<(Val, Icit)> = sp.iter().cloned().collect();
                    for (u, i) in args.into_iter().rev() {
                        let u = self.subst_lvls_once(decl, map, u);
                        head = self.v_app(decl, head, u, i);
                    }
                    head
                }
                None => Val::Rigid(x, self.subst_sp_once(decl, map, &sp)),
            },
            Val::Decl(n, sp) => Val::Decl(n, self.subst_sp_once(decl, map, &sp)),
            Val::Prim(n, sp) => Val::Prim(n, self.subst_sp_once(decl, map, &sp)),
            Val::Obj(o, n, sp) => Val::Obj(
                Rc::new(self.subst_lvls_once(decl, map, (*o).clone())),
                n,
                self.subst_sp_once(decl, map, &sp),
            ),
            Val::Lam(x, i, cl) => Val::Lam(x, i, Closure(self.subst_env_once(decl, map, &cl.0), cl.1)),
            Val::Pi(x, i, a, cl) => Val::Pi(
                x,
                i,
                Rc::new(self.subst_lvls_once(decl, map, (*a).clone())),
                Closure(self.subst_env_once(decl, map, &cl.0), cl.1),
            ),
            Val::U(x) => Val::U(x),
            Val::LiteralType => Val::LiteralType,
            Val::LiteralIntro(x) => Val::LiteralIntro(x),
            Val::Sum(name, params, cases) => Val::Sum(
                name,
                Rc::new(
                    params
                        .iter()
                        .map(|(n, vv, t, i)| {
                            (
                                n.clone(),
                                Rc::new(self.subst_lvls_once(decl, map, (**vv).clone())),
                                Rc::new(self.subst_lvls_once(decl, map, (**t).clone())),
                                *i,
                            )
                        })
                        .collect::<Vec<_>>(),
                ),
                cases,
            ),
            Val::SumCase { typ, case_name, datas } => Val::SumCase {
                typ: Rc::new(self.subst_lvls_once(decl, map, (*typ).clone())),
                case_name,
                datas: Rc::new(
                    datas
                        .iter()
                        .map(|(n, vv, i)| (n.clone(), Rc::new(self.subst_lvls_once(decl, map, (**vv).clone())), *i))
                        .collect::<Vec<_>>(),
                ),
            },
            Val::Match(s, env, cases, pending) => Val::Match(
                Rc::new(self.subst_lvls_once(decl, map, (*s).clone())),
                self.subst_env_once(decl, map, &env),
                cases,
                pending
                    .into_iter()
                    .map(|(u, i)| (self.subst_lvls_once(decl, map, u), i))
                    .collect(),
            ),
            Val::VSub(v2, sub) => Val::VSub(
                Rc::new(self.subst_lvls_once(decl, map, (*v2).clone())),
                sub,
            ),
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
            Val::Decl(name, sp) => {
                let sp = sp.prepend((u, i));
                // 参考版 v_app 在应用点就执行已满足元数的 prim；L13a 旧实现
                // 要等 force。副作用 prim（change_mutable / create_global /
                // 文件 IO）因此会悬在 lazy let 里：HDL class create 的
                // `let _ = change_mutable(...)` 永不执行，get_global 卡住，
                // 打印出未归约定义体。这里对齐参考版：每次应用后直接尝试
                // prim_reduce；参数不足时 prim_reduce 返回 None，仍保持卡住。
                if decl.get(&name).and_then(|e| e.prim.as_ref()).is_some()
                    && sp.len() >= Self::prim_min_arity(name.as_str())
                {
                    let mut args: Vec<Val> = sp.iter().map(|(v, _)| v.clone()).collect();
                    args.reverse();
                    if let Some(v) = self.prim_reduce(decl, name.as_str(), &args) {
                        return v;
                    }
                }
                Val::Decl(name, sp)
            }
            Val::Obj(v, name, sp) => Val::Obj(v, name, sp.prepend((u, i))),
            Val::Prim(name, sp) => {
                let sp = sp.prepend((u, i));
                if sp.len() >= Self::prim_min_arity(name.as_str()) {
                    let mut args: Vec<Val> = sp.iter().map(|(v, _)| v.clone()).collect();
                    args.reverse();
                    if let Some(v) = self.prim_reduce(decl, name.as_str(), &args) {
                        return v;
                    }
                }
                Val::Prim(name, sp)
            }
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
                None => panic!("unbound de Bruijn index {x:?} (env len {})", env.iter().count()),
            },
            Tm::Decl(name) => {
                // 0 参 effectful def 的 def-replay：每次 lookup 在调用点重新求值
                // body（空 env），而不是返回声明期缓存。body 存在 Infer 的旁表里，
                // 所以即使 `decl` 是 simpl 表（quote/unify 路径）也能重放。
                if let Some(body) = self.def_replay_body.get(name) {
                    return self.eval(decl, &List::new(), body);
                }
                match decl.get(name) {
                    Some(e) if e.prim.is_some() => Val::Decl(name.clone(), List::new()),
                    Some(e) => e.val.clone(),
                    None => panic!("unbound global {name}"),
                }
            }
            Tm::Obj(tm, name) => {
                let v = self.eval(decl, env, tm);
                match project(&v, name) {
                    Some(p) => p,
                    None => Val::Obj(Rc::new(v), vspan(name.clone()), List::new()),
                }
            }
            Tm::App(t, u, i) => {
                // 求值序：先函数、后实参（与 L13 reference eval App 的
                // Frame::EvalArg 顺序一致）。旧实现先 eval 实参再 eval 函数，
                // 嵌套应用 `f a b` 会从右到左触发副作用/prim（端口、wire、
                // 全局变更的登记顺序与 L13 相反，Verilog 输出虽合法但顺序
                // 漂移；副作用出现在无用/错误顺序时更难推理）。
                let f_val = self.eval(decl, env, t);
                let u_val = self.eval(decl, env, u);
                self.v_app(decl, f_val, u_val, *i)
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
            Tm::U(x) => Val::U(*x),
            Tm::Meta(m) => self.v_meta(*m),
            Tm::AppPruning(t, pr) => {
                if let Tm::Meta(m) = &**t {
                    let has_tpl = self.trait_meta.get(m.0 as usize)
                        .and_then(|x| x.as_ref()).and_then(|i| i.template.as_ref()).is_some();
                    if has_tpl {
                        // 出现点的 spine：用 v_app_pruning 在空 spine 的 Flex 上收集，
                        // 与 v_app_pruning 的 Some 槽选取、顺序同口径。
                        if let Val::Flex(m2, sp) =
                            self.v_app_pruning(decl, env, Val::Flex(*m, List::new()), pr)
                        {
                            if m2 == *m {
                                if let Some(v) = self.trait_template_apply(decl, *m, &self.v_meta(*m), &sp) {
                                    return v;
                                }
                            }
                        }
                    }
                }
                self.v_app_pruning(decl, env, self.eval(decl, env, t), pr)
            }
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
                    // 名单在项层就是 `Vec<Span<SmolStr>>`，直接共享克隆。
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
            let w = std::mem::replace(&mut frame.pending[frame.idx], Val::U(0));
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
            Val::U(x) => Tm::U(x),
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
                let tm_cases: Vec<(PatternDetail, Tm)> = cases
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
                // 注（2026-12-08）：`Tm::Call`/`Val::Call` 已整章移除（本章从不构造
                // 它们，是 L13 的显示外衣；留着只是死代码）。见 README §3。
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

    /// 声明期「检查」不是程序求值（2026-12-24, docs/l13-dangling-typed-struct.md）：
    /// 检查期间为了算值而对全局存储的写入是检查器的**临时状态**，检查结束必须丢弃。
    /// 否则参数按 rigid 绑定的 def 体检查会把「带创建处刚性变量的开放值」写进设计
    /// 状态全局（实测：`registerModuleTree` 的体检查把 `headModuleDef(t.data)` 的
    /// 卡住投影写进了 `ModuleRegistry`），后续按 0 层 quote 打印设计记录时触发
    /// `lvl2ix`；也会让后续读者拿到错值。检查期的求值只是类型检查的中间手段，不是
    /// 程序执行——运行时 effect 只在 `create` / def 被真正应用（含 def-replay）时发生。
    ///
    /// 保留的只有检查器的**输出/历史通道**（[`Self::CHECK_KEEP_GLOBALS`]）：
    /// - `CheckIssues`：已报告的行（LSP 按 decl 排水，声明期 HDL 告警的通道）；
    /// - `ModuleSigs`：HDL042 的跨轮签名历史（首个 ground 轮记录、后续轮比对）；
    ///   丢掉它会让 `08-control-flow` 的 forUnroll/forNested 碰撞告警与 Reference
    ///   引擎分叉（Reference 同样报，且位于 module 输出之前）。
    /// 两者只被检查器读写、不进设计记录，故保留不违反「全局只存设计状态」的纪律。
    /// 新增同类通道必须加进该表；设计状态全局（ModuleTree / ModuleRegistry /
    /// BlackBox* / WhenStack / HdlLoopIdx / FsmCtx / CombCtx / CompatCD 等）**不得**
    /// 经检查期写入持久化。
    const CHECK_KEEP_GLOBALS: [&'static str; 2] = ["CheckIssues", "ModuleSigs"];

    pub(crate) fn check_globals_snapshot(&self) -> rustc_hash::FxHashMap<SmolStr, Val> {
        self.mutable_map.borrow().clone()
    }

    pub(crate) fn check_globals_restore(&self, snap: rustc_hash::FxHashMap<SmolStr, Val>) {
        let keep: Vec<(SmolStr, Option<Val>)> = Self::CHECK_KEEP_GLOBALS
            .iter()
            .map(|k| (SmolStr::new(*k), self.mutable_map.borrow().get(*k).cloned()))
            .collect();
        let mut map = self.mutable_map.borrow_mut();
        *map = snap;
        for (k, v) in keep {
            match v {
                Some(v) => {
                    map.insert(k, v);
                }
                None => {
                    map.remove(&k);
                }
            }
        }
    }

    fn close_val(&self, decl: &Decls, cxt: &Cxt, t: Val) -> Closure {
        Closure(cxt.env.clone(), Rc::new(self.quote(decl, cxt.lvl + 1, t)))
    }

    fn unify_catch(&mut self, decl: &Decls, cxt: &Cxt, t: Val, t_prime: Val) -> Result<(), Error> {
        self.unify_fuel.set(unify_fuel_budget());
        *self.trait_error_span.borrow_mut() = None;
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
                // 假差异（adder_proof 的 `double (pow2 _l)` vs 展开体就是这么来的），
                // 会把人引去查不存在的归约缺口。充值后两侧按同样预算归约，文案可信。
                self.unify_fuel.set(unify_fuel_budget());
                let diff = if std::env::var_os("L13A_VAL_DIFF").is_some() {
                    match val_diff_desc(&t, &t_prime, "root", 0) {
                        Some(d) => format!(" [diff: {d}]"),
                        None => String::new(),
                    }
                } else {
                    String::new()
                };
                Error::new(format!(
                    "can't unify{} {} == {}{}",
                    fuel_note,
                    pretty_tm(0, cxt.names(), &self.quote(decl, cxt.lvl, t)),
                    pretty_tm(0, cxt.names(), &self.quote(decl, cxt.lvl, t_prime)),
                    diff,
                ))
                .with_span_if_none(self.take_trait_error_span())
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
            Val::Lam(_, _, cl) => {
                stack.extend(cl.0.iter());
            }
            Val::Pi(_, _, a, cl) => {
                stack.push(a);
                stack.extend(cl.0.iter());
            }
            Val::U(_) | Val::LiteralType | Val::LiteralIntro(_) => {}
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
/// 值里是否出现 `Decl(本名, …)`（直接自引用）；`Closure` 的 **Tm 体**也扫。
/// 深度上限防病态大值遍历；超过上限按「可能自引用」处理（保守：冻结）。
pub(crate) fn self_ref_decl(v: &Val, name: &str, depth: u32) -> bool {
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
fn val_kind(v: &Val) -> &'static str {
    match v {
        Val::Flex(..) => "Flex",
        Val::Rigid(..) => "Rigid",
        Val::Decl(..) => "Decl",
        Val::Obj(..) => "Obj",
        Val::Lam(..) => "Lam",
        Val::Pi(..) => "Pi",
        Val::U(..) => "U",
        Val::LiteralType => "LiteralType",
        Val::LiteralIntro(..) => "LiteralIntro",
        Val::Prim(..) => "Prim",
        Val::Sum(..) => "Sum",
        Val::SumCase { .. } => "SumCase",
        Val::Match(..) => "Match",
        Val::VSub(..) => "VSub",
    }
}

/// 结构差异定位（诊断用）：两侧 pretty 相同但 unify 失败时，找出第一个不同的节点。
fn val_diff_desc(a: &Val, b: &Val, path: &str, depth: u32) -> Option<String> {
    if depth > 40 {
        return None;
    }
    match (a, b) {
        (Val::Flex(m1, _), Val::Flex(m2, _)) => {
            if m1.0 != m2.0 { Some(format!("{path}: Flex {} vs {}", m1.0, m2.0)) } else { None }
        }
        (Val::Rigid(l1, _), Val::Rigid(l2, _)) => {
            if l1.0 != l2.0 { Some(format!("{path}: Rigid {} vs {}", l1.0, l2.0)) } else { None }
        }
        (Val::Decl(n1, s1), Val::Decl(n2, s2)) => {
            if n1 != n2 {
                return Some(format!("{path}: Decl {} vs {}", n1, n2));
            }
            for (i, ((v1, _), (v2, _))) in s1.iter().zip(s2.iter()).enumerate() {
                if let Some(d) = val_diff_desc(v1, v2, &format!("{path}.spine[{i}]"), depth + 1) { return Some(d); }
            }
            if s1.iter().count() != s2.iter().count() { Some(format!("{path}: Decl {} spine len {} vs {}", n1, s1.iter().count(), s2.iter().count())) } else { None }
        }
        (Val::Sum(n1, p1, _), Val::Sum(n2, p2, _)) => {
            if n1.data != n2.data { return Some(format!("{path}: Sum {} vs {}", n1.data, n2.data)); }
            for (i, ((nm1, v1, t1, _), (nm2, v2, t2, _))) in p1.iter().zip(p2.iter()).enumerate() {
                if let Some(d) = val_diff_desc(v1, v2, &format!("{path}.[{i}].val"), depth + 1) { return Some(d); }
                if let Some(d) = val_diff_desc(t1, t2, &format!("{path}.{}[{}].ty", nm1.data, i), depth + 1) { return Some(d); }
            }
            if p1.len() != p2.len() { Some(format!("{path}: Sum {} param count {} vs {}", n1.data, p1.len(), p2.len())) } else { None }
        }
        (Val::SumCase { case_name: c1, datas: d1, .. }, Val::SumCase { case_name: c2, datas: d2, .. }) => {
            if c1.data != c2.data { return Some(format!("{path}: SumCase {} vs {}", c1.data, c2.data)); }
            for (i, ((nm1, v1, _), (nm2, v2, _))) in d1.iter().zip(d2.iter()).enumerate() {
                if let Some(d) = val_diff_desc(v1, v2, &format!("{path}.{}[{}]", nm1.data, i), depth + 1) { return Some(d); }
            }
            if d1.len() != d2.len() { Some(format!("{path}: SumCase {} field count {} vs {}", c1.data, d1.len(), d2.len())) } else { None }
        }
        (Val::U(u1), Val::U(u2)) => if u1 == u2 { None } else { Some(format!("{path}: U {} vs {}", u1, u2)) },
        (Val::LiteralIntro(x1), Val::LiteralIntro(x2)) => {
            if x1.data == x2.data { None } else { Some(format!("{path}: Lit {:?} vs {:?}", x1.data, x2.data)) }
        }
        (Val::Pi(_, i1, a1, _), Val::Pi(_, i2, a2, _)) => {
            if i1 != i2 { return Some(format!("{path}: Pi icit {:?} vs {:?}", i1, i2)); }
            val_diff_desc(a1, a2, &format!("{path}.dom"), depth + 1)
        }
        (Val::Lam(_, i1, _), Val::Lam(_, i2, _)) => {
            if i1 != i2 { Some(format!("{path}: Lam icit {:?} vs {:?}", i1, i2)) } else { None }
        }
        (Val::Obj(o1, f1, s1), Val::Obj(o2, f2, s2)) => {
            if f1.data != f2.data { return Some(format!("{path}: Obj {} vs {}", f1.data, f2.data)); }
            if let Some(d) = val_diff_desc(o1, o2, &format!("{path}.recv"), depth + 1) { return Some(d); }
            for (i, ((v1, _), (v2, _))) in s1.iter().zip(s2.iter()).enumerate() {
                if let Some(d) = val_diff_desc(v1, v2, &format!("{path}.spine[{i}]"), depth + 1) { return Some(d); }
            }
            None
        }
        (Val::Match(s1, _, c1, _), Val::Match(s2, _, c2, _)) => {
            if let Some(d) = val_diff_desc(s1, s2, &format!("{path}.match.scrut"), depth + 1) { return Some(d); }
            if c1.len() != c2.len() { return Some(format!("{path}: Match cases {} vs {}", c1.len(), c2.len())); }
            None
        }
        (Val::Prim(n1, s1), Val::Prim(n2, s2)) => {
            if n1 != n2 { return Some(format!("{path}: Prim {} vs {}", n1, n2)); }
            for (i, ((v1, _), (v2, _))) in s1.iter().zip(s2.iter()).enumerate() {
                if let Some(d) = val_diff_desc(v1, v2, &format!("{path}.spine[{i}]"), depth + 1) { return Some(d); }
            }
            None
        }
        (Val::VSub(v1, _), _) => val_diff_desc(v1, b, path, depth + 1),
        (_, Val::VSub(v2, _)) => val_diff_desc(a, v2, path, depth + 1),
        _ => Some(format!("{path}: kind {} vs {}", val_kind(a), val_kind(b))),
    }
}
fn simpl_decl(decl: &Decls) -> Decls {
    let map = decl
        .iter()
        .map(|(k, e)| {
            let keep_val = matches!(e.val, Val::Sum(..))
                || is_ctor_like(&e.val)
                || matches!(e.val, Val::SumCase { .. } | Val::LiteralIntro(_) | Val::LiteralType)
                || !e.is_self_ref(k.as_str());
            let need_freeze = !keep_val
                && !(matches!(&e.val, Val::Decl(n2, s2) if n2.as_str() == k.as_str() && s2.is_empty()));
            if !need_freeze && e.prim.is_none() && e.eta.is_none() && e.prim_names.is_none() {
                return (k.clone(), Rc::clone(e));
            }
            let val = if need_freeze { Val::Decl(k.clone(), List::new()) } else { e.val.clone() };
            let self_ref_cell = std::cell::OnceCell::new();
            let _ = self_ref_cell.set(need_freeze);
            (k.clone(), Rc::new(DeclEntry { prim: None, eta: None, prim_names: None, self_ref: self_ref_cell, ty: e.ty.clone(), val }))
        })
        .collect();
    Decls {
        map,
        ver: decl.ver,
    }
}

impl Infer {
    /// [`simpl_decl`] 的缓存版：同代数（同实例）的表只构建一次，缓存跨 `Infer` 克隆共享。
    fn simpl_decl_cached(&self, decl: &Decls) -> Rc<Decls> {
        if let Some(cached) = self.simpl_cache.borrow().get(&decl.ver) {
            return Rc::clone(cached);
        }
        let built = Rc::new(simpl_decl(decl));
        let mut cache = self.simpl_cache.borrow_mut();
        if cache.len() >= 8 {
            // 只保留最新几个代数：ver 单调递增，淘汰最小 ver 的旧表
            if let Some(min_ver) = cache.keys().min().copied() {
                cache.remove(&min_ver);
            }
        }
        cache.insert(decl.ver, Rc::clone(&built));
        drop(cache);
        built
    }
}

/// 文件 IO builtin 的固定文件名串行锁（L06 同款：Windows 并行测试线程
/// 的句柄竞争会让删除报 os error 5）。
pub static FILE_IO_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// 逐 decl 调试打印开关（`L12_DEBUG=1`）：**一次读取**——逐次 `env::var_os`
/// 会锁进程环境（Windows 上 ~µs/次），而这里每条声明都要判一次。
static L12_DEBUG_ON: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("L12_DEBUG").is_some());

pub fn run(input: &str, path_id: u32) -> Result<String, Error> {
    let mut infer = Infer::new();
    infer.source_path_id = Some(path_id);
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
        if *L12_DEBUG_ON {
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

// ── LSP 引擎侧入口（观察面；docs/l07-lsp-port-2026-11-21.md，L07 平移继承）──────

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
    let pre = preprocess(input);
    let (parsed, _exports, expansions) =
        parser::parser_with_macros_full(&pre, path_id, &Default::default());
    let ast = match parsed {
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
    infer.macro_invocation_spans = expansions
        .iter()
        .map(|e| (e.start_offset, e.end_offset))
        .collect();
    infer.lsp_collect = true;
    infer.source_path_id = Some(path_id);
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
    let pre = preprocess(input);
    let (parsed, _exports, expansions) =
        parser::parser_with_macros_full(&pre, path_id, &Default::default());
    let ast = parsed.map_err(|(msg, span)| match span {
        Some(s) => Error::at(msg, s),
        None => Error::new(msg),
    })?;
    let mut infer = Infer::new();
    infer.macro_invocation_spans = expansions
        .iter()
        .map(|e| (e.start_offset, e.end_offset))
        .collect();
    infer.lsp_collect = collect;
    infer.source_path_id = Some(path_id);
    infer.set_surface_query(q);
    let mut cxt = Cxt::new(&infer);
    let mut ret = String::new();
    for (idx, d) in ast.into_iter().enumerate() {
        let println_span = match &d {
            parser::syntax::Decl::Println(r) => Some(surface::raw_span(r)),
            _ => None,
        };
        if *L12_DEBUG_ON {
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
def Eq[A : Type 0](x: A, y: A): Type 1 = (P : A -> Type 0) -> P x -> P y
def refl[A : Type 0, x: A]: Eq[A] x x = _ => px => px
def the(A : Type 0)(x: A): A = x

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

def demo_path = "l12_builtin_demo.txt"
def demo_write : Type 0 = file_write_all_text demo_path "hello file"
def demo_append : Type 0 = file_append_all_text demo_path "!"
def read_back : String = file_read_all_text demo_path
println read_back

def exists1 : String = file_exists demo_path
println exists1

def demo_delete : Type 0 = file_delete demo_path
def exists2 : String = file_exists demo_path
println exists2

def st : Type 0 = string_to_global_type "String"
println st

def st_nat : Type 0 = string_to_global_type "Nat"
println st_nat

def store1 : Type 0 = create_global "greeting" "hi"
def upd1 : Type 0 = change_mutable "greeting" (s => string_concat s "!")
def g1 : String = get_global "greeting"
println g1

def g2 : String = get_global_default "greeting" "fallback"
println g2

def g3 : String = get_global_default "missing_name" "fallback"
println g3

def upd2 : Type 0 = change_mutable_default "greeting" (s => string_concat s "?") "x"
def g4 : String = get_global "greeting"
println g4

def rep1 : Type 0 = report_check_issue "E1" "demo_mod" "sig" "message"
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
            Tm::Var(_) | Tm::U(_) | Tm::Meta(_) | Tm::LiteralType | Tm::LiteralIntro(_)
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
    // 行首（仅空白前缀）标记：识别 L13a 专属的终止性信任注释指令
    // `//#[trusted]`（转成 `  #[trusted]`，字节偏移不变；L13 只当普通注释）。
    let mut line_only_ws = true;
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
                line_only_ws = false;
                out.push(c);
            }
            '/' if chars.peek() == Some(&'/') => {
                chars.next();
                out.push_str("  ");
                let trusted = if line_only_ws {
                    let mut probe = chars.clone();
                    let prefix: String = probe.by_ref().take(10).collect();
                    prefix == "#[trusted]"
                } else {
                    false
                };
                if trusted {
                    for _ in 0..10 {
                        if let Some(ch) = chars.next() {
                            out.push(ch);
                        }
                    }
                }
                // 行注释:换行前的内容替换为等字节空白(保留换行符)
                for rc in chars.by_ref() {
                    if rc == '\n' {
                        out.push('\n');
                        line_only_ws = true;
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
            _ => {
                if c == '\n' {
                    line_only_ws = true;
                } else if c != ' ' && c != '\t' && c != '\r' {
                    line_only_ws = false;
                }
                out.push(c);
            }
        }
    }
    out
}

use pattern_match::Compiler;

use parser::syntax::Icit;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod lsp_tests;
#[cfg(test)]
mod termination_tests;


/// **向下 shift**（`amount` 个 binder 被去掉）：任何引用了被去掉 binder 的变元
/// 都返回 `None`——调用方据此**诚实报错**，而不是 panic 或静默错位。
///
/// 用途：未注解 class 字段的类型在 `a_cxt` 层级（params → bn → 字段…）求出，
/// 但结构体字段类型要在**只绑 params** 的层级使用；层级差 = 多出的 binder 数。

fn shift_down_tm(t: Tm, amount: u32, depth: u32) -> Option<Tm> {
    match t {
        Tm::Var(Ix(i)) => {
            if i < depth {
                Some(Tm::Var(Ix(i)))
            } else if i >= depth + amount {
                Some(Tm::Var(Ix(i - amount)))
            } else {
                None
            }
        }
        Tm::Decl(n) => Some(Tm::Decl(n)),
        Tm::U(x) => Some(Tm::U(x)),
        Tm::Meta(m) => Some(Tm::Meta(m)),
        Tm::LiteralType => Some(Tm::LiteralType),
        Tm::LiteralIntro(x) => Some(Tm::LiteralIntro(x)),
        Tm::Prim(name) => Some(Tm::Prim(name)),
        Tm::Obj(h, n) => shift_down_tm(*h, amount, depth).map(|h| Tm::Obj(Box::new(h), n)),
        Tm::App(f, a, i) => shift_down_tm(*f, amount, depth)
            .and_then(|f| shift_down_tm(*a, amount, depth).map(|a| Tm::App(Box::new(f), Box::new(a), i))),
        Tm::AppPruning(h, pr) => shift_down_tm(*h, amount, depth)
            .map(|h| Tm::AppPruning(Box::new(h), pr)),
        Tm::Lam(x, i, b) => shift_down_tm((*b).clone(), amount, depth + 1).map(|b| Tm::Lam(x, i, Rc::new(b))),
        Tm::Pi(x, i, a, b) => shift_down_tm((*a).clone(), amount, depth)
            .and_then(|a| shift_down_tm((*b).clone(), amount, depth + 1)
                .map(|b| Tm::Pi(x, i, Rc::new(a), Rc::new(b)))),
        _ => Some(t),
    }
}

fn shift_tm(t: Tm, amount: u32, depth: u32) -> Tm {
    match t {
        Tm::Var(Ix(i)) => Tm::Var(Ix(if i >= depth { i + amount } else { i })),
        Tm::Decl(n) => Tm::Decl(n),
        Tm::U(x) => Tm::U(x),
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


/// 按模式形状反查同名 def（旧 L12 的 Call 显示外衣辅助；当前仅保留 API）。
#[allow(dead_code)]
fn lookup_function_by_cases(decl: &Decls, cases: &[(PatternDetail, Tm)]) -> Option<String> {
    for (name, e) in decl.iter() {
        let body = match &e.val {
            Val::Lam(_, _, cl) => cl.1.clone(),
            _ => continue,
        };
        if let Tm::Match(_, inner) = &*body {
            if inner.len() == cases.len()
                && inner
                    .iter()
                    .zip(cases.iter())
                    .all(|((p1, _), (p2, _))| p1 == p2)
            {
                return Some(name.to_string());
            }
        }
    }
    None
}
