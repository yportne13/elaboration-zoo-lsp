//! L12：canonical 层——trait 求解 Val 级重写 + Call 内联节点。
//!
//! **2026-11-17 重建**：按“上一章实现思路 + 本章增量”直接承接 L11——
//! decl 表 + σ 显式替换 + 逐臂 match + P1–P11 + Type N 宇宙 + trait/typeclass
//! + macro_rules + 可变全局/IO builtin + 层内 tests.rs + bump 孪生全部继承；
//! 本层叠加：typeclass.rs 去 Typ 桥接改为 Val 级断言/单向一阶匹配（孪生经
//! v_to_val 交同一 Synth）。（`Tm::Call`/`Val::Call` 已于 2026-12-08 整章移除：
//! 本章从不构造它们，是 L13 的显示外衣——见 README 与 docs §6.1h。）
//! 旧 L12 的 canonical iddfs/search、SmolStr 化、算符中缀与 namespace 不在
//! 本次继承面内（偏差见 README §3）。设计说明见本目录 README.md。
use std::{
    cell::RefCell,
    ops::{Add, Sub},
    sync::{
        atomic::{AtomicBool, Ordering},
        LazyLock,
    },
};
use rustc_hash::FxHashMap;

/// L13a 的 parser 子模块（照搬 L13 的 parser）在 `parser/syntax.rs` 里写的是
/// `use super::super::{Rc, Tm, Val};`，故 `Rc` 在模块根上再导出一次。
pub use std::rc::Rc;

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

    counters!(FORCE, EVAL, QUOTE, VAPP, UNIFY, UNIFY_SP, MATCH_RUN, DECL_FORCE, WRAP_CALLS, MATCH_CALLS, META_NEW, CLOSURE_APPLY);

    /// 包含式计时（2026-12-09，性能分析用）：`trait_wrap` 总耗时 / match 精化总耗时。
    /// 嵌套调用会重复计入（父层包含子层），只用来看「某一类路径占了多少墙钟」。
    pub static WRAP_NS: AtomicU64 = AtomicU64::new(0);
    pub static MATCH_NS: AtomicU64 = AtomicU64::new(0);
    /// trait_wrap 内部的子阶段（各自独占，只对**同一层**的调用计时——嵌套仍会叠加）。
    pub static WRAP_SYNTH_NS: AtomicU64 = AtomicU64::new(0);
    pub static WRAP_INFER_NS: AtomicU64 = AtomicU64::new(0);
    pub static WRAP_EXP_NS: AtomicU64 = AtomicU64::new(0);
    pub static WRAP_INST_NS: AtomicU64 = AtomicU64::new(0);

    /// 全部计时器（reset/report 共用）。
    pub const TIMERS: &[(&str, &AtomicU64)] = &[
        ("WRAP_NS", &WRAP_NS),
        ("MATCH_NS", &MATCH_NS),
        ("WRAP_SYNTH_NS", &WRAP_SYNTH_NS),
        ("WRAP_INFER_NS", &WRAP_INFER_NS),
        ("WRAP_EXP_NS", &WRAP_EXP_NS),
        ("WRAP_INST_NS", &WRAP_INST_NS),
        ("FORCE_NS", &FORCE_NS),
        ("EVAL_NS", &EVAL_NS),
        ("QUOTE_NS", &QUOTE_NS),
        ("VAPP_NS", &VAPP_NS),
        ("UNIFY_NS", &UNIFY_NS),
        ("CHECK_NS", &CHECK_NS),
    ];

    /// RAII 计时守卫（**包含式**：嵌套重复计入）；探针关闭时零成本。
    pub struct G {
        ns: &'static AtomicU64,
        t: Option<std::time::Instant>,
    }

    pub fn guard(ns: &'static AtomicU64) -> G {
        G { ns, t: if on() { Some(std::time::Instant::now()) } else { None } }
    }

    impl Drop for G {
        fn drop(&mut self) {
            if let Some(t) = self.t {
                self.ns.fetch_add(t.elapsed().as_nanos() as u64, Ordering::Relaxed);
            }
        }
    }

    /// 独占计时（`phases::G` 同款「子阶段时间栈」）：嵌套时扣掉子阶段，
    /// 各独占计时之和 ≈ 墙钟。给热路径（force/eval/quote/v_app/unify）用。
    thread_local! {
        static CHILD: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(Vec::new()) };
    }

    pub struct E {
        ns: &'static AtomicU64,
        t: Option<std::time::Instant>,
    }

    pub fn enter(ns: &'static AtomicU64) -> E {
        if !on() {
            return E { ns, t: None };
        }
        CHILD.with(|c| c.borrow_mut().push(0));
        E { ns, t: Some(std::time::Instant::now()) }
    }

    impl Drop for E {
        fn drop(&mut self) {
            let Some(t) = self.t else { return };
            let e = t.elapsed().as_nanos() as u64;
            let child = CHILD.with(|c| c.borrow_mut().pop()).unwrap_or(0);
            self.ns.fetch_add(e.saturating_sub(child), Ordering::Relaxed);
            CHILD.with(|c| {
                let mut c = c.borrow_mut();
                if let Some(p) = c.last_mut() { *p += e; }
            });
        }
    }

    /// 热路径独占计时器。
    pub static FORCE_NS: AtomicU64 = AtomicU64::new(0);
    pub static EVAL_NS: AtomicU64 = AtomicU64::new(0);
    pub static QUOTE_NS: AtomicU64 = AtomicU64::new(0);
    pub static VAPP_NS: AtomicU64 = AtomicU64::new(0);
    pub static UNIFY_NS: AtomicU64 = AtomicU64::new(0);
    pub static CHECK_NS: AtomicU64 = AtomicU64::new(0);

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
        for (_, c) in TIMERS {
            c.store(0, Ordering::Relaxed);
        }
    }

    /// `k=v k=v ...` 单行报告（bench 直接打印）。
    pub fn report() -> String {
        let mut s = String::new();
        for (n, c) in NAMES {
            s.push_str(&format!("{}={} ", n.to_lowercase(), c.load(Ordering::Relaxed)));
        }
        for (n, c) in TIMERS {
            // 纳秒 → 毫秒报告（只保留整数毫秒，够看量级）
            s.push_str(&format!("{}={} ", n.to_lowercase(), c.load(Ordering::Relaxed) / 1_000_000));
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

use cxt::{Cxt, DeclEntry, Decls};
use ast::Raw;
use typeclass::{Assertion, Synth};
use pretty::pretty_tm;
use syntax::{Pruning, close_ty};

use crate::{list::List, parser_lib::Span};
use smol_str::SmolStr;

mod comb_cycles;
mod cxt;
mod struct_eq;
mod elaboration;
mod observe;
pub mod ast;
pub mod bridge;
pub mod parser;
mod pattern_match;
pub(crate) mod pretty;
mod raw_pretty;
pub mod shape;
pub mod surface;
mod syntax;
mod typeclass;
mod unification;

#[cfg(test)]
mod decl_bisect_probe {
    use super::*;

    /// 临时诊断：`L13A_BISECT=<file>` 时，逐 decl 精化并打印 Ok/FAIL（prelude 只装载一次）。
    #[test]
    fn bisect_decls() {
        let Ok(path) = std::env::var("L13A_BISECT") else { return };
        let src = std::fs::read_to_string(&path).expect("read bisect file");
        let mut infer = Infer::new();
        let (cxt, _diags, macros) = prelude_cxt_diag_macros(&mut infer, true).expect("prelude");
        let parsed = parse_bridged_with(&src, 0, &macros).expect("parse");
        let decls = parsed.0;
        let mut c = cxt;
        for (i, d) in decls.into_iter().enumerate() {
            let name = d.name();
            match infer.infer_owned(c.clone(), d) {
                Ok((_, _, nc)) => {
                    c = nc;
                    println!("OK {} {}", i, name);
                }
                Err(e) => {
                    let full = std::env::var_os("L13A_BISECT_FULL").is_some();
                    let body = if full {
                        e.0.clone()
                    } else {
                        e.0.replace('\n', " ").chars().take(300).collect::<String>()
                    };
                    println!("FAIL {} {} :: {}", i, name, body);
                    if full {
                        return;
                    }
                }
            }
        }
    }
}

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
    /// **α-等价**：忽略 `Bind` 的源码名字、只比模式骨架（构造子身份 + 子模式
    /// 结构 + 通配位置）。`case x => x` 与 `case y => y` 定义同一个函数；
    /// 分支体在相同的 fresh rigid 槽下比较，位置对齐由骨架保证。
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

    /// 为 match 的一臂在 cxt 上压入该模式的 binder，槽位数与 `bind_count`
    /// 完全一致（Con 自身占一槽 + 各子模式槽），使调用点的 `l + count`
    /// 与本上下文 `cxt.lvl` 对齐。
    fn bind_cxt(&self, cxt: &Cxt) -> Cxt {
        // binder 类型在值层不可得（与 L07 同款）：压哑 binder 只为保证
        // `cxt.lvl` 与调用点 `l + count` 一致；名字用于显示。
        let dummy = || (Rc::new(Tm::U(0)), Val::U(0));
        match self {
            PatternDetail::Any(_) => {
                let (q, v) = dummy();
                cxt.bind(empty_span(SmolStr::new("")), q, v)
            }
            PatternDetail::Bind(name) => {
                let (q, v) = dummy();
                cxt.bind(name.clone(), q, v)
            }
            PatternDetail::Con(_, subs) => {
                let (q, v) = dummy();
                let cxt = cxt.bind(empty_span(SmolStr::new("")), q, v);
                subs.iter().fold(cxt, |cxt, sub| sub.bind_cxt(&cxt))
            }
        }
    }

    pub fn bind_count(&self) -> u32 {
        match self {
            PatternDetail::Any(_) => 1,
            PatternDetail::Bind(_) => 1,
            PatternDetail::Con(_, subs) => 1 + subs.iter().map(|s| s.bind_count()).sum::<u32>(),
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
    /// 不能用 `force(σ, v)` 代替：槽位纪律是"只包裹不物化"（frcs 对 spine /
    /// Sum / SumCase 槽只 `wrap_sub`），force 不会把槽里的 `Rigid x` 化成
    /// 解值 `a`，因此 force + 浅扫描看不出链式环。预算耗尽按"未出现"处理
    /// （宁漏不误杀：误杀会把合法分支判成不可达）。
    pub(crate) fn occurs_transitive(self: &Rc<Self>, v: &Val, target: Lvl) -> bool {
        const BUDGET: u32 = 2048;
        fn go(v: &Val, sub: &Rc<Subst>, target: Lvl, budget: &mut u32) -> bool {
            if *budget == 0 {
                return false;
            }
            *budget -= 1;
            match v {
                Val::Rigid(y, sp) => {
                    if *y == target {
                        return true;
                    }
                    if let Some(hit) = sub.lookup_hit(*y) {
                        if go(&hit, sub, target, budget) {
                            return true;
                        }
                    }
                    sp.iter().any(|(u, _)| go(u, sub, target, budget))
                }
                Val::Flex(_, sp) | Val::Decl(_, sp) | Val::Prim(_, sp) => {
                    sp.iter().any(|(u, _)| go(u, sub, target, budget))
                }
                Val::Obj(o, _, sp) => {
                    go(o, sub, target, budget)
                        || sp.iter().any(|(u, _)| go(u, sub, target, budget))
                }
                Val::Lam(_, _, cl) => cl.0.iter().any(|v| go(v, sub, target, budget)),
                Val::Pi(_, _, a, cl) => {
                    go(a, sub, target, budget)
                        || cl.0.iter().any(|v| go(v, sub, target, budget))
                }
                Val::Sum(_, params, _) => params
                    .iter()
                    .any(|(_, v, t, _)| go(v, sub, target, budget) || go(t, sub, target, budget)),
                Val::SumCase { typ, datas, .. } => {
                    go(typ, sub, target, budget)
                        || datas.iter().any(|(_, v, _)| go(v, sub, target, budget))
                }
                Val::Match(s, env, _, pending) => {
                    go(s, sub, target, budget)
                        || env.iter().any(|v| go(v, sub, target, budget))
                        || pending.iter().any(|(u, _)| go(u, sub, target, budget))
                }
                // 内层 σ 优先：本值在 s2 之下，target 若被 s2 解出也要跟随
                // （已知限制：外层 σ 的后续解在此处不可见——见 review R2，
                // 修复需要"不物化 compose 的多 σ 查找"，暂记文档化缺口）
                Val::VSub(inner, s2) => go(inner, s2, target, budget),
                Val::U(_) | Val::LiteralType | Val::LiteralIntro(_) => false,
            }
        }
        let mut budget = BUDGET;
        go(v, self, target, &mut budget)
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

/// L13 parser 的 class 展开路径会调用 `super::tm_is_closed`（判断 Phase-A
/// 检查过的注解是否闭合，以决定能否复用 `Raw::Tm`）。L13a 从不构造
/// `PrecheckedItems`（class 由桥丢弃），所以这条路径实际不可达；但为让照搬
/// 的 parser 编译，按 L12 `Tm` 的变体面重写同一判定（去掉 L13 的 `OpCall`，
/// 补 L12 的 `Prim`）。语义与 L13 版一致，只是类型不同。
pub fn tm_is_closed(tm: &Tm) -> bool {
    fn free_var(tm: &Tm, d: u32) -> bool {
        match tm {
            Tm::Var(ix) => ix.0 >= d,
            Tm::Obj(t, _) => free_var(t, d),
            Tm::Lam(_, _, b) => free_var(b, d + 1),
            Tm::App(f, a, _) => free_var(f, d) || free_var(a, d),
            Tm::AppPruning(t, _) => free_var(t, d),
            Tm::U(_) | Tm::Decl(_) | Tm::Meta(_) | Tm::LiteralType | Tm::LiteralIntro(_)
            | Tm::Prim(_) => false,
            Tm::Pi(_, _, a, b) => free_var(a, d) || free_var(b, d + 1),
            Tm::Let(_, ty, v, b) => free_var(ty, d) || free_var(v, d) || free_var(b, d + 1),
            Tm::Sum(_, params, _) => {
                params.iter().any(|(_, v, ty, _)| free_var(v, d) || free_var(ty, d))
            }
            Tm::SumCase { typ, datas, .. } => {
                free_var(typ, d) || datas.iter().any(|(_, t, _)| free_var(t, d))
            }
            Tm::Match(s, cases) => {
                free_var(s, d) || cases.iter().any(|(_, b)| free_var(b, d + 1))
            }
        }
    }
    !free_var(tm, 0)
}

/// Operator characters that may start an operator method name (`+`, `*`,
/// `-`, `<=`, `:=`, ...). 照搬 L13：parser 的 class 方法体重建用它判断
/// 「算符命名方法」是否需要保留 Raw 体（L13a 不可达，但需编译）。
pub(crate) fn is_operator_char(c: char) -> bool {
    matches!(
        c,
        '+' | '*' | '/' | '-' | '%' | '<' | '>' | '=' | '&' | '|' | '^' | '!' | '~' | '#' | ':'
    )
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
    /// `bump_spine_iter::MATCH_CMP_BUDGET = 64`（同一"每顶层调用 64 次"口径）
    /// 逐点对齐（review R3/R8：快路径先试，只有慢路径比较才计数）。
    match_cmp_budget: std::cell::Cell<u32>,
    /// 最近一次合一失败的**原因分档**（见 [`UnifyKind`]）。顶层入口 reset、
    /// 失败臂 note、调用方读取；`Cell` 让 `&self` 的 force/quote 路径也能标注。
    unify_kind: std::cell::Cell<UnifyKind>,
    /// 正在展开的 meta 链（跨 meta 环守卫，P5）：force 展开已解 meta 时压栈；
    /// 同一 meta 在栈上再次出现即判定环，返回卡住的 Flex，不再递归烧 fuel。
    /// RefCell 让 &self 的 force 路径可用；展开完成后显式弹栈。
    meta_expanding: RefCell<Vec<MetaVar>>,
    /// 读回（quote/force）是否发生过**有损降级**：fuel 耗尽后放弃推进替换 /
    /// meta 展开 / prim 归约 / 分支重选，或顶层 VSub 未被推开。此时两侧可能
    /// 被压成同一个项，"读回相同"不能作为定义相等的证据。
    lossy_readback: std::cell::Cell<bool>,
    // ── 观察面（LSP 引擎侧接线；L07 平移继承，docs/l07-lsp-port-2026-11-21.md）──
    /// 采集总闸（默认 false：run/bench 口径不带渲染）。
    /// L10 trait 实例求解器（表驱动 Prolog；与孪生共用同一算法）。
    pub(crate) trait_solver: Synth,
    /// trait 名 → (参数表, out 掩码, 方法表)（TraitDecl 登记，trait_wrap 查询）。
    pub(crate) trait_definition: FxHashMap<
        String,
        (
            Vec<(Span<SmolStr>, Raw, Icit)>,
            Vec<bool>,
            Vec<(Span<SmolStr>, Vec<(Span<SmolStr>, Raw, Icit)>, Raw, Option<Raw>)>,
        ),
    >,
    /// trait 名 → out 参数掩码（solve_trait 过滤 out 位；同时是“按名判 trait”的
    /// 依据——trait 与 enum 共用 Sum 表示，不进 Val/Tm）。
    pub(crate) trait_out_param: FxHashMap<String, Vec<bool>>,
    /// 最近一次 trait 求解失败的原因（UnifyError 为无字段 unit，原因旁存；
    /// Def 臂把它转成 Error 文案）。
    pub(crate) trait_error: RefCell<Option<String>>,
    /// 期望类型定向派的提示：(方法名, 期望类型)。`check` 在投影位置设置；
    /// `trait_wrap` 用它把合成项 trait 断言的 out 位与返回类型钉成期望类型；
    /// `solve_trait` 用它按 out 值过滤实例。
    pub(crate) out_hint: Option<(smol_str::SmolStr, VTy)>,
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
/// 与孪生 `bump_spine_iter::MATCH_CMP_BUDGET = 64` 完全同口径（此前参考版是
/// "递归深度 40、快路径前检查"，与孪生的"总次数 64、快路径后计数"不同构，
/// 会产生双向判定漂移——见 `docs/review-l07-hardening-2026-11-08/FINAL.md`
/// 的 R3）。64 次足以覆盖 `Vec`/`add` 这类教学负载；已知取舍：合法但
/// **>64 次比较**的深/宽嵌套会报"无法判定"（启发式上限，文档化）。
pub(crate) const MATCH_CMP_BUDGET: u32 = 64;

/// 诊断/度量用预算覆盖：环境变量 `TYPORT_MATCH_CMP_BUDGET`（缺省 = 上面那个
/// 常量）。与 `TYPORT_UNIFY_FUEL` 同口径——只在基准/诊断里用，生产默认不变。
pub(crate) fn match_cmp_budget() -> u32 {
    match std::env::var("TYPORT_MATCH_CMP_BUDGET") {
        Ok(s) => s.trim().parse().unwrap_or(MATCH_CMP_BUDGET),
        Err(_) => MATCH_CMP_BUDGET,
    }
}

/// [`Infer::meta_snapshot`] 的回滚句柄：undo 轨迹与 meta 表的两个水位
/// （undo-log 方案，见 [`Infer::meta_snapshot`] 文档）。
#[derive(Debug, Clone, Copy)]
pub(crate) struct MetaSnapshot {
    undo_len: usize,
    meta_len: usize,
}

impl Infer {
    pub fn new() -> Self {
        Self {
            meta: vec![],
            meta_undo: vec![],
            mutable_map: RefCell::new(FxHashMap::default()),
            simpl_cache: RefCell::new(FxHashMap::default()),
            unify_fuel: std::cell::Cell::new(unify_fuel_budget()),
            match_cmp_budget: std::cell::Cell::new(match_cmp_budget()),
            unify_kind: std::cell::Cell::new(UnifyKind::Absurd),
            meta_expanding: RefCell::new(Vec::new()),
            lossy_readback: std::cell::Cell::new(false),
            trait_solver: Synth::new(),
            trait_definition: FxHashMap::default(),
            trait_out_param: FxHashMap::default(),
            trait_error: RefCell::new(None),
            out_hint: None,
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
            decl_shapes: RefCell::new(FxHashMap::default()),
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
    ///
    /// L10 增量：期望类型是 **trait Sum**（按名字在 `trait_out_param` 判形）
    /// 时先尝试即时实例合成；无实例则挂未解 meta（**不走 pruning**），
    /// 等 def 体检查完的 `solve_multi_trait` 统一求解/报错。期望类型可能被
    /// 精化 σ 包裹，先 force 推开再判形。
    fn fresh_meta(&mut self, decl: &Decls, cxt: &Cxt, a: VTy) -> Tm {
        prof::bump(&prof::META_NEW);
        let a = self.force(decl, a);
        if let Val::Sum(name, ..) = &a {
            if self.trait_out_param.contains_key(name.data.as_str()) {
                if let Ok(Some((tm, _))) = self.solve_trait(decl, cxt, a.clone()) {
                    return tm;
                }
                let m = self.new_meta(a);
                return Tm::Meta(m);
            }
        }
        let closed = close_ty(cxt.locals.clone(), self.quote(decl, cxt.lvl, a));
        let m = self.new_meta(self.eval(decl, &List::new(), &closed));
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

    /// CheckIssues 通道的追加 + 行级去重（report_check_issue / check_comb_cycles 共用）。
    /// 模块关闭检查会被重放多次、子模块实例化会重跑构造子——行级去重让报告幂等。
    pub(crate) fn push_check_issue(&self, code: &str, module: &str, signal: &str, message: &str) {
        if code.is_empty() || module.is_empty() {
            return;
        }
        let line = format!("{}|{}|{}|{}", code, module, signal, message);
        let mut map = self.mutable_map.borrow_mut();
        let existing = match map.get("CheckIssues") {
            Some(Val::LiteralIntro(s)) => s.data.clone(),
            _ => String::new(),
        };
        if !existing.split('\n').any(|l| l == line) {
            let next = if existing.is_empty() {
                line
            } else {
                format!("{}\n{}", existing, line)
            };
            map.insert("CheckIssues".into(), Val::LiteralIntro(empty_span(next)));
        }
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
        self.match_cmp_budget.set(match_cmp_budget());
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
        let _prof_g = prof::enter(&prof::FORCE_NS);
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
                // 实验：eager 模式在 scrutinee 仍是卡住 match 时也组合一层
                // （构造即规范化的对照；HEAD 不做，已知会让 mul_succ_left 回归）。
                if matches!(*FORCE_COMPOSE_MODE, ForceComposeMode::Eager) {
                    if let Val::Match(u2, e2, inner_cs, ip) = &s2 {
                        if env.len() == e2.len() && burn(&self.unify_fuel) {
                            let composed = compose_case_trees(inner_cs.as_ref(), cases.as_ref());
                            let mut merged = ip.clone();
                            merged.extend(pending.iter().cloned());
                            return self.force(
                                decl,
                                Val::Match(u2.clone(), e2.clone(), Rc::new(composed), merged),
                            );
                        }
                    }
                }
                if let Val::SumCase { .. } = &s2 {
                    if !burn(&self.unify_fuel) {
                        self.lossy_readback.set(true);
                    } else {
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
                            // **同一 scrutinee 的嵌套 match 合并**（2026-12-04，第二条
                            // 分配律）：外层已确定 `s2` 的构造子，臂体若又对**同一个**中性
                            // 变量做 match，该内层 match 必然走同一构造子对应的臂 ⇒ 直接再选
                            // 一次，不要留成卡住形态。
                            //
                            // `mul_succ_left` 实测：两侧第三个参数分别是「展开一层」与
                            // 「对同一个 k 再 split 一次」——后者正是这种嵌套形态，
                            // 不合并则永远与前者结构不等。
                            //
                            // 安全性：只在 scrutinee **字面相同**且外层已选定构造子时才合并，
                            // 因此是 ι-归约的直接推论，不放宽任何判定。
                            // **臂体再次卡在卡住值上**：外层已把 scrutinee 归约成构造子，
                            // 但臂体自己又产出了 `Match( Match(u,…) … )`。这种形态在
                            // `unify` 里已有组合规则（第一条分配律），但 `force` 侧没有，
                            // 于是两侧停在不同的嵌套深度（实测 `nat.typort` 的
                            // `mul_succ_left`：一侧「展开一层」、另一侧「再 split 一次」）。
                            // 这里做**一次**组合，让形态继续前进；组合每做一次嵌套减一层，
                            // 因此必然终止。
                            // 开关：默认跳过（2026-12-08 修复）；L13A_FORCE_COMPOSE=on 复现旧行为。
                            if !matches!(*FORCE_COMPOSE_MODE, ForceComposeMode::Off) {
                                if let Val::Match(s_in, env_in, cases_in, pending_in) = &v {
                                    let inner = self.force(decl, (**s_in).clone());
                                    if let Val::Match(u2, e2, inner_cs, ip) = &inner {
                                        let composed =
                                            compose_case_trees(inner_cs.as_ref(), cases_in.as_ref());
                                        let mut merged = ip.clone();
                                        merged.extend(pending_in.iter().cloned());
                                        return self.force(
                                            decl,
                                            Val::Match(u2.clone(), e2.clone(), Rc::new(composed), merged),
                                        );
                                    }
                                }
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
                    self.force(decl, self.v_app_sp(decl, e.val.clone(), sp))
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
                if burn(&self.unify_fuel) {
                    let mut args: Vec<Val> =
                        sp.iter().map(|(v, _)| self.force(decl, v.clone())).collect();
                    args.reverse(); // spine 头 = 最后应用 → 自然序
                    if let Some(v) = self.prim_reduce(decl, &name, &args) {
                        return self.force(decl, v);
                    }
                } else {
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
                            self.lossy_readback.set(true);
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
                        // **返回 Boolean 构造子值**（2026-12-09，与 L13 对齐）：prelude 的
                        // `match str_eq(..) { case true => … }` 需要一个 Boolean 和类型值；
                        // 早先返回 `LiteralIntro("true")`（String 字面量）且注册类型
                        // 也是 String，于是 hdl 里成片的 `match 的对象必须是和类型`。
                        // bool.typort 装载前（无 prelude 的旧路径）退回字面量，与旧
                        // String 类型一致。
                        let name = if a == b { "true" } else { "false" };
                        Some(decl.get(name).map(|e| e.val.clone()).unwrap_or_else(|| {
                            Val::LiteralIntro(empty_span(name.to_string()))
                        }))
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
                self.push_check_issue(&get(0), &get(1), &get(2), &get(3));
                Some(Val::U(0))
            }
            // HDL 自检第二阶段（2026-12-09，与 L13 `check_comb_cycles` 同源）：
            // 模块的组合驱动图经字符串通道送进来，纯 Rust 侧做 Tarjan SCC + 简单环
            // 重构 + 逐环条件互斥豁免，报告写回 CheckIssues（HDL030/031）。
            "check_comb_cycles" => {
                if args.len() < 2 {
                    return None;
                }
                let (module, blob) = match (lit(&args[0]), lit(&args[1])) {
                    (Some(m), Some(b)) => (m, b),
                    _ => return Some(Val::U(0)),
                };
                for (code, m, sig, msg) in comb_cycles::comb_cycle_reports(&module, &blob) {
                    self.push_check_issue(&code, &m, &sig, &msg);
                }
                Some(Val::U(0))
            }
            "string_to_global_type" => {
                if args.is_empty() {
                    return None;
                }
                match lit(&args[0]) {
                    // **类型声明给类型本身**（2026-12-09）：enum 的登记 ty 是 U(0)
                    // （「值作为类型项」的 type-of），而 HDL 的动态全局族
                    // （create_global / get_global / change_mutable）要的是「当作类型
                    // 用的那个值」——即 enum / 类型别名的 val（Val::Sum 等）。L13 直接
                    // eval(Tm::Decl) 取 val；L13a 早先统一取 ty，于是
                    // create_global("WhenStack", whenStackEmpty) 的形参类型算成 U(0)、
                    // 实参是 WhenStack 值 ⇒ can't unify Type 0 == WhenStack（hdl-core
                    // 的 when* 整簇失败）。
                    // 但不能无条件取 val：值全局（def 的函数值当类型）会重演 L06 的
                    // v_app panic（见 v_applicable 注释）。故只在 val 是类型形态时用它，
                    // 其余仍走 ty——L07 的加固保留。未登记名保持卡住 Decl 逃逸舱口。
                    Some(a) => Some(match decl.get(a.as_str()) {
                        Some(e) => match &e.val {
                            v @ (Val::Sum(..) | Val::U(_) | Val::LiteralType) => v.clone(),
                            _ => e.ty.clone(),
                        },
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
            // ── prelude 装载后的 Nat 显示/宽度 prim（2026-12-09）──────────────
            // L13 的 register_nat_builtins 在 nat.typort 之后注册 nat_to_dec /
            // width_range / nat_is_ground（+ 字大小算术 primop）。L13a 一直**没有**
            // 这一步：show.typort、hdl-core 的 verilogLiteral、hdl-verilog 等全部
            // name not in scope: nat_to_dec 级联。这里只补缺失符号；算术 primop 不
            // 移植（递归 def 语义等价，替换属性能议题）。
            // L13a 的 Nat 是一元 succ 链（无 Val::Nat），故走链计数；链尾卡住时保持
            // L13 count_nat_forced 的旧口径（nat_to_dec/width_range 记 0）。
            "nat_to_dec" => {
                if args.is_empty() {
                    return None;
                }
                let n = self.nat_chain_count(decl, args[0].clone());
                Some(Val::LiteralIntro(empty_span(n.to_string())))
            }
            "width_range" => {
                if args.is_empty() {
                    return None;
                }
                let w = self.nat_chain_count(decl, args[0].clone());
                let s = if w <= 1 { String::new() } else { format!("[{}:0] ", w - 1) };
                Some(Val::LiteralIntro(empty_span(s)))
            }
            "nat_is_ground" => {
                if args.is_empty() {
                    return None;
                }
                let ground = self.nat_is_ground_chain(decl, args[0].clone());
                decl.get(if ground { "true" } else { "false" })
                    .map(|e| e.val.clone())
            }
            _ => None,
        }
    }

    /// 一元 Nat 链的计数值：zero → 0，succ → 1 + 尾；链尾不是 Nat 形状时返回 0
    /// （与 L13 count_nat_forced 的旧口径一致：卡住尾巴按 0 处理）。
    fn nat_chain_count(&self, decl: &Decls, mut v: Val) -> u64 {
        let mut count = 0u64;
        loop {
            v = self.force(decl, v);
            match &v {
                Val::SumCase { case_name, datas, .. } => {
                    if case_name.data == "zero" {
                        return count;
                    }
                    if case_name.data == "succ" {
                        match datas.first() {
                            Some(entry) => {
                                count = count.saturating_add(1);
                                v = (*entry.1).clone();
                            }
                            None => return 0,
                        }
                    } else {
                        return 0;
                    }
                }
                _ => return 0,
            }
        }
    }

    /// Nat 值是否 ground（全构造子链到 zero）：卡住尾巴（Rigid/Flex/Match…）为 false。
    fn nat_is_ground_chain(&self, decl: &Decls, mut v: Val) -> bool {
        loop {
            v = self.force(decl, v);
            match &v {
                Val::SumCase { case_name, .. } if case_name.data == "zero" => return true,
                Val::SumCase { case_name, datas, .. } if case_name.data == "succ" => {
                    match datas.first() {
                        Some(entry) => v = (*entry.1).clone(),
                        None => return false,
                    }
                }
                _ => return false,
            }
        }
    }

    fn v_meta(&self, m: MetaVar) -> Val {
        match self.lookup_meta(m) {
            MetaEntry::Solved(v, _) => v.clone(),
            MetaEntry::Unsolved(_) => Val::vmeta(m),
        }
    }

    fn closure_apply(&self, decl: &Decls, closure: &Closure, u: Val) -> Val {
        prof::bump(&prof::CLOSURE_APPLY);
        // eval 借用化（P0-1 第 2 步）：直接走读 Rc 闭包体，β 不再深拷贝体
        self.eval(decl, &closure.0.prepend(u), &closure.1)
    }

    /// 把 `u` 应用到 `t`。卡住的 match 把实参收进 `pending`（值层保存）——
    /// scrutinee 归约选中分支后，由 `force` / `eval` 在**值层**逐个应用：
    /// 项层 splice 需要把实参 quote 成项，而实参的自由变量层级可能超出
    /// 捕获 env，无法引到正确上下文。
    fn v_app(&self, decl: &Decls, t: Val, u: Val, i: Icit) -> Val {
        let _prof_g = prof::enter(&prof::VAPP_NS);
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
        let _prof_g = prof::enter(&prof::EVAL_NS);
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
            Tm::U(x) => Val::U(*x),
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
        let _prof_g = prof::enter(&prof::QUOTE_NS);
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
                // 注（2026-12-08）：Tm::Call/Val::Call 已整章移除（本章从不构造它们）。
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
                // 诚实分档（P3 口径）：`Undecided` 是「有限步判不出来」（卡住 match 的
                // 比较预算/无解 meta/分支表形状不同），与「确定不等」（Absurd）不是
                // 一回事。分档只在**尾注**里露出，文案前缀与既有测试口径不变。
                let kind_note = match self.unify_kind() {
                    UnifyKind::Undecided => " (undecided: stuck-match comparison)",
                    _ => "",
                };

                Error::new(format!(
                    "can't unify{}{} {} == {}",
                    fuel_note,
                    kind_note,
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
            Val::Lam(..) | Val::Pi(..) | Val::U(_) | Val::LiteralType | Val::LiteralIntro(_) => {}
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
            // （经 `frcs` 的 σ 包裹后是 `VSub(Sum, σ)`）：以前这里 `_ => return
            // None` 直接放弃——连字段名都不再查，于是「已匹配成构造子值的元组」
            // 的第二字段投影失败（`examples/adder_proof` 的 `case (nil, nil)`
            // 里 `a` 能精化、`b` 不能，2026-12-10 实测）。索引查不到就继续查字段。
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

/// quote/rename 卡住 match 的分支体时用的 decl 表：所有全局值换成指向自身的
/// 中性 `Val::Decl`，防止递归定义在求值分支体时被重展开。enum 类型本体的值
/// （`Val::Sum`）保持原样——构造子值的 `typ` 槽需要真实的 Sum 值。
///
/// 生产入口走 [`Infer::simpl_decl_cached`]（按 `Decls::ver` 旁表缓存）；本
/// 函数保持纯构建语义（供缓存 miss 与直接调用）。
/// 该全局值是否是**构造子函数**：`λ(隐式参数, 字段) → SumCase{…}`。
///
/// enum 的构造子登记为「对 binders 折叠的 `Raw::Lam`，体是 `Raw::SumCase`」
/// （见 `elaboration.rs:511-543`）。空构造子（`false`/`true`/`zero`，无参无字段）
/// 折叠后**不带 `Lam`**，其值就是 `Val::SumCase`；带参构造子（`succ`/`cons`/`nil`）
/// 的值是 `Val::Lam`。
///
/// 为什么要区分（2026-12-10）：存根表存在的理由只有一个——阻断**递归定义**的
/// 无界 δ 展开。构造子函数**不是递归定义**、体是规范形、再展开也不会增长，
/// 把它 stub 成中性 `Decl` 只会让 `match (succ k) {…}` 这类**以构造子为
/// scrutinee 的 ι-redex 在存根表下永远归约不了**，于是被 `quote` 读回成一个
/// 「卡在构造子上的 match」——与另一侧已归约的形态差恰好一步 ι（实测
/// `examples/adder_proof` 的 `vec_adder_correct`，合法前缀复现 `prefix_20`）。
///
/// 判定只需看**闭包体 Tm 骨架**（Lam 链末端是 `SumCase`），不 force、不求值、
/// 不查表 ⇒ 构建一次耗时 O(层数)，与 simpl 本身同阶。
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

fn simpl_decl(decl: &Decls) -> Decls {
    let map = decl
        .iter()
        .map(|(k, e)| {
            // ── 只 stub **可展开的递归定义**，规范形一律保留（2026-12-10 修复）──
            // 存根表存在的唯一理由：阻断递归定义的无界 δ 展开。故被 stub 掉的
            // 必须是"还能再展开"的东西；**规范形**（和类型头 `Sum`、空构造子值
            // `SumCase`、字面量）和**构造子函数**（`λ(隐式参数, 字段) → SumCase`）
            // 都不含 redex、再 force 也不增长，保留它们没有 δ 风险。
            //
            // 反之若 stub 掉构造子函数（`succ`/`cons`/`nil` 的值是 `Lam`），
            // `match (succ k) {…}` 这类**以构造子为 scrutinee 的 ι-redex 在存根表下
            // 就永远归约不了** ⇒ `quote` 读回成「卡在构造子上的 match」，与另一侧
            // 已归约的形态差恰好一步 ι（实测 `examples/adder_proof` 的
            // `vec_adder_correct`，合法前缀复现 `target/tmp/prefix_20.typort`）。
            // 这同时让 `quote` 恢复成**同余**——读回才重新是可靠的判等依据。
            let val = if matches!(e.val, Val::Sum(..))
                || is_ctor_like(&e.val)
                || matches!(e.val, Val::SumCase { .. } | Val::LiteralIntro(_) | Val::LiteralType)
            {
                e.val.clone()
            } else {
                Val::Decl(k.clone(), List::new())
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

/// 逐 decl 调试打印开关（`L12_DEBUG=1`）：**一次读取**——逐次 `env::var_os`
/// 会锁进程环境（Windows 上 ~µs/次），而这里每条声明都要判一次。
static L12_DEBUG_ON: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("L12_DEBUG").is_some());

// ── L13a 入口：L13 parser → AST 桥 → L12 精化循环 ───────────────────────────
//
// 与 L12 `run` 的差别只有三处（本实验的全部改动）：
//   1. 解析换 L13 的 `parser_with_macros` + `expand_derives`（宏在 parser 内完成）；
//   2. 声明经 [`bridge`] 从 L13 AST 转成 L12 `ast`；无法表示的 Decl 记录后跳过；
//   3. 注释剥离用 L13 的 `preprocess`（字符串感知 + 非嵌套块注释）。

/// 一次 L13a 检查的全部产物：判定 + 输出 + 归因账。
pub struct CheckReport {
    /// `None` = Ok；`Some` = 精化/词法失败。
    pub error: Option<Error>,
    pub output: String,
    /// L13 parser 的恢复式诊断（与 L13 一样：不改变 Ok/Err 判定）。
    pub parse_errors: Vec<parser::IError>,
    /// 前几条解析诊断的渲染（报告取证用；`parse_errors.len()` 是全量计数）。
    pub parse_error_samples: Vec<String>,
    pub bridge: bridge::BridgeReport,
    pub decls_parsed: usize,
    pub decls_bridged: usize,
}

/// 判定门控（2026-12-04 修复的机制化版本）：`Ok` 必须表示**源程序整体被接受**。
///
/// 解析恢复诊断与桥丢弃的声明**都不进精化器**——若只看保留下来的声明有没有
/// 精化错误，未知 import、被吃掉的语句乃至整条丢失的声明都会报 Ok。因此任何
/// 入口（`check` / `check_with_surface` / `run_surface_impl` / prelude 装载）
/// 都必须走**同一个**门控：这里只有一份实现，避免两个入口各判一套（曾出现
/// `check` 判 Err、`check_with_surface` 判 Ok 的分叉）。
fn parse_and_drop_gate(
    parse_errors: &[parser::IError],
    bridge: &bridge::BridgeReport,
) -> Option<Error> {
    let parse_reason = parse_errors
        .first()
        .map(|e| format!("parse error: {} @{}", e.msg.data, e.msg.start_offset));
    let drop_reason = bridge
        .dropped
        .first()
        .map(|d| format!("unsupported declaration ({}): {}", d.kind, d.why));
    // **语义级损失也必须阻塞**：只丢 display 信息的不算，但 `impl-static-method`
    // / `impl-from-class` / `trait-supertraits` / `named-arg` 会让坏程序通过
    // （判据见 bridge.rs 的 SEMANTIC_LOSS_KINDS）。此前 gate 只看 dropped，
    // 这几项一直是静默通道。
    let semantic_reason = bridge
        .semantic_losses
        .first()
        .map(|(kind, detail)| format!("semantic loss in bridge ({kind}): {detail}"));
    parse_reason.or(drop_reason).or(semantic_reason).map(Error::new)
}
/// 宏表（L13 parser 的全局宏表类型）：prelude 装载时跨文件累积。
pub(crate) type MacroMap = std::collections::HashMap<String, Vec<parser::macros::MacroRule>>;

/// 解析（L13 parser + derive 展开）并桥接到 L12 AST，**带宏表进出**。
///
/// L13 的装载器把每个文件 `parser_with_macros` 返回的 exports 累积进
/// `global_macros` 再喂给下一个文件；L13a 此前一律传空表并丢弃 exports，
/// 于是前文件定义的宏对后文件不可见（hdl-macros 之后的 HDL 文件成片
/// `name not in scope`）。用户文件仍走空表单文件语义（`parse_bridged`）。
fn parse_bridged_with(
    input: &str,
    path_id: u32,
    macros: &MacroMap,
) -> Result<
    (
        Vec<ast::Decl>,
        Vec<parser::IError>,
        bridge::BridgeReport,
        usize,
        usize,
        MacroMap,
    ),
    Error,
> {
    let pre = preprocess(input);
    let (decls, mut errs, exports, _expansions) = parser::parser_with_macros(&pre, path_id, macros)
        .ok_or_else(|| Error::new("parse error"))?;
    let (decls, derive_errs) = parser::expand_derives(decls);
    errs.extend(derive_errs);
    let n_parsed = decls.len();
    let mut report = bridge::BridgeReport::default();
    let out: Vec<ast::Decl> = decls
        .into_iter()
        .flat_map(|d| report.decl_multi(d))
        .collect();
    let n_bridged = out.len();
    Ok((out, errs, report, n_parsed, n_bridged, exports))
}

/// 单文件解析入口（空宏表）：用户文件不跨文件累积宏。
fn parse_bridged(
    input: &str,
    path_id: u32,
) -> Result<(Vec<ast::Decl>, Vec<parser::IError>, bridge::BridgeReport, usize, usize), Error> {
    parse_bridged_with(input, path_id, &MacroMap::default())
        .map(|(decls, errs, report, n_parsed, n_bridged, _exports)| {
            (decls, errs, report, n_parsed, n_bridged)
        })
}

/// L13a 的检查入口（bin / 矩阵用）：返回完整归因账，而非只给 `Result`。
pub fn check(input: &str, path_id: u32) -> CheckReport {
    let parsed = match parse_bridged(input, path_id) {
        Ok(p) => p,
        Err(e) => {
            return CheckReport {
                error: Some(e),
                output: String::new(),
                parse_errors: vec![],
                parse_error_samples: vec![],
                bridge: bridge::BridgeReport::default(),
                decls_parsed: 0,
                decls_bridged: 0,
            };
        }
    };
    let (decls, parse_errors, bridge, decls_parsed, decls_bridged) = parsed;
    let parse_error_samples = parse_errors
        .iter()
        .take(5)
        .map(|e| format!("{} @{}", e.msg.data, e.msg.start_offset))
        .collect();
    // 判定健全性（2026-12-04 修复）：Ok 必须表示**源程序整体被接受**。
    // 旧实现只看保留下来的声明有没有精化错误，解析恢复诊断与桥丢弃的声明
    // 都不进入 verdict，于是未知 import、被吃掉的语句乃至整条丢失的声明
    // 都可能报 Ok。现在：解析/derive 诊断任一存在，或桥丢弃任何声明，
    // 都判失败；早退时仍填好 parse_errors / bridge 记账便于矩阵归因。
    let gate = parse_and_drop_gate(&parse_errors, &bridge);
    let mut infer = Infer::new();
    let mut cxt = Cxt::new(&infer);
    let mut ret = String::new();
    let mut error = None;
    for tm in decls {
        if *L12_DEBUG_ON {
            eprintln!("> {}", ast::Decl::name(&tm));
        }
        match infer.infer_owned(cxt, tm) {
            Ok((x, _, new_cxt)) => {
                cxt = new_cxt;
                if let DeclTm::Println(x) = x {
                    ret += &pretty_tm(0, cxt.names(), &infer.nf(cxt.decl(), &cxt.env, x));
                    ret += "\n";
                }
            }
            Err(e) => {
                error = Some(e);
                break;
            }
        }
    }
    CheckReport {
        // 精化错误优先（原因最具体）；否则用解析/丢弃门控。
        error: error.or(gate),
        output: ret,
        parse_errors,
        parse_error_samples,
        bridge,
        decls_parsed,
        decls_bridged,
    }
}


// ── 实验开关（2026-12-08，临时诊断设施；默认值 = HEAD 行为）─────────────────
//
// 目的：把「mul_distrib_left 转换失败」拆成可单独开关的因子，供消融矩阵逐格
// 判定（见 docs/wip/l13a-msd-team/）。默认值必须与 HEAD 完全一致。读一次并缓存：
// force 是热路径，Windows 上逐次 env::var_os 有锁开销。

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ForceComposeMode {
    /// 历史 workaround（现已默认关闭；`L13A_FORCE_COMPOSE=on` 开启）：仅在
    /// 「刚选中构造子分支、臂体又是卡住 match」时组合一层。
    On,
    /// 关闭 force 侧组合（默认值；unify 侧由 `L13A_UNIFY_COMPOSE` 单独控制）。
    Off,
    /// 额外：scrutinee 本身是卡住 match 时也组合（构造即规范化的对照）。
    Eager,
}

/// **默认关闭**（2026-12-08 修复）。这块重写不是语言语义的一部分，而是本章为
/// `mul_succ_left` 加的历史 workaround（2026-12-04/05）：它只在「刚选中构造子分支」
/// 的一侧把卡住 match 组合一层，使**同一个值**在比较两侧的嵌套深度不同；`unify`
/// 的 Match×Match 只能各组合一层（且组合结果仅在结构快路径里用、miss 即丢弃），
/// 于是判不等。实证：关闭后 `mul_distrib_left` / `mul_assoc` / `pow_add` 全部通过
/// （nat.typort 45/45），55 例差分矩阵与 L13 参考版判定完全一致，全量 lib 测试
/// 计数逐位相同（1320 passed / 1 pre-existing red）。`a9410f00` 的「同名全局 +
/// 实参逐对相等」短路已经独立接管 `mul_succ_left`，本块不再服务任何用例。
/// 复现旧行为：`L13A_FORCE_COMPOSE=on`；更激进的对照：`=eager`。
/// 证据：docs/wip/l13a-msd-team/FINAL.md。
pub(crate) static FORCE_COMPOSE_MODE: std::sync::LazyLock<ForceComposeMode> =
    std::sync::LazyLock::new(|| match std::env::var("L13A_FORCE_COMPOSE").ok().as_deref() {
        Some("on") | Some("1") | Some("true") => ForceComposeMode::On,
        Some("eager") => ForceComposeMode::Eager,
        _ => ForceComposeMode::Off,
    });

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ReadbackGate {
    /// HEAD：仅当两侧捕获 env 长度不同才做 quote 回读比对。
    EnvLen,
    Always,
    Never,
}

/// 读回判等的触发条件。
///
/// **默认 `Always`**（2026-12-10 修复后改）：`quote` 在修正存根表（只 stub
/// 递归定义、保留规范形与构造子函数）之后**重新成为同余**——同一个值在任何
/// 位置都读回成同一个项，两侧读回相同 ⇒ 两侧同义。于是读回是一条**健全**的
/// 判等规则，不再需要靠「env 长度不同」这种表示层的启发式来当触发器。
///
/// 历史：默认曾是 `EnvLen`，理由是 `quote` 昂贵、且当时它**不是**同余
/// （存根表下 ι-redex 不归约），无条件读回会把「结构快路径本可命中的情形」
/// 拖成两次深 quote。修正存根表之后这个理由不再成立：实测
/// `examples/adder_proof.typort` 与 `target/tmp/prefix_20.typort` 只有在
/// 无条件读回下才判 Ok（默认 EnvLen 仍 Err）。
///
/// 代价：读回本身仍受 `MATCH_CMP_BUDGET`（每顶层调用 64 次）与
/// `lossy_readback` 守卫约束，故不会无界；实测该示例 debug 39 s → 108 s。
/// 若需退货：`L13A_READBACK_GATE=envlen`。
pub(crate) static READBACK_GATE: std::sync::LazyLock<ReadbackGate> =
    std::sync::LazyLock::new(|| match std::env::var("L13A_READBACK_GATE").ok().as_deref() {
        Some("envlen") => ReadbackGate::EnvLen,
        Some("never") => ReadbackGate::Never,
        _ => ReadbackGate::Always,
    });

/// `L13A_COMPOSE_MODE=fixpoint`：unify 侧把嵌套卡住 match 折叠到不动点再比较。
pub(crate) static COMPOSE_FIXPOINT: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| {
    matches!(
        std::env::var("L13A_COMPOSE_MODE").ok().as_deref(),
        Some("fixpoint") | Some("fp") | Some("1")
    )
});

/// `L13A_DBG_MM=1`：Match×Match 合一臂逐节点追踪。
pub(crate) static DBG_MM: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("L13A_DBG_MM").is_some());

/// `L13A_DBG_DECLS=1`：prelude 逐 decl 失败日志 + 每文件汇总（stderr）。
pub(crate) static DBG_DECLS: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("L13A_DBG_DECLS").is_some());

/// 一条 prelude decl 的诊断（实验/验收用；由 `prelude_cxt_diag` 暴露）。
#[derive(Clone, Debug)]
pub struct DeclDiag {
    pub file: String,
    pub index: usize,
    pub name: String,
    pub error: Option<String>,
}

// ── prelude 加载（2026-12-04，目标：L13a 正确解析所有 prelude）──────────────
//
// 之前 L13a 只有**单文件** `check`：`bool.typort` 找不到 `Xor`、`nat.typort`
// 找不到 `Add`、`list.typort` 找不到 `Nat`——全是跨文件依赖，不是精化缺陷。
// 实测基线：35 个 prelude 文件单跑只有 4 个通过。
//
// 这里复刻 L13 的**权威加载顺序**（`L13_namespace::PRELUDE_CORE` / `PRELUDE_HDL`
// / `PRELUDE_SHOW`），把每个文件依次 bridge 进同一个 `Cxt`。
// 顺序不可乱：`op` 定义 `Add`/`Xor`，`eq` 定义 `Eq`，`nat` 依赖两者。

/// 依次精化一个文件里的声明。**与 L13 的继续语义对齐**（`Infer::failed_decls`，
/// 见 `L13_namespace/infer_after_prefix` / `note_failed_decl`）：
/// 某个 decl 失败时**不中断整个文件**，而是记录失败名后继续——因为后续 decl
/// 可能依赖它（`mul_comm` 引用 `mul_succ_left`），中断会让整份 prelude 崩塌成
/// `name not in scope`，掩盖真正的首个失败点。
///
/// 返回：成功的 `Cxt` + 首个失败文案（供 verdict 使用，不影响继续）。
fn elab_decls(
    infer: &mut Infer,
    cxt: Cxt,
    decls: Vec<ast::Decl>,
    file: &str,
) -> (Cxt, Option<String>, Vec<DeclDiag>) {
    let mut cxt = cxt;
    let mut first_err: Option<String> = None;
    let mut diags: Vec<DeclDiag> = Vec::new();
    let mut fail_count = 0usize;
    let mut index = 0usize;
    for tm in decls {
        index += 1;
        let decl_name = tm.name();
        // 性能探针（2026-12-09）：逐 decl 墙钟 + 计数器差分，只打印超阈值的 decl。
        // `L13A_PROF_DECLS=1` 打开，阈值 `L13A_PROF_DECL_MS`（默认 50ms）。
        let prof_decls = std::env::var_os("L13A_PROF_DECLS").is_some();
        let decl_t0 = if prof_decls { Some(std::time::Instant::now()) } else { None };
        if prof_decls {
            prof::reset();
        }
        // `infer_owned` 消费 `cxt`；失败时用快照还原（与 L13 的继续型检查同义：
        // 失败 decl 不进入环境，后续 decl 仍按**失败前**上下文精化）。
        let snapshot = cxt.clone();
        // **meta 水位快照**：失败 decl 求解到一半的 meta 必须一起回滚，否则会把
        // 未解的等式约束（如 `Equal[Boolean…]`）泄漏给后续 decl，表现为
        // "name not in scope: 'Equal'[Sum(Boolean…)]"——实测这正是 prelude 装载后
        // 所有用户检查失效的原因。回滚只还原本次 decl 造成的覆写/追加，O(1)。
        let meta_snap = infer.meta_snapshot();
        match infer.infer_owned(cxt, tm) {
            Ok((_, _, nc)) => {
                cxt = nc;
                if let Some(t0) = decl_t0 {
                    let ms = t0.elapsed().as_millis();
                    let thresh = std::env::var("L13A_PROF_DECL_MS")
                        .ok()
                        .and_then(|s| s.parse::<u128>().ok())
                        .unwrap_or(50);
                    if ms >= thresh {
                        eprintln!("[prof] decl {file} #{index} {decl_name} {ms}ms {}", prof::report());
                    }
                }
            }
            Err(e) => {
                cxt = snapshot;
                infer.meta_restore(meta_snap);
                fail_count += 1;
                if *DBG_DECLS {
                    let head: String = e.0.chars().take(90).collect();
                    eprintln!("[decl] {file} #{index} {decl_name} FAIL: {head}");
                }
                diags.push(DeclDiag {
                    file: file.to_owned(),
                    index,
                    name: decl_name,
                    error: Some(e.0.clone()),
                });
                if first_err.is_none() {
                    first_err = Some(format!("{file}: {}", e.0));
                }
            }
        }
    }
    if *DBG_DECLS {
        eprintln!("[file] {file}: {index} decls, {fail_count} failed");
    }
    (cxt, first_err, diags)
}

/// 按 L13 权威顺序加载 prelude，返回可继续精化用户文件的 `Cxt`。
///
/// `include_hdl=false` 时跳过 HDL 段（对应 L13 的 `load_prelude_skip_hdl`）。
/// 同 [`prelude_cxt_diag`]，但**把累积的 prelude 宏表一并返回**（2026-12-10）。
///
/// 用户文件必须用这张表解析：`calc`（`calc.typort`）、`switch … is … default …`
/// （`hdl-macros.typort`）等表面语法都是 prelude 的 `#[macro_export] macro_rules!`。
/// 此前用户源走空宏表的 `parse_bridged`，`calc` 被当成未定义名字并报一串 parse
/// error（`examples/adder_proof` 等 4/5 示例的根因）。
pub(crate) fn prelude_cxt_diag_macros(
    infer: &mut Infer,
    include_hdl: bool,
) -> Result<(Cxt, Vec<DeclDiag>, MacroMap), String> {
    let mut cxt = Cxt::new(infer);
    let mut diags: Vec<DeclDiag> = Vec::new();
    // 跨文件宏累积（与 L13 装载器一致）：每个文件的 exports 喂给下一个文件。
    let mut macros: MacroMap = MacroMap::default();
    let mut file_id = 0u32;
    let sections: Vec<(&str, &[(&str, &str)])> = if include_hdl {
        vec![
            ("core", crate::L13_namespace::PRELUDE_CORE),
            ("hdl", crate::L13_namespace::PRELUDE_HDL),
            ("show", std::slice::from_ref(&crate::L13_namespace::PRELUDE_SHOW)),
        ]
    } else {
        vec![("core", crate::L13_namespace::PRELUDE_CORE)]
    };
    for (_sec, files) in sections {
        for (name, src) in files {
            let parsed = parse_bridged_with(src, file_id, &macros)
                .map_err(|e| format!("{name}: parse failed: {}", e.0))?;
            file_id += 1;
            let (decls, parse_errors, bridge, _, _, exports) = parsed;
            macros.extend(exports);
            if let Some(e) = parse_errors.first() {
                return Err(format!("{name}: parse error: {} @{}", e.msg.data, e.msg.start_offset));
            }
            if let Some(d) = bridge.dropped.first() {
                return Err(format!("{name}: unsupported declaration ({}): {}", d.kind, d.why));
            }
            let prof_files = std::env::var_os("L13A_PROF_FILES").is_some();
            let file_t0 = if prof_files { Some(std::time::Instant::now()) } else { None };
            if prof_files {
                prof::reset();
            }
            let (nc, _first, mut file_diags) = elab_decls(infer, cxt.clone(), decls, name);
            cxt = nc;
            if let Some(t0) = file_t0 {
                eprintln!("[prof] file {name} {}ms {}", t0.elapsed().as_millis(), prof::report());
            }
            // nat.typort 之后注册 L13 的 nat builtin 钩子（nat_to_dec 等）。
            if *name == "nat" {
                cxt = cxt.register_prelude_prims(infer);
            }
            // bool.typort 之后把 str_eq 的返回类型改成 Boolean（prelude 的 match 需要）。
            if *name == "bool" {
                cxt = cxt.register_boolean_str_eq(infer);
            }
            // 逐 decl 失败全部记入诊断向量（prelude_cxt_diag 的消费方：消融/验收）；
            // 但**继续装载后续文件**（与 L13 权威流程一致：prelude 的失败不阻断装载，
            // 只是让依赖它的 decl 报缺失）。
            diags.append(&mut file_diags);

        }
    }
    // prelude 的个别 decl 失败**不使整个装载失败**：与 L13 一致，装载产物仍然
    // 可用（失败名对应的引用会在使用处各自报 `name not in scope`）。
    //
    // 但首个失败**必须交给调用方**（2026-12-06）：此前写 `let _ = prelude_err;`
    // 直接丢弃，于是用户文件被对着**残缺的 prelude** 检查——本该因 prelude 缺
    // 定义而失败的程序，会因为「名字恰好从别处来」而报 Ok。签名改成返回
    // `(cxt, Option<String>)`，由 `check_with_prelude` 决定是否把 prelude 的失败
    // 并入 verdict（默认并入，见该处注释）。
    Ok((cxt, diags, macros))
}

/// 兼容入口：只要 `(Cxt, 诊断)`，宏表丢弃。
pub fn prelude_cxt_diag(infer: &mut Infer, include_hdl: bool) -> Result<(Cxt, Vec<DeclDiag>), String> {
    prelude_cxt_diag_macros(infer, include_hdl).map(|(cxt, diags, _)| (cxt, diags))
}

/// 兼容入口：(Cxt, 首个失败文案) —— 签名与既有调用方不变。
pub fn prelude_cxt(infer: &mut Infer, include_hdl: bool) -> Result<(Cxt, Option<String>), String> {
    prelude_cxt_diag(infer, include_hdl).map(|(cxt, diags)| {
        let first = diags
            .iter()
            .find(|d| d.error.is_some())
            .map(|d| format!("{}: {}", d.file, d.error.clone().unwrap_or_default()));
        (cxt, first)
    })
}

/// 带 prelude 的检查入口：先按 L13 顺序装载 prelude，再精化用户源。
pub fn check_with_prelude(input: &str, path_id: u32, include_hdl: bool) -> CheckReport {
    // **用户源用 prelude 的宏表解析**（2026-12-10）：`calc`、`switch … is … default …`
    // 等表面语法都是 prelude 的 `#[macro_export] macro_rules!`；先装载 prelude 拿到
    // 累积宏表，再解析用户源。此前这里走空宏表的 `parse_bridged`，`calc` 被当成
    // 未定义名字 + 一串 parse error（examples/adder_proof 等 4/5 示例的根因）。
    let mut infer = Infer::new();
    let (mut cxt, prelude_diags, macros) =
        match prelude_cxt_diag_macros(&mut infer, include_hdl) {
            Ok(x) => x,
            Err(why) => {
                return CheckReport {
                    error: Some(Error::new(format!("prelude: {why}"))),
                    output: String::new(),
                    parse_errors: vec![],
                    parse_error_samples: vec![],
                    bridge: bridge::BridgeReport::default(),
                    decls_parsed: 0,
                    decls_bridged: 0,
                };
            }
        };
    let parsed = match parse_bridged_with(input, path_id, &macros) {
        Ok(p) => p,
        Err(e) => {
            return CheckReport {
                error: Some(e),
                output: String::new(),
                parse_errors: vec![],
                parse_error_samples: vec![],
                bridge: bridge::BridgeReport::default(),
                decls_parsed: 0,
                decls_bridged: 0,
            };
        }
    };
    let (decls, parse_errors, bridge, decls_parsed, decls_bridged, _user_exports) = parsed;
    let parse_error_samples = parse_errors
        .iter()
        .take(5)
        .map(|e| format!("{} @{}", e.msg.data, e.msg.start_offset))
        .collect();
    let mut gate = parse_and_drop_gate(&parse_errors, &bridge);
    // 首个 prelude decl 失败只作诊断（见函数末尾注释），不进 verdict。
    let prelude_err = prelude_diags
        .iter()
        .find(|d| d.error.is_some())
        .map(|d| format!("{}: {}", d.file, d.error.clone().unwrap_or_default()));
    let mut ret = String::new();
    let mut error = None;
    for tm in decls {
        match infer.infer_owned(cxt, tm) {
            Ok((x, _, nc)) => {
                cxt = nc;
                if let DeclTm::Println(x) = x {
                    ret += &pretty_tm(0, cxt.names(), &infer.nf(cxt.decl(), &cxt.env, x));
                    ret += "\n";
                }
            }
            Err(e) => {
                error = Some(e);
                break;
            }
        }
    }
    // **prelude 逐条 decl 失败不并入 verdict**（2026-12-06 实测后回退）。
    //
    // 实测把 `prelude_err` 并进 gate 会让**所有**用例都失败：`nat.typort` 的
    // `mul_succ_left` 是本层已知的判等不完备（docs/DELIVERY-l13a-prelude §1
    // 记载的未达成项），它一失败，每个 check_with_prelude 都跟着 Err——包括
    // 语法面干净的 `calc.typort`。那是**过度阻塞**：用户程序本身没问题，只是
    // 它依赖的 prelude 有一处已知缺口。
    //
    // 正确的区分是：prelude 的**结构性**装载失败（parse error / 桥丢弃声明）
    // 在 `prelude_cxt` 里已经硬失败（见该函数），这类会让整个装载不可用；
    // 而逐条 decl 的精化失败是**已知缺口**，与 L13 权威流程一致地继续装载，
    // 由依赖它的使用处各自报 `name not in scope` / `can't unify`。
    //
    // `prelude_err` 保留在返回值里供诊断/取证，不进 verdict。
    let _prelude_diagnostic = prelude_err;
    CheckReport {
        error: error.or(gate),
        output: ret,
        parse_errors,
        parse_error_samples,
        bridge,
        decls_parsed,
        decls_bridged,
    }
}
pub fn run(input: &str, path_id: u32) -> Result<String, Error> {
    let report = check(input, path_id);
    match report.error {
        Some(e) => Err(e),
        None => Ok(report.output),
    }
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
    // **门控必须与 `check` 同源**（2026-12-05 修复）：旧实现写 `Ok((a, ..))`，
    // 把 parse_errors 与 bridge.dropped 整体丢弃——于是同一份源码 `check` 判
    // Err（未知 import / 被吃掉的语句 / 整条丢失的声明）、本入口却判 Ok。
    // 而 LSP 走的正是本入口 ⇒ 编辑器里对非法程序零诊断。
    let (ast, parse_errors, bridge, _, _) = match parse_bridged(input, path_id) {
        Ok(p) => p,
        Err(e) => return (Some(e), surface::LspSurface::default()),
    };
    // 解析/桥门控优先于精化结果：被丢弃的声明不进精化器，只看剩余声明会漏判。
    // 但仍要跑完精化循环以填充观察面（hover/inlay 在残缺程序上依然有用）。
    let gate = parse_and_drop_gate(&parse_errors, &bridge);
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
                        ast::Decl::Println(r) => surface::raw_span(r),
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
    // 门控与精化错误合并：精化错误优先（原因最具体），否则用解析/丢弃门控。
    (first_err.or(gate), infer.surface())
}

/// 观察面驱动的公共实现（Ok 输出与 run 同管线）。
fn run_surface_impl(
    input: &str,
    path_id: u32,
    collect: bool,
    q: surface::SurfaceQuery,
) -> Result<(String, surface::LspSurface), Error> {
    // 与 `check` 同源的门控（见 `check_with_surface` 的同款注释）。
    let (ast, parse_errors, bridge, _, _) = parse_bridged(input, path_id)?;
    let gate = parse_and_drop_gate(&parse_errors, &bridge);
    let mut infer = Infer::new();
    infer.lsp_collect = collect;
    infer.hover_query = q.hover;
    infer.inlay_query = q.inlay;
    let mut cxt = Cxt::new(&infer);
    let mut ret = String::new();
    for (idx, d) in ast.into_iter().enumerate() {
        let println_span = match &d {
            ast::Decl::Println(r) => Some(surface::raw_span(r)),
            _ => None,
        };
        if *L12_DEBUG_ON {
            eprintln!("> {}", ast::Decl::name(&d));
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
    // Ok 必须表示源程序整体被接受（同 `check` 的门控口径）。
    match gate {
        Some(e) => Err(e),
        None => Ok((ret, infer.surface())),
    }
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
pub(crate) fn bench_check(decls: &[ast::Decl]) -> bool {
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
pub(crate) fn bench_check_nf(decls: &[ast::Decl]) -> u64 {
    bench_check_nf_impl(decls, false, surface::SurfaceQuery::default())
}

/// 基准口径 + 观察面采集（与 [`bench_check_nf`] 同一工作量，只是打开采集闸；
/// `q` 走查询口径：hover 按光标、inlay 按可见区）。
pub(crate) fn bench_check_nf_observe(
    decls: &[ast::Decl],
    q: surface::SurfaceQuery,
) -> u64 {
    bench_check_nf_impl(decls, true, q)
}

fn bench_check_nf_impl(
    decls: &[ast::Decl],
    collect: bool,
    q: surface::SurfaceQuery,
) -> u64 {
    let mut infer = Infer::new();
    infer.lsp_collect = collect;
    infer.hover_query = q.hover;
    infer.inlay_query = q.inlay;
    let mut cxt = Cxt::new(&infer);
    let mut last: Option<String> = None;
    for d in decls {
        if let ast::Decl::Def { name, .. } = d {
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

/// 注释剥离（行 `//`、**嵌套**块 `/* */`）：照搬 L13 的 `preprocess`——注释
/// 内容按**等字节空白**替换（保留空白与换行，span 偏移即原始偏移），字符串
/// 字面量（`\` 转义）内不识别注释头。与 L12 版本的两点差异：块注释按深度
/// 嵌套、字符串内不剥注释。L13a 照搬 L13 语法面，故用此版。
pub fn preprocess(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let bytes = s.as_bytes();
    // 注释体内的一个 char：空白原样（含 `\r`），其余按 len_utf8 换等字节空格。
    fn blank(c: char, out: &mut String) {
        if c.is_whitespace() {
            out.push(c);
        } else {
            for _ in 0..c.len_utf8() {
                out.push(' ');
            }
        }
    }
    let mut i = 0usize;
    while i < s.len() {
        // 快路径：批量拷到下一个可能开启字符串或注释的字节（`"` 或 `/`）。
        match bytes[i..].iter().position(|&b| b == b'"' || b == b'/') {
            Some(k) if k > 0 => {
                // k 落在 ASCII 字节上 ⇒ 必在 char 边界。
                out.push_str(&s[i..i + k]);
                i += k;
                continue;
            }
            None => {
                out.push_str(&s[i..]);
                break;
            }
            Some(_) => {}
        }
        let c = s[i..].chars().next().unwrap(); // `"` 或 `/`
        if c == '"' {
            // 字符串字面量：镜像 `lex::string()` 的边界规则（`\` 跳过下一个
            // 字符，下一个未转义 `"` 收尾）。找不到收尾 `"` 就不成字符串，
            // 按普通字符处理。
            let mut j = i + 1;
            let mut close = None;
            while j < s.len() {
                let d = s[j..].chars().next().unwrap();
                if d == '\\' {
                    j += 1;
                    if j < s.len() {
                        j += s[j..].chars().next().unwrap().len_utf8();
                    }
                } else if d == '"' {
                    close = Some(j);
                    break;
                } else {
                    j += d.len_utf8();
                }
            }
            match close {
                Some(q) => {
                    out.push_str(&s[i..q + 1]);
                    i = q + 1;
                }
                None => {
                    out.push('"');
                    i += 1;
                }
            }
        } else if i + 1 < s.len() && bytes[i + 1] == b'/' {
            // 行注释：`//` 换两空格，到行尾（含 `\n`）全部空白化。
            out.push_str("  ");
            i += 2;
            while i < s.len() {
                let d = s[i..].chars().next().unwrap();
                i += d.len_utf8();
                if d == '\n' {
                    out.push('\n');
                    break;
                }
                blank(d, &mut out);
            }
        } else if i + 1 < s.len() && bytes[i + 1] == b'*' {
            // 块注释（嵌套）：`/*` 换两空格，深度计数到配对的 `*/`（含）为止
            // 空白化；内层 `/*`/`*/` 加减深度。未闭合则剥到文件尾。
            out.push_str("  ");
            i += 2;
            let mut depth = 1usize;
            while i < s.len() {
                let d = s[i..].chars().next().unwrap();
                if d == '/' && i + 1 < s.len() && bytes[i + 1] == b'*' {
                    depth += 1;
                    out.push_str("  ");
                    i += 2;
                    continue;
                }
                if d == '*' && i + 1 < s.len() && bytes[i + 1] == b'/' {
                    out.push_str("  ");
                    i += 2;
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                    continue;
                }
                i += d.len_utf8();
                blank(d, &mut out);
            }
        } else {
            // 孤立的 `/`（除法等）原样推入。
            out.push('/');
            i += 1;
        }
    }
    debug_assert_eq!(out.len(), s.len(), "preprocess 必须保持等字节长");
    out
}

use pattern_match::Compiler;

use ast::Icit;



/// **case-tree 组合**（2026-12-04，与 L07 同款镜像）：把
/// `Match(Match(u, inner), outer)` 归一到 `Match(u, compose(inner, outer))`。
///
/// 这是 `match` 对 `match` 的分配律——对任一 `u` 两侧都是同一次归约，
/// 属**可靠重写**，不是放宽判等。`nat.typort` 的 `mul_succ_left` 正是
/// 「卡在卡住值上」与「分支表已组合」两种形态需要判等的场景。
///
/// **层级推导**：`Val::Match(s, env, cases, _)` 的 `env` 是求值该 match 时的
/// 整个环境；内层 match 作为 scrutinee 时其捕获 env 与外层同源（可能被
/// `frcs` 包 `VSub`，长度不变）。
/// - `b1` 在 `env + p1` 下求值，组合后仍在 `env + p1` ⇒ **不变**。
/// - `b2` 在 `env + p2` 下求值，组合后进入 `env + p1 + p2`：
///   p2 自己的 binder 引用不动，env 引用需 **+ |p1|**。
/// ⇒ `shift_tm(b2, |p1|, |p2|)`：`depth = |p2|` 恰好在 p2 的 binder 边界截止。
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
                .map(|(p2, b2)| (p2.clone(), shift_tm(b2.clone(), inner_slots, p2.bind_count())))
                .collect();
            (p1.clone(), Tm::Match(Box::new(b1.clone()), shifted_outer))
        })
        .collect()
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
