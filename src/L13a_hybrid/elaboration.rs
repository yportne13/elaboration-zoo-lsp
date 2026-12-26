use std::rc::Rc;

use crate::{
    list::List,
    parser_lib::{Span, ToSpan},
};
use smol_str::SmolStr;

use super::{
    Closure, Cxt, DeclTm, Error, Infer, Lvl, MetaEntry, MetaVar, PatternDetail, Tm,
    TwProbeEntry, Val,
    cxt::DeclEntry,
    empty_span, lvl2ix,
    parser::syntax::{ClassItem, Decl, Either, Icit, Raw},
    pattern_match::Compiler,
    pretty::pretty_tm,
    surface,
    typeclass::{Assertion, Instance, SynthFailure, SynthOutcome},
    unification::PartialRenaming,
};

/// 调试开关一次读取：`env::var_os` 每次都会锁进程环境（Windows 上 µs 级），
/// 而下面这些判断在 namespace / trait 派发的匹配热路径上（每次绑定、每次
/// 方法候选都要走一次）。与 mod.rs 的 `L12_DEBUG_ON` 同口径：只控制调试
/// 打印，默认全关，不参与任何语义判定。
static NS_DBG_ON: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("L13A_NS_DBG").is_some());
static TW_DBG_ON: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("L13A_TW_DBG").is_some());
/// 临时测量探针（2026-12-26，deferred-dispatch 研究）：记录「不可判定接收者 +
/// 多候选」的派发点、最终接收者类型与候选匹配结果。只打印，不改变任何判定。
static TW_PROBE_ON: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("L13A_TW_PROBE").is_some());

type TraitDefEntry = (
    Vec<(Span<SmolStr>, Raw, Icit)>,
    Vec<bool>,
    Vec<(Span<SmolStr>, Vec<(Span<SmolStr>, Raw, Icit)>, Raw, Option<Raw>)>,
);

/// 声明期 TraitDecl / ImplDecl 失败时的 `Infer` 侧表快照。Cxt 由调用方丢弃天然回滚，
/// 但 trait 字典/实例表挂在 `Infer` 上，多错继续模式下必须显式撤销本声明写入的副作用。
pub(crate) struct TraitSideSnapshot {
    keys_ci: Vec<String>,
    lens_ci: Vec<usize>,
    tname_class: Option<Vec<Instance>>,
    keys_td: Vec<String>,
    td: Option<TraitDefEntry>,
    to: Option<Vec<bool>>,
    ta: Option<Vec<(SmolStr, Option<Raw>)>>,
    ts: Option<Vec<String>>,
}

impl TraitSideSnapshot {
    pub(crate) fn capture(infer: &Infer, tname: &str) -> Self {
        let (keys_ci, lens_ci): (Vec<_>, Vec<_>) = infer
            .trait_solver
            .class_instances
            .iter()
            .map(|(k, v)| (k.clone(), v.len()))
            .unzip();
        Self {
            keys_ci,
            lens_ci,
            tname_class: infer.trait_solver.class_instances.get(tname).cloned(),
            keys_td: infer.trait_definition.keys().cloned().collect(),
            td: infer.trait_definition.get(tname).cloned(),
            to: infer.trait_out_param.get(tname).cloned(),
            ta: infer.trait_assoc.get(tname).cloned(),
            ts: infer.trait_supertraits.get(tname).cloned(),
        }
    }

    pub(crate) fn restore(self, infer: &mut Infer, tname: &str) {
        infer.trait_solver.class_instances.retain(|k, _| self.keys_ci.iter().any(|ok| ok == k));
        for (k, len) in self.keys_ci.iter().zip(self.lens_ci.iter()) {
            if let Some(v) = infer.trait_solver.class_instances.get_mut(k) {
                v.truncate(*len);
            }
        }
        match self.tname_class {
            Some(v) => { infer.trait_solver.class_instances.insert(tname.to_owned(), v); }
            None => { infer.trait_solver.class_instances.remove(tname); }
        }
        Rc::make_mut(&mut infer.trait_definition).retain(|k, _| self.keys_td.iter().any(|ok| ok == k));
        match self.td {
            Some(x) => { Rc::make_mut(&mut infer.trait_definition).insert(tname.to_owned(), x); }
            None => { Rc::make_mut(&mut infer.trait_definition).remove(tname); }
        }
        match self.to {
            Some(x) => { Rc::make_mut(&mut infer.trait_out_param).insert(tname.to_owned(), x); }
            None => { Rc::make_mut(&mut infer.trait_out_param).remove(tname); }
        }
        match self.ta {
            Some(x) => { Rc::make_mut(&mut infer.trait_assoc).insert(tname.to_owned(), x); }
            None => { Rc::make_mut(&mut infer.trait_assoc).remove(tname); }
        }
        match self.ts {
            Some(x) => { Rc::make_mut(&mut infer.trait_supertraits).insert(tname.to_owned(), x); }
            None => { Rc::make_mut(&mut infer.trait_supertraits).remove(tname); }
        }
    }
}

/// `t` 是否在 `depth` 层局部 binder 之下仍引用环境槽 `target`（当前 Pi 的
/// 参数在槽 0）。构造子 telescope 用它判断「这个 binder 的值是否可能进入
/// 后续字段类型」：返回 `false` 时可以安全地传占位值而不求值真实接收者字段。
/// 所有 binder 形态都按实际消耗的槽数加深，宁保守勿漏报。
fn tm_uses_env_slot(t: &Tm, target: u32, depth: u32) -> bool {
    let hit = |ix: u32| ix == target.saturating_add(depth);
    match t {
        Tm::Var(ix) => hit(ix.0),
        Tm::Decl(_) | Tm::U(_) | Tm::Meta(_) | Tm::LiteralType | Tm::LiteralIntro(_) | Tm::Prim(_) => false,
        Tm::Obj(h, _) | Tm::AppPruning(h, _) => tm_uses_env_slot(h, target, depth),
        Tm::App(f, a, _) => {
            tm_uses_env_slot(f, target, depth) || tm_uses_env_slot(a, target, depth)
        }
        Tm::Lam(_, _, b) => tm_uses_env_slot(b, target, depth + 1),
        Tm::Pi(_, _, a, b) => {
            tm_uses_env_slot(a, target, depth) || tm_uses_env_slot(b, target, depth + 1)
        }
        Tm::Let(_, ty, v, b) => {
            tm_uses_env_slot(ty, target, depth)
                || tm_uses_env_slot(v, target, depth)
                || tm_uses_env_slot(b, target, depth + 1)
        }
        Tm::Sum(_, ps, _) => ps.iter().any(|(_, v, ty, _)| {
            tm_uses_env_slot(v, target, depth) || tm_uses_env_slot(ty, target, depth)
        }),
        Tm::SumCase { typ, datas, .. } => {
            tm_uses_env_slot(typ, target, depth)
                || datas.iter().any(|(_, v, _)| tm_uses_env_slot(v, target, depth))
        }
        Tm::Match(s, cases) => {
            tm_uses_env_slot(s, target, depth)
                || cases.iter().any(|(p, b)| {
                    tm_uses_env_slot(b, target, depth + p.bind_count())
                })
        }
    }
}
/// 取 Raw 的**类型头**名字：`Vec` / `Vec[T]` / `Vec[T] len` 都给出 `Vec`。
fn raw_head_name(r: &Raw) -> Option<SmolStr> {
    match r {
        Raw::Var(n) => Some(n.data.clone()),
        Raw::App(h, ..) => raw_head_name(h),
        _ => None,
    }
}

/// Tuple-arity of a name like `Tuple2` (sans `.mk` suffix); None if the name
/// is not a builtin tuple type name.
fn tuple_n_arity(name: &str) -> Option<usize> {
    let digits = name.strip_prefix("Tuple")?;
    if digits.is_empty() || !digits.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    digits.parse().ok()
}

/// True when `head` is the function part of a tuple literal construction
/// `TupleN.mk e0 … en`: either the parser sugar `(e0, …)` (a `Raw::Var`
/// named `TupleN.mk`) or an explicit `TupleN.mk` member access.  Used to give
/// each tuple element its own hover-table entry (L13 观察面同口径).
fn is_tuple_mk_head(head: &Raw) -> bool {
    let mut cur = head;
    loop {
        match cur {
            Raw::App(f, _, _) => cur = f.as_ref(),
            _ => break,
        }
    }
    match cur {
        Raw::Var(n) => n
            .data
            .strip_suffix(".mk")
            .and_then(tuple_n_arity)
            .is_some(),
        Raw::Obj(base, m) if m.data == "mk" => {
            let mut cur = base.as_ref();
            loop {
                match cur {
                    Raw::App(f, _, _) => cur = f.as_ref(),
                    _ => break,
                }
            }
            matches!(cur, Raw::Var(n) if tuple_n_arity(&n.data).is_some())
        }
        _ => false,
    }
}

/// 一级结构匹配：`pat` 是**类型表达式求值后的值**（内含 impl 参数的 `Rigid`），
/// `goal` 是具体类型值。把 `Rigid(lvl)` 解进 `subst`；其余按 `Sum`/`SumCase`/`Pi`/`U`
/// 同构比较。失败即不匹配（绝不回退成猜测）。
fn match_val_pat(pat: &Val, goal: &Val, subst: &mut rustc_hash::FxHashMap<u32, Val>) -> bool {
    // **只在顶层**把构造子值归一成它的族类型（GADT 分支里的接收者 `xs.foldl`，
    // `recv_ty` 是 `SumCase`、族是 `Sum`）。
    //
    // 递归比较**绝不能**做这个归一：`UInt[4]` 的参数槽里存的是构造子值 `4`，
    // 展开成 `typ = Nat` 后，模式侧的 `width: Rigid` 就会被绑成 `Nat`
    // ⇒ `width := Nat` ⇒ `that : UInt[Nat]` ⇒ `UInt[Nat] == UInt[4]`
    //（hdl-misc-io 的 `bcdAddDigit` / `a +^ b` 就是这样炸的）。
    if let Val::SumCase { typ, .. } = goal {
        return match_val_pat_inner(pat, typ, subst);
    }
    if let Val::SumCase { typ, .. } = pat {
        return match_val_pat_inner(typ, goal, subst);
    }
    match_val_pat_inner(pat, goal, subst)
}

/// 递归比较本体：**不**把构造子值展开成族类型（见 [`match_val_pat`] 的注释）。
fn match_val_pat_inner(pat: &Val, goal: &Val, subst: &mut rustc_hash::FxHashMap<u32, Val>) -> bool {
    match (pat, goal) {
        (Val::Rigid(l, sp), _) if sp.is_empty() => match subst.get(&l.0) {
            Some(bound) => vals_same(bound, goal),
            None => {
                if *NS_DBG_ON {
                    eprintln!("[mvp] bind lvl {} := {:?}", l.0, goal);
                }
                subst.insert(l.0, goal.clone());
                true
            }
        },
        (Val::U(a), Val::U(b)) => a == b,
        (Val::Sum(n1, ps1, _), Val::Sum(n2, ps2, _)) => {
            n1.data == n2.data
                && ps1.len() == ps2.len()
                && ps1
                    .iter()
                    .zip(ps2.iter())
                    .all(|((_, v1, _, _), (_, v2, _, _))| match_val_pat_inner(v1, v2, subst))
        }
        (Val::Pi(_, _, d1, _), Val::Pi(_, _, d2, _)) => match_val_pat_inner(d1, d2, subst),
        (a, b) => vals_same(a, b),
    }
}

/// 匹配中「同一刚性变量再次出现」时的同构校验（不做额外归约）。
fn vals_same(a: &Val, b: &Val) -> bool {
    match (a, b) {
        (Val::U(x), Val::U(y)) => x == y,
        (Val::Rigid(x, xs), Val::Rigid(y, ys)) => x == y && xs.len() == ys.len(),
        (Val::Sum(n1, p1, _), Val::Sum(n2, p2, _)) => {
            n1.data == n2.data
                && p1.len() == p2.len()
                && p1
                    .iter()
                    .zip(p2.iter())
                    .all(|((_, a, _, _), (_, b, _, _))| vals_same(a, b))
        }
        (Val::SumCase { case_name: c1, .. }, Val::SumCase { case_name: c2, .. }) => c1.data == c2.data,
        _ => false,
    }
}

/// 不可判定接收者派发的确定性候选搜索（docs/l13a-deferred-dispatch.md §4 修订）。
///
/// 问题：接收者类型是未解 meta（`cong` 一类高阶函数的 λ 域）时，多个 trait 声明
/// 同名方法、实例匹配谓词对未解 meta 没有区分力（探针 `L13A_TW_PROBE` 实测），
/// 按收集序取第一个候选会让**候选收集顺序（哈希序）决定成败**。
///
/// 机制：把「选哪个候选」变成一次**有界、确定序、且被完整类型检查验证的搜索**。
/// 首次尝试按 trait 名的字典序取首个候选；若这次尝试使整个 def 检查失败，回滚到
/// def 起始的 meta/全局/观察面状态，只把最后一个派发点换到下一个候选（深度优先），
/// 直到某次尝试通过（= 该项被完整检查过，接收者类型必然与所选候选相容）或候选
/// 枚举/尝试预算耗尽。候选序只由 trait 名决定 ⇒ 与收集顺序无关，结果确定。
///
/// 站点按出现序编号；`cands` 记录该站点的排序候选名（尝试之间核对），`chosen`
/// 是本次尝试采用的候选下标。
pub(crate) struct DefSearch {
    sites: Vec<SiteChoice>,
    site_cursor: usize,
    attempts: usize,
}

struct SiteChoice {
    cands: Vec<String>,
    chosen: usize,
}

impl DefSearch {
    pub(crate) fn new() -> Self {
        Self { sites: Vec::new(), site_cursor: 0, attempts: 0 }
    }

    pub(crate) fn begin_attempt(&mut self) {
        self.site_cursor = 0;
    }

    /// 当前尝试在下一个派发站点的选择下标（候选已按 trait 名排序）。
    pub(crate) fn choose(&mut self, cands: &[String]) -> usize {
        let k = self.site_cursor;
        self.site_cursor += 1;
        if k >= self.sites.len() {
            self.sites.push(SiteChoice { cands: cands.to_vec(), chosen: 0 });
            return 0;
        }
        let s = &mut self.sites[k];
        if s.cands != cands {
            // 候选集合在不同尝试间可变（前一个选择改变了实例求解结果）：以本次的
            // 排序列表为准，越界下标回落到 0（预算保证搜索有界）。
            s.cands = cands.to_vec();
            if s.chosen >= cands.len() {
                s.chosen = 0;
            }
        }
        s.chosen.min(cands.len().saturating_sub(1))
    }

    /// 深度优先推进：把最后站点的候选换到下一个；该站点枚举完则回退上一层
    /// （更深层站点在下次尝试里重新从首个候选枚举）。返回 false = 枚举穷尽。
    pub(crate) fn advance(&mut self) -> bool {
        let mut k = self.sites.len();
        while k > 0 {
            k -= 1;
            if self.sites[k].chosen + 1 < self.sites[k].cands.len() {
                self.sites[k].chosen += 1;
                self.sites.truncate(k + 1);
                return true;
            }
        }
        false
    }
}

/// 一次 def 尝试的 Infer 侧状态水位：重试前必须回到这里，否则上一次尝试的残留
/// （meta 解、诊断累积、观察面条目、检查期全局写入）会污染下一次尝试，使搜索不再
/// 等价于「用另一组候选重跑同一个 def」。`mutable_map` 整表快照是必要的：
/// 声明期求值/检查都可能写全局（ModuleRegistry 等，FIRST-WINS 语义），且
/// `check_globals_restore` 对 CheckIssues/ModuleSigs 的**保留通道**本意是给同一轮
/// 的观察面用，重试时必须把整表恢复到尝试前（第 2 次尝试会重新产生正确副作用）。
struct DefAttemptSnap {
    meta: super::MetaSnapshot,
    mutable_map: rustc_hash::FxHashMap<SmolStr, Val>,
    accumulated_errors: usize,
    hover_table: usize,
    completion_table: usize,
    inlay_hint_table: usize,
    println_spans: usize,
}

/// def 派发搜索的尝试上限（诚实的有界防御）：派发点 ≥2 时枚举空间可能指数，
/// 超过上限按第 1 次（规范序首个候选）的错误报告——搜索没走完，绝不静默当成成功。
const DEF_SEARCH_MAX_ATTEMPTS: usize = 8;
impl Infer {
    /// 该类型是不是 `BindingName`（隐式参数由**编译器合成**，不造元变量）。
    fn is_binding_name_ty(&self, decl: &crate::L13a_hybrid::cxt::Decls, a: &Val) -> bool {
        match self.force(decl, a.clone()) {
            Val::Sum(name, ..) => name.data == "BindingName",
            Val::Decl(n, sp) => n == "BindingName" && sp.is_empty(),
            _ => false,
        }
    }

    fn insert_go(&mut self, cxt: &Cxt, t: Tm, va: Val) -> Result<(Tm, Val), Error> {
        match self.force(cxt.decl(), va) {
            Val::Pi(_, Icit::Impl, a, b) => {
                // **BindingName 隐参合成**（L13 `insert_go` 同款）：
                // 这类隐参不是「待求解的未知量」，而是「当前 let/字段绑定名」——
                // 造元变量会让 `create[8]` 的类型停在 `Π(bn: BindingName) → …`，
                // 后续 `.tree` 投影到函数类型上（`has no object tree`）。
                // 名字取 `self.binding_name`（无绑定名时空串，与 L13 同口径）。
                if self.is_binding_name_ty(cxt.decl(), &a) {
                    let name_str = self.binding_name.clone().unwrap_or_else(|| SmolStr::new(""));
                    // 构造子键可能是双重限定名（`.BindingName.mk`）；确定性选择
                    let mk_key = if cxt.decl().contains_key("BindingName.mk") {
                        SmolStr::new("BindingName.mk")
                    } else {
                        cxt.decl()
                            .keys()
                            .filter(|k| k.ends_with(".BindingName.mk"))
                            .min_by(|x, y| x.as_str().cmp(y.as_str()))
                            .cloned()
                            .unwrap_or_else(|| SmolStr::new("BindingName.mk"))
                    };
                    let bn_tm = Tm::App(
                        Box::new(Tm::Decl(mk_key)),
                        Box::new(Tm::LiteralIntro(empty_span(name_str.to_string()))),
                        Icit::Expl,
                    );
                    let bn_val = self.eval(cxt.decl(), &cxt.env, &bn_tm);
                    return self.insert_go(
                        cxt,
                        Tm::App(Box::new(t), Box::new(bn_tm), Icit::Impl),
                        self.closure_apply(cxt.decl(), &b, bn_val),
                    );
                }
                let m = self.fresh_meta(cxt.decl(), cxt, (*a).clone());
                let mv = self.eval(cxt.decl(), &cxt.env, &m);
                self.insert_go(
                    cxt,
                    Tm::App(Box::new(t), Box::new(m), Icit::Impl),
                    self.closure_apply(cxt.decl(), &b, mv),
                )
            }
            va => Ok((t, va)),
        }
    }

    fn insert_t(&mut self, cxt: &Cxt, act: Result<(Tm, Val), Error>) -> Result<(Tm, Val), Error> {
        act.and_then(|(t, va)| self.insert_go(cxt, t, va))
    }

    /// 隐式参数插入；如果项本身已经是隐式 λ 则不再插入（用户显式给出了隐式参数）。
    pub(crate) fn insert(&mut self, cxt: &Cxt, act: Result<(Tm, Val), Error>) -> Result<(Tm, Val), Error> {
        act.and_then(|x| match x {
            (t @ Tm::Lam(_, Icit::Impl, _), va) => Ok((t, va)),
            (t, va) => self.insert_t(cxt, Ok((t, va))),
        })
    }

    fn insert_until_go(
        &mut self,
        cxt: &Cxt,
        name: Span<SmolStr>,
        t: Tm,
        va: Val,
    ) -> Result<(Tm, Val), Error> {
        match self.force(cxt.decl(), va) {
            Val::Pi(x, Icit::Impl, a, b) => {
                if x.data == name.data {
                    Ok((t, Val::Pi(x, Icit::Impl, a, b)))
                } else {
                    let m = self.fresh_meta(cxt.decl(), cxt, (*a).clone());
                    let mv = self.eval(cxt.decl(), &cxt.env, &m);
                    self.insert_until_go(
                        cxt,
                        name,
                        Tm::App(Box::new(t), Box::new(m), Icit::Impl),
                        self.closure_apply(cxt.decl(), &b, mv),
                    )
                }
            }
            _ => Err(Error::new(format!("no named implicit arg {}", name.data))),
        }
    }

    fn insert_until_name(
        &mut self,
        cxt: &Cxt,
        name: Span<SmolStr>,
        act: Result<(Tm, Val), Error>,
    ) -> Result<(Tm, Val), Error> {
        act.and_then(|(t, va)| self.insert_until_go(cxt, name, t, va))
    }

    /// 记下「这个 meta 来自源码 `_`」：`fresh_meta` 的返回值可能是
    /// `AppPruning(Meta(m), _)`（普通路径）或 `Meta(m)`（trait 立即求解路径）。
    ///
    /// 同时抓一份 detached (cxt, 期望类型) 给 canonical quickfix 的惰性搜索：
    /// 这里 cxt 仍是合法的（之后 unwind 会改它的 name trail，所以只存副本）。
    fn mark_hole_meta(&mut self, t: &Tm, cxt: &Cxt, oty: &Val) {
        let mut hole = None;
        let mut cur = t;
        loop {
            match cur {
                Tm::AppPruning(inner, _) => cur = inner,
                Tm::Meta(m) => {
                    if let Some(slot) = self.meta_hole.get_mut(m.0 as usize) {
                        if !*slot {
                            *slot = true;
                            self.hole_meta_count += 1;
                        }
                    }
                    hole = Some(*m);
                    break;
                }
                _ => break,
            }
        }
        if let Some(m) = hole {
            if self.quickfix_collect {
                // 不持有 decl Rc 的轻快照：否则下一个 def 的 `decl_insert_mut`
                // 会因强计数 >1 深拷整张 decl 表（见 `detached_snapshot_without_decl`）。
                // 未解洞错误分支取用时会用同一个 def 的 `cxt.decl` 补回。
                self.meta_search
                    .entry(m.0)
                    .or_insert_with(|| (cxt.detached_snapshot_without_decl(), oty.clone()));
            }
        }
    }

    pub fn check(&mut self, cxt: &Cxt, t: Raw, a: Val) -> Result<Tm, Error> {
        // 统一位置兜底：类型错误先由最内层 check/infer_expr 记下源码 span；
        // 生成/脱糖节点可能没有源码区间，此时沿用外层（例如赋值语句）的 span。
        let sp = if self.source_path_id.is_some() {
            surface::raw_span_pref(&t, self.source_path_id)
        } else {
            empty_span(())
        };
        let has = sp.end_offset > sp.start_offset;
        let saved = self.current_span;
        if has {
            self.current_span = Some(sp);
        }
        let res = self.check_inner(cxt, t, a);
        self.current_span = saved;
        res.map_err(|e| e.with_span_if_none(if has { Some(sp) } else { saved }))
    }

    /// `Raw::Let` 的检查体（从 `check_inner` 抽出，2026-12-26）：调用方负责在进入前
    /// 设置 `self.binding_name` 并在返回后写回；体内可自由调用 `&mut self` 的方法。
    fn check_let(
        &mut self,
        cxt: &Cxt,
        x: Span<SmolStr>,
        a: Box<Raw>,
        t: Box<Raw>,
        u: Box<Raw>,
        a_prime: Val,
    ) -> Result<Tm, Error> {
        let decl = cxt.decl();
        let a_is_hole = matches!(a.as_ref(), Raw::Hole(_));
                let (a_checked, va, t_checked, vt) = if matches!(a.as_ref(), Raw::Hole(_)) {
                    // 无注解 let **且值是 match**（2026-12-09，旧 L13a 修法回移植）：
                    // match 只能在 check 模式编译（分支体要有期望类型），而 let 没有注解
                    // 可查——造一个 fresh meta 当绑定类型、用 check 模式编译值。
                    // hdl-core 的 `let newAcc = match acc { … };` 与 prelude 其它同形 let 靠这条。
                    if matches!(t.as_ref(), Raw::Match(..)) {
                        let a_ty = self.fresh_meta(decl, cxt, Val::U(0));
                        let va = self.eval(decl, &cxt.env, &a_ty);
                        let t_checked = self.check(cxt, *t, va.clone())?;
                        let vt = self.eval(decl, &cxt.env, &t_checked);
                        (a_ty, va, t_checked, vt)
                    } else {
                    // 无类型注解的 let：直接推导 t 的类型，避免为 binder 造一个
                    // 闭合 meta。fresh_meta 的 close_ty 在 n 层嵌套 let 的 hole
                    // 链上是 O(n²)（每层都重建整条 Locals 的 Pi/Let 类型）；
                    // 深 let 探针 n=1000 从 ~168ms 降到 ~2.4ms。
                    let rhs_span = if self.source_path_id.is_some() {
                        surface::raw_span_pref(&t, self.source_path_id)
                    } else {
                        empty_span(())
                    };
                    let (t_checked, ty) = self.infer_expr(cxt, *t)?;
                    // 无注解 let 同样要补**尾部隐式参数**：let _ = y := a 的方法
                    // 签名是 := [T] (that: T) [_into_T: Into[T][Self]] —— where
                    // 约束脱糖成显式参数之后的隐式 Π；直接 infer_expr 会停在
                    // Π _into_T → Unit，既丢掉字典实参、方法体也永不执行（HDL 的
                    // := 驱动语句全部无效）。insert 在最终类型上继续填隐式尾参；
                    // 显式注解 let 走 check 时本来就会做。
                    // insert 发生在 infer_expr 的 span 恢复之后：这里显式把
                    // current_span 设回 RHS 的 span，事故定位才落在赋值表达式。
                    let saved_span = self.current_span;
                    if rhs_span.end_offset > rhs_span.start_offset {
                        self.current_span = Some(rhs_span);
                    }
                    let inserted = self.insert(cxt, Ok((t_checked, ty)));
                    self.current_span = saved_span;
                    let (t_checked, ty) = inserted?;
                    // 无注解 let 的推断类型**不物化为 Tm**（L07/L08 同款，2026-11-23）：
                    // 该 Tm 只被 `close_ty` 拼进 meta 类型的 `Tm::Let`，`eval(Tm::Let)` 不读它，
                    // `prune_ty`/`lams` 只在值层 Π 上工作，显示层用名字表的值——是死代码。
                    // 物化会把 2^n 的类型树写成项。占位 `Tm::U` 永不求值/打印。
                    let a_checked = Tm::U(0);
                    let vt = self.eval(decl, &cxt.env, &t_checked);
                    (a_checked, ty, t_checked, vt)
                    }
                } else {
                    let a_checked = self.check_ty(cxt, *a)?;
                    let va = self.eval(decl, &cxt.env, &a_checked);
                    let t_checked = self.check(cxt, *t, va.clone())?;
                    let vt = self.eval(decl, &cxt.env, &t_checked);
                    (a_checked, va, t_checked, vt)
                };
                // 观察面：let 绑定名定义处 hover；无注解 let 补推断类型 inlay
                // （与 L13 `check` Raw::Let / `infer_expr` Raw::Let 同口径）。
                if self.lsp_collect {
                    if a_is_hole && !self.is_macro_template_span(&x) {
                        self.push_inlay_hint(cxt, x.to_span().end_offset, va.clone());
                    }
                    self.push_hover(cxt, x.to_span(), x.to_span(), va.clone());
                }
                let u_checked = self.check(
                    &cxt.define(x.clone(), Rc::new(t_checked.clone()), vt, Rc::new(a_checked.clone()), va),
                    *u,
                    a_prime,
                )?;
                Ok(Tm::Let(
                    x,
                    Box::new(a_checked),
                    Box::new(t_checked),
                    Box::new(u_checked),
                ))
    }

    fn check_inner(&mut self, cxt: &Cxt, t: Raw, a: Val) -> Result<Tm, Error> {
        let decl = cxt.decl();
        match (t, self.force(decl, a)) {
            // λ 检查：命名隐式 `[x = e]` 对准同名隐式 Π；显式对显式
            (Raw::Lam(x, i, t), Val::Pi(x_t, i_t, a, b_closure))
                if (i_t == Icit::Impl && matches!(&i, Either::Name(n) if n == &x_t))
                    || i == Either::Icit(i_t) =>
            {
                let body = self.check(
                    &cxt.bind(x.clone(), Rc::new(self.quote(decl, cxt.lvl, (*a).clone())), (*a).clone()),
                    *t,
                    self.closure_apply(decl, &b_closure, Val::vvar(cxt.lvl)),
                )?;
                Ok(Tm::Lam(x, i_t, Rc::new(body)))
            }
            // 非 λ 项 against 隐式 Π：插入一个隐式绑定器
            (t, Val::Pi(x, Icit::Impl, a, b_closure)) => {
                let body = self.check(
                    &cxt.new_binder(super::tmspan(&x), Rc::new(self.quote(decl, cxt.lvl, (*a).clone()))),
                    t,
                    self.closure_apply(decl, &b_closure, Val::vvar(cxt.lvl)),
                )?;
                Ok(Tm::Lam(super::tmspan(&x), Icit::Impl, Rc::new(body)))
            }
            // let
            (Raw::Let(x, a, t, u), a_prime) => {
                // 绑定名上下文：进入前设置 `binding_name`（隐式 `BindingName` 据此合成），
                // 检查体整体抽到 `check_let`，返回后**安全写回**。
                // 旧的 `*mut Option<SmolStr>` Drop guard 是为了在体内调用 `&mut self`
                // 时避免借用冲突而用的裸指针（对 `&mut self` 的别名写指针是 UB 边缘写法）；
                // 抽出方法后借用天然结束，不需要 unsafe。panic 路径不再恢复——infer 每文件
                // 一份，panic 已终止该文件 elaboration，不会污染后续声明。
                let saved_bn = self.binding_name.replace(x.data.clone());
                let res = self.check_let(cxt, x, a, t, u, a_prime);
                self.binding_name = saved_bn;
                res
            }
            // 洞
            (Raw::Hole(_), a) => {
                // 观察面：期望类型已知（无未解 meta）时补一条 inlay；洞没有源码
                // span，锚点退到当前最内层 binder 尾（顶层 def 体 ⇒ 0）。
                if self.lsp_collect {
                    let pos = if cxt.lvl.0 > 0 {
                        self.local_binder_span(cxt, cxt.lvl - 1).end_offset
                    } else {
                        0
                    };
                    self.push_inlay_hint(cxt, pos, a.clone());
                }
                let search_ty = a.clone();
                let tm = self.fresh_meta(decl, cxt, a);
                self.mark_hole_meta(&tm, cxt, &search_ty);
                Ok(tm)
            }
            // match：编译 + 逐分支检查
            (Raw::Match(expr, clauses), expected) => {
                let scrut_span = if self.source_path_id.is_some() {
                    surface::raw_span_pref(&expr, self.source_path_id)
                } else {
                    empty_span(())
                };
                let (tm, typ) = self.infer_expr(cxt, *expr)?;
                let mut compiler = Compiler::new();
                compiler
                    .compile(self, typ, tm.clone(), &clauses, cxt, expected)
                    .map_err(|e| {
                        // 覆盖检查（缺构造子）的错误没有具体模式 span：与 L13 同口径
                        // 指到 scrutinee；已带更具体 span（分支不可达 / 臂体错）的保留。
                        if scrut_span.end_offset > scrut_span.start_offset {
                            e.with_span_if_none(Some(scrut_span))
                        } else {
                            e
                        }
                    })?;
                Ok(Tm::Match(Box::new(tm), compiler.pats))
            }
            // 期望类型定向的投影派发（2026-12-09，旧 L13a 修法回移植）：
            // `x.into : UInt[vw]` 这类「out 参数由期望类型决定」的投影，靠 infer 模式
            // 选实例会先命中兜底（`impl[T] Into[T] for T`）⇒ 结果类型是 Self，与期望不等。
            // 这里把期望类型作为提示交给 trait_wrap；没有合格实例时退回无提示路径。
            (Raw::Obj(x, f), expected) => {
                let saved = self.out_hint.replace((f.data.clone(), expected.clone()));
                let inferred = self.infer_expr(cxt, Raw::Obj(x, f));
                self.out_hint = saved;
                let (t_inferred, inferred_type) = self.insert(cxt, inferred)?;
                self.unify_catch(decl, cxt, expected, inferred_type)?;
                Ok(t_inferred)
            }
            // 一般情形：推断 + 合一
            (t, expected) => {
                let x = self.infer_expr(cxt, t);
                let (t_inferred, inferred_type) = self.insert(cxt, x)?;
                self.unify_catch(decl, cxt, expected, inferred_type)?;
                Ok(t_inferred)
            }
        }
    }

    /// 类型注解的 universe 检查（`Type N` 分层宇宙）：推断注解项，要求其
    /// 类型是 `Val::U(u)` 并返回层级 u。未解 meta 的类型按 L09 规则解为
    /// `U(0)`（空 spine 直接解；非空 spine 经带 occurs 的 rename 造 λ 解）。
    /// `def`/`enum` 类型、`let` 注解、Π 的域与余域都走这里。
    pub fn check_universe(&mut self, cxt: &Cxt, t: Raw) -> Result<(Tm, u32), Error> {
        // 与 check/infer_expr 同一套位置兜底：「注解不是宇宙」这类错误的源码
        // 位置就是注解本身（L13 `check_universe` 的 t_span 同款）。
        let sp = if self.source_path_id.is_some() {
            surface::raw_span_pref(&t, self.source_path_id)
        } else {
            empty_span(())
        };
        let has = sp.end_offset > sp.start_offset;
        let saved = self.current_span;
        if has {
            self.current_span = Some(sp);
        }
        let res = self.check_universe_inner(cxt, t);
        self.current_span = saved;
        res.map_err(|e| e.with_span_if_none(if has { Some(sp) } else { saved }))
    }

    fn check_universe_inner(&mut self, cxt: &Cxt, t: Raw) -> Result<(Tm, u32), Error> {
        let ann_at = surface::raw_span(&t);
        let ann_src = super::raw_pretty::raw_to_string(&t);
        let x = self.infer_expr(cxt, t);
        let (t_inferred, inferred_type) = self.insert(cxt, x)?;
        match inferred_type {
            Val::U(u) => Ok((t_inferred, u)),
            Val::Flex(m, sp) => {
                let (pren, prune_non_linear) = self
                    .invert(cxt.decl(), cxt.lvl, sp.clone())
                    .map_err(|_| Error::new("invert failed".to_owned()))?;
                let mty = match self.meta[m.0 as usize] {
                    MetaEntry::Unsolved(ref a) => a.clone(),
                    // fuel 窗口：已解 meta 被 force 当未解返回——按预算失败处理
                    _ => return Err(Error::new("when check universe, meta already solved".to_owned())),
                };
                if let Some(pr) = prune_non_linear {
                    self.prune_ty(cxt.decl(), &pr, mty.clone())
                        .map_err(|_| Error::new("prune failed".to_owned()))?;
                }
                if pren.dom.0 == 0 {
                    match self.force(cxt.decl(), mty.clone()) {
                        Val::U(_) => {
                            self.overwrite_meta(m, MetaEntry::Solved(Val::U(0), mty));
                            Ok((t_inferred, 0))
                        }
                        other => {
                            let other = self.force(cxt.decl(), other);
                            Err(Error::new(format!(
                                "meta type {} is not a universe",
                                pretty_tm(
                                    0,
                                    cxt.names(),
                                    &self.quote(cxt.decl(), cxt.lvl, other)
                                )
                            )))
                        }
                    }
                } else {
                    let mut pren = PartialRenaming {
                        occ: Some(m),
                        ..pren
                    };
                    let rhs = self
                        .rename(cxt.decl(), &mut pren, Val::U(0))
                        .map_err(|_| {
                            Error::new("when check universe, try to rename failed".to_owned())
                        })?;
                    let solution = self.eval(
                        cxt.decl(),
                        &List::new(),
                        &self.lams(cxt.decl(), pren.dom, mty.clone(), rhs),
                    );
                    self.overwrite_meta(m, MetaEntry::Solved(solution, mty));
                    Ok((t_inferred, 0))
                }
            }
            _ => {
                // 错误尾注走 pretty 而非 Val 的 Debug 转储——大值树会印出巨量
                // 结构且不可读（这是 L07 elaboration.rs:190-192 写明的原始理由，
                // L09 重写 check_universe 时把机制和理由一起丢了）。前缀
                // "expected universe, got" 被 blackbox 钉住，只改尾部。
                //
                // 尾注补**被检查注解的源位置**：这条错误要回答「哪一段注解被判不是宇宙」，
                // 只印类型值往往看不出是哪个语法节点（`(y: Tuple2) → Type 0` 这类）。
                let at = ann_at;
                Err(Error::new(format!(
                    "expected universe, got {} (annotation `{}` at {}..{})",
                    pretty_tm(0, cxt.names(), &self.quote(cxt.decl(), cxt.lvl, inferred_type)),
                    ann_src,
                    at.start_offset,
                    at.end_offset
                )))
            }
        }
    }

    /// 类型注解检查入口（Def/enum 类型 / let 注解 / Π 域与余域）：
    /// 统一走 [`Self::check_universe`]，返回被检查的注解项。
    fn check_ty(&mut self, cxt: &Cxt, t: Raw) -> Result<Tm, Error> {
        Ok(self.check_universe(cxt, t)?.0)
    }

    /// 持久化入口（保持旧签名/外部调用不变）：浅克隆 `cxt` 后委托给
    /// [`Infer::infer_owned`]。
    pub fn infer(&mut self, cxt: &Cxt, t: Decl) -> Result<(DeclTm, Val, Cxt), Error> {
        self.infer_owned(cxt.clone(), t)
    }

    /// 顺序声明路径入口：接管 `Cxt` 所有权，使 decl 表 `Rc` 强计数为 1，
    /// `decl_insert_mut` 可原地写。旧实现每个 def 先 `clone` 整表再
    /// `make_mut`（强计数恒 2 ⇒ 深拷），在 strchain/global 的 2^(k+1) 个
    /// 顶层 def 上是 O(D²)；改为所有权传递后降至 O(D)（见
    /// `docs/optimal-design/L07-upgrade-bench-2026-11-09.md`）。
    /// 把「已检查的项 + 它的类型」登记进预检查表，返回可嵌进 `Raw` 的索引。
    /// 登记一个**项**（同一上下文里立即使用的实参）。
    pub(crate) fn intern_quoted(&self, tm: Tm, ty: Val) -> u32 {
        let mut q = self.quoted.borrow_mut();
        q.push(super::QEntry::Term(tm, ty));
        let idx = (q.len() - 1) as u32;
        idx
    }

    /// 登记一个**类型值**（可被任意层级的后续声明复用；使用处按当前层级 quote）。
    pub(crate) fn intern_quoted_type(&self, v: Val) -> u32 {
        let mut q = self.quoted.borrow_mut();
        q.push(super::QEntry::Type(v));
        let idx = (q.len() - 1) as u32;
        idx
    }

    /// **声明精化的上下文不变量**：`infer_owned` 返回的上下文与入口**同层级**，
    /// 只有声明表增长。
    ///
    /// 为什么必须这样：各臂在检查方法体/字段时只**临时** bind 参数（impl 参数、
    /// `this`、字段链等），那些层级属于检查本身，不能泄进后续 decl。旧实现把
    /// 检查期上下文原样返回，prelude 每处理一个 `impl` 就 `lvl + 1`，19 个文件
    /// 累积到 ~200 层——于是每个 `fresh_meta` 都带 200 项 pruning spine，
    /// `unify`/`invert` 解不动（07-registers 的 `fuel exhausted`、27-blackbox 的
    /// `lvl2ix` panic、18-utils 的「同形判不等」都是这个根）。
    ///
    /// 实现上只保留最终声明表，层级/环境回退到入口快照（`Cxt::with_decl_from`）。
    pub fn infer_owned(&mut self, cxt: Cxt, t: Decl) -> Result<(DeclTm, Val, Cxt), Error> {
        // **声明精化的上下文不变量**（2026-12-14）：返回的上下文与入口**同层级**，
        // 只有声明表增长。各臂检查方法体时临时 bind 的参数不能泄进后续 decl——
        // 旧实现让 prelude 每处理一个 `impl` 就 `lvl + 1`，累积到 ~200 层，于是每个
        // `fresh_meta` 都带 200 项 pruning spine，`unify`/`invert` 解不动：
        // 07-registers 的 `fuel exhausted`、27-blackbox 的 `lvl2ix` panic、
        // 18-utils 的「同形判不等」同源。
        // `entry` 只保留局部作用域而不持有源 `decl` Rc：否则 `entry` 全程活着会让
        // 每次 `decl_insert_mut` 的 `Rc::make_mut` 看到强计数 >= 2 而深拷整张声明表。
        let entry = cxt.scope_clone_detached_decl();
        // 声明级失败回滚 `Infer` 侧的 trait 表副作用：Cxt 由调用方丢弃即天然回滚，
        // 但 `trait_definition`/`trait_solver.class_instances` 等存在 `Infer` 上——
        // LSP 多错继续模式会在失败后继续检查后续声明，残留幽灵实例或半注册 trait。
        // 只快照/回滚相关键，常规非 trait 声明零成本。
        // 只记录 trait 名键与当前 class_instances 长度（不 clone 任何实例 Vec）：
        // impl_trait_for 只 push 到尾部，new_trait 只动本 trait 键，inherent impl 新建
        // 的 `$inherent$...` 键由 retain 删除即可——每个声明只付 O(#traits) 指针/长度收集。
        let tname_key = match &t {
            Decl::TraitDecl { name, .. } => Some(name.data.to_string()),
            Decl::ImplDecl { trait_name, .. } => Some(trait_name.data.to_string()),
            _ => None,
        };
        let saved_trait_state = tname_key.as_deref().map(|k| TraitSideSnapshot::capture(self, k));
        // 临时测量探针（L13A_TW_PROBE）：本声明期间新增的派发点按水位在收尾报告。
        let tw_base = self.tw_probe.len();
        let tw_name = if *TW_PROBE_ON { t.name() } else { String::new() };
        let res = self.infer_owned_inner(cxt, t);
        if *TW_PROBE_ON && self.tw_probe.len() > tw_base {
            match &res {
                Ok((_, _, out)) => self.tw_probe_report(&out.decl, &tw_name, true, tw_base),
                Err(_) => {
                    let empty = super::cxt::Decls::new();
                    self.tw_probe_report(&empty, &tw_name, false, tw_base)
                }
            }
        }
        let (d, v, out) = match res {
            Ok(x) => x,
            Err(e) => {
                if let (Some(st), Some(tk)) = (saved_trait_state, tname_key.as_deref()) {
                    st.restore(self, tk);
                }
                return Err(e);
            }
        };
        Ok((d, v, entry.with_decl_from(&out)))
    }

    fn infer_owned_inner(&mut self, mut cxt: Cxt, t: Decl) -> Result<(DeclTm, Val, Cxt), Error> {
        // 不可判定接收者有多个候选时，派发不能按收集序决定：进入确定序候选搜索。
        // 预扫描是保守的必要条件（见 `def_body_needs_search`）；普通 def 不付成本。
        // `def_search.is_none()` 保证搜索内的重跑不再递归进入本入口。
        let needs_search = if self.def_search.is_none() {
            if let Decl::Def { body, .. } = &t {
                self.def_body_needs_search(body)
            } else {
                false
            }
        } else {
            false
        };
        if needs_search {
            return self.infer_def_with_search(cxt, t);
        }
        match t {
            // ── #[derive(...)]（缺口特性 #10）：展开 v1 ─────────────────────
            // 能**无歧义**做到的只有一类：trait 的**所有方法都有默认体**、且没有额外
            // 类型参数（Self 之外）。这时「派生」= 生成空 impl，由默认体自动补齐
            // （特性 #11 的机制）。其它情形**明确报错**——不猜、不静默。
            // 结构化派生（如 HDL 的 `#[derive(Bundle)]` 按字段生成 out/in）需要字段级
            // 展开器，属独立工程（见 docs/L12-features-2026-12-11.md §4）。
            Decl::Derive { traits, decl } => {
                if traits.is_empty() {
                    // 空属性列表没有语义，原样透传
                    return self.infer_owned(cxt, *decl);
                }
                let decl_name = decl.name();
                let (_, _, nc) = self.infer_owned(cxt.clone(), *decl)?;
                let mut c = nc;
                for t in traits.iter() {
                    let Some((tparams, _, tms)) =
                        self.trait_definition.get(t.data.as_str()).cloned()
                    else {
                        return Err(Error::new(format!(
                            "derive 的 trait `{}` 未声明（无法派生）",
                            t.data
                        )));
                    };
                    if tparams.len() > 1 {
                        return Err(Error::new(format!(
                            "derive 暂不支持带额外类型参数的 trait `{}`（需要按参数实例化）",
                            t.data
                        )));
                    }
                    if let Some((m, _, _, _)) = tms.iter().find(|(_, _, _, d)| d.is_none()) {
                        return Err(Error::new(format!(
                            "derive 无法派生 `{}`：方法 `{}` 没有默认体（结构化派生器尚未实现）",
                            t.data, m.data
                        )));
                    }
                    let (_, _, nc2) = self.infer_owned(
                        c,
                        Decl::ImplDecl {
                            name: Raw::Var(empty_span(SmolStr::new(decl_name.clone()))),
                            params: Vec::new(),
                            trait_name: t.clone(),
                            trait_params: Vec::new(),
                            methods: Vec::new(),
                            assoc: Vec::new(),
                            statics: Vec::new(),
                            from_class: false,
                            need_create: false,
                        },
                    )?;
                    c = nc2;
                }
                Ok((DeclTm::TraitImpl, Val::U(0), c))
            }
            // ── class（缺口特性 #5）：纯脱糖 ────────────────────────────────
            // 目前是**最小可用**版本，边界写清楚：
            // - 字段**必须标注类型**（Phase A 的「无标注字段靠类型检查器推断」未实现；
            //   `Val → Raw` 没有通用回写路径，需要 L13 的 `Raw::Tm` 式预检查项）。
            // - 不带 trait 头（`class X: Trait` 未支持）。
            // - 方法体里引用字段请写 `this.field`（不做裸字段名捕获重写）。
            // 生成的声明：`enum Name[params] { mk(field: T, …) }`、
            // `def create[params]: Name[params]`（体内按声明序 let 链后 `Name.mk`）、
            // 以及一个 inherent impl（静态方法走限定名，实例方法挂 this）。
            Decl::Class {
                name,
                params,
                traits,
                items,
            } => {
                let mut fields: Vec<(Span<SmolStr>, Raw)> = Vec::new();
                let mut methods: Vec<(Decl, bool)> = Vec::new();
                // **Module 类的隐式 `bn: BindingName`**（L13 Phase A 同款）：
                // `module` 宏展开的类体里成片引用 `bn.name`（`subSignal`/`mkInstanceIfParent`），
                // 而 `bn` 不是类参数、也不是字段——它是 `create` 的隐式参数，
                // 类体求值时必须先在作用域里（否则 `name not in scope: bn`）。
                let has_module = traits.iter().any(|(t, _)| t.data == "Module");
                let mut a_cxt = cxt.clone();
                let mut class_param_vals: Vec<Val> = Vec::new();
                for (pname, pty, _) in params.iter() {
                    let (a_checked, _) = self.check_universe(&a_cxt, pty.clone())?;
                    let a_eval = self.eval(&a_cxt.decl, &a_cxt.env, &a_checked);
                    let q = self.quote(&a_cxt.decl, a_cxt.lvl, a_eval.clone());
                    class_param_vals.push(Val::Rigid(a_cxt.lvl, List::new()));
                    a_cxt = a_cxt.bind(pname.clone(), Rc::new(q), a_eval);
                }
                let mut bn_val: Option<Val> = None;
                if has_module {
                    let bn_ty = Raw::Var(empty_span(SmolStr::new("BindingName")));
                    let (a_checked, _) = self.check_universe(&a_cxt, bn_ty)?;
                    let a_eval = self.eval(&a_cxt.decl, &a_cxt.env, &a_checked);
                    let q = self.quote(&a_cxt.decl, a_cxt.lvl, a_eval.clone());
                    bn_val = Some(Val::Rigid(a_cxt.lvl, List::new()));
                    a_cxt = a_cxt.bind(empty_span(SmolStr::new("bn")), Rc::new(q), a_eval);
                }
                for it in items.iter() {
                    match it {
                        // 类体语句只能含**类参数/全局**的自由变量，不含 `this`：
                        // 它在 `create` 里求值、结果丢弃（见下面的 create 体折叠）。
                        ClassItem::Stmt(_) => {}
                        ClassItem::Field(n, ty, v) => {
                            // **`_` binder 的「字段」其实是语句**：`let _ = y := a + x`
                            // 在 HDL 的 module 展开里成片出现（记录不起作用，只求值丢弃）。
                            // 当字段收下会有两个问题：①`_` 混进记录字段；②无注解字段的类型
                            // 在**外层** cxt 推断，值里引用的先前字段（`y`/`a`/`x`）不在作用域
                            // ⇒ `name not in scope: y`。归成语句后它在 `create` 体里求值——
                            // 那时字段的 let 链已经在外层，可见性正确。
                            if n.data == "_" {
                                // 语句（无名绑定）：不进入 struct 字段，值按声明序
                                // 在 create 体中求值；不要在 create 构造前重排。
                                continue;
                            }
                            match ty {
                            // 标注了类型：直接用（值在 Phase B 的 create 里会再检查一遍）
                            Some(t) => {
                                fields.push((n.clone(), t.clone()));
                                // 注解在 a_cxt 里查（可见先前字段/类参数/bn），并绑定本字段
                                let t_checked = self.check_ty(&a_cxt, t.clone())?;
                                let t_val = self.eval(&a_cxt.decl, &a_cxt.env, &t_checked);
                                let qa = self.quote(&a_cxt.decl, a_cxt.lvl, t_val.clone());
                                a_cxt = a_cxt.bind(n.clone(), Rc::new(qa), t_val);
                            }
                            // **Phase A 推断**（缺口特性 #5 补齐）：以 `Hole` 作期望类型，
                            // 检查字段值让精化器解出它的类型；解出的类型经 force+quote
                            // 回写成 `Tm`，登记进预检查表，生成的 enum 用 `Raw::Quoted(idx)`
                            // 引用它——这样字段类型既不是空洞、也不必要求用户标注。
                            None => {
                                let ty_tm = self.check_ty(&a_cxt, Raw::Hole(empty_span(())))?;
                                let ty_val = self.eval(&a_cxt.decl, &a_cxt.env, &ty_tm);
                                // **未注解字段也要有 binding_name**（L13「字段检查前设
                                // cxt.binding_name」同款）：字段值里的隐式 `BindingName`
                                // （`newUIntInput`/`timeout` 这类工厂）必须合成成**字段名**。
                                // 否则 Phase A 用空串推断类型、Phase B（在 `Raw::Let` 里，
                                // binding_name 已设）用真名字求值 ⇒ 同形不同值
                                // （`TimeoutHandle[[], [3]] == TimeoutHandle[[], [3]]`，18-utils）。
                                let saved_bn = self.binding_name.replace(n.data.clone());
                                // 字段值在这里只做**校验**并解出它的类型（写进 ty_val 的
                                // meta）：检查出的 Tm 不保留，create 体里会按声明序重新
                                // 检查并绑定字段值。
                                // 同一格检查期求值：为算字段类型而执行的 effectful
                                // builtin 写入不得留在全局存储（见 check_globals_restore）。
                                let globals_before = self.check_globals_snapshot();
                                let v_checked = self.check(&a_cxt, v.clone(), ty_val.clone());
                                self.check_globals_restore(globals_before);
                                self.binding_name = saved_bn;
                                v_checked?;
                                let solved = self.force(&a_cxt.decl, ty_val.clone());
                                // **在 a_cxt 层级 quote**（不是外层）：未注解字段的类型可能
                                // 引用 `bn`/先前字段（它们的层级在 a_cxt 里才在范围内）。
                                // 外层 quote 会在 `lvl2ix` 越界 panic（27-blackbox 的 ramWrap）——
                                // 改成 a_cxt 层级后，索引按同一 binder 前缀（params → bn → 字段…）
                                // 计数，与 `create` 体的 binder 顺序一致，故后续使用安全。
                                // 在 a_cxt 层级 quote（未注解字段的类型可能引用 params/bn/先前字段），
                                // 再**下移**到「struct case 求值时的层级」（只绑 params）——
                                // 引用 bn/先前字段的类型会被 `shift_down_tm` 判为无法表示，
                                // 这里**诚实地报错**（而不是 panic 或静默错位）。
                                let deep = self.quote(&a_cxt.decl, a_cxt.lvl, solved.clone());
                                let target_lvl = cxt.lvl.0 + params.len() as u32;
                                let amount = a_cxt.lvl.0.saturating_sub(target_lvl);
                                // 这里只要**可表示性判定**：下移结果本身不再使用——存进
                                // 预检查表的是层级无关的 `Val`（QEntry::Type，见
                                // `intern_quoted_type`），使用处按当时的层级重新 quote。
                                // 下移失败 = 该类型引用了 bn/先前字段，无法作为 struct
                                // 字段类型：诚实地报错（而不是 panic 或静默错位）。
                                if super::shift_down_tm(deep, amount, 0).is_none() {
                                    return Err(Error::new(format!(
                                        "class 字段 `{}` 的类型依赖 `bn` 或先前字段，无法作为结构体字段类型（请显式注解）",
                                        n.data
                                    )));
                                }
                                // 让**后续**字段看得到本字段（L13 Phase A 的 define 同款）
                                let qa = self.quote(&a_cxt.decl, a_cxt.lvl, solved.clone());
                                a_cxt = a_cxt.bind(n.clone(), Rc::new(qa), solved.clone());
                                // 存的是**类型值**（层级无关）：使用处 `Raw::Quoted` 的
                                // `QEntry::Type` 臂按当时层级重新 quote；它自己的类型是宇宙
                                // （`Quoted` 只作类型用，例如生成 enum 的字段类型），不是字段
                                // 值的类型值。
                                let idx = self.intern_quoted_type(solved.clone());
                                fields.push((n.clone(), Raw::Quoted(idx)));
                            }
                            }
                        }
                        ClassItem::Method(d, is_static) => methods.push((d.clone(), *is_static)),
                    }
                }
                // 1) struct：单构造子 enum，构造子名 `Name.mk`，字段全显式
                let mut cxt = cxt;
                let (_, _, nc) = self.infer_owned(
                    cxt,
                    Decl::Enum {
                        name: name.clone(),
                        params: params.clone(),
                        cases: vec![(
                            name.clone().map(|n| SmolStr::new(format!("{n}.mk"))),
                            fields
                                .iter()
                                .map(|(n, t)| (n.clone(), t.clone(), Icit::Expl))
                                .collect(),
                            None,
                        )],
                    },
                )?;
                cxt = nc;
                // 2) create：按声明序 let 链绑定字段，再 `Name.mk` 应用
                // **`_` binder 的「字段」不是记录字段**（Phase A 已把它归类成语句）：
                // 这里必须同样跳过——否则语句的值会被当成 `mk` 的实参塞进记录，
                // 最后一个字段位（`_res : ModuleTree`）会收到语句值的类型，
                // 报 `can not unify ModuleTree == <语句值类型>`（t_expr/t_assign 实测）。
                let field_vals: Vec<(Span<SmolStr>, Raw, Raw)> = items
                    .iter()
                    .filter_map(|it| match it {
                        ClassItem::Field(n, ty, v) if n.data != "_" => Some((
                            n.clone(),
                            ty.clone().unwrap_or(Raw::Hole(empty_span(()))),
                            v.clone(),
                        )),
                        _ => None,
                    })
                    .collect();
                // 零字段的 class：`create` 体就是裸构造子（不许越界取 field_vals[0]）
                let mk_head = Raw::Var(name.clone().map(|n| SmolStr::new(format!("{n}.mk"))));
                let mk_app = field_vals.iter().fold(mk_head, |acc, (n, _, _)| {
                    Raw::App(
                        Box::new(acc),
                        Box::new(Raw::Var(n.clone())),
                        Either::Icit(Icit::Expl),
                    )
                });
                // 类体的字段与语句必须**保持源码声明顺序**求值：HDL module 展开里
                // 先是 `change_mutable_default("ModuleTree", …)` 等 __语句__，后面的
                // `_prev` / `_res` 字段才读取/更新全局。旧实现把全部语句搬到字段之后，
                // create 求值 `_res` 时 "ModuleTree" 尚未创建，`get_global` 卡住，随后
                // `moduleTreeVL` 打印出一整棵未归约的 define 体（Verilog 输出损坏）。
                let mut ordered: Vec<(Span<SmolStr>, Raw, Raw)> = Vec::new();
                for it in items.iter() {
                    match it {
                        ClassItem::Field(n, ty, v) => {
                            let name = if n.data == "_" {
                                empty_span(SmolStr::new("_"))
                            } else {
                                n.clone()
                            };
                            ordered.push((
                                name,
                                ty.clone().unwrap_or(Raw::Hole(empty_span(()))),
                                v.clone(),
                            ));
                        }
                        ClassItem::Stmt(e) => {
                            ordered.push((
                                empty_span(SmolStr::new("_")),
                                Raw::Hole(empty_span(())),
                                e.clone(),
                            ));
                        }
                        ClassItem::Method(..) => {}
                    }
                }
                let body = ordered.iter().rev().fold(mk_app, |acc, (n, ty, v)| {
                    Raw::Let(
                        n.clone(),
                        Box::new(ty.clone()),
                        Box::new(v.clone()),
                        Box::new(acc),
                    )
                });
                let self_ty = params
                    .iter()
                    .fold(Raw::Var(name.clone()), |acc, p| {
                        Raw::App(
                            Box::new(acc),
                            Box::new(Raw::Var(p.0.clone())),
                            Either::Icit(Icit::Impl),
                        )
                    });
                let mut create_params = params.clone();
                if has_module {
                    create_params.push((
                        empty_span(SmolStr::new("bn")),
                        Raw::Var(empty_span(SmolStr::new("BindingName"))),
                        Icit::Impl,
                    ));
                }
                let (_, _, nc) = self
                    .infer_owned(
                    cxt,
                    Decl::Def {
                        name: name.clone().map(|n| SmolStr::new(format!("{n}.create"))),
                        params: create_params.clone(),
                        ret_type: self_ty.clone(),
                        body,
                        trusted: false,
                    },
                )
                .map_err(|e| Error(format!("{}.create: {}", name.data, e.0), e.1))?;
                cxt = nc;
                // **Module class 的声明期自检 pass**（对齐 L13 reference 的
                // class Phase A）：L13 在 class 声明时会对字段/语句求值一遍
                // 并丢弃结果（throwaway tree），因此 HDL 的 checkModuleTreeAll
                // 告警在模块**声明处**就进入 CheckIssues；L13a 以前只在后续
                // println 的 nf/create 首次求值，告警顺延到使用了该模块的
                // println 之后。这里用声明期的 fresh rigid class 参数 + bn 跑
                // 一遍已合成的 create 体（结果丢弃）补上同一检查时机，不缓存、
                // 不改变运行时 create 的求值。只对 Module class 做：非 module
                // class 的 create 体副作用语义在 L13a 测试中仍按 create 期求值
                // （class/derive 面），不能在此提前重放。
                if has_module {
                    // 自检 pass 全程都是「检查」：**从第一次应用 create 起**就会求值模块体
                    // （v_app 的 λ 应用直接展开体），所以快照必须在 v_app 之前。
                    // 快照若只放在 force 前，前两次 v_app 已把带 rigid 的 ModuleDef 写进
                    // ModuleRegistry（FIRST-WINS 留下来）——正是参数化模块端口 1 位的冻结
                    // （docs/param-width-root-fix-analysis.md §6-§8）。
                    let globals_before = self.check_globals_snapshot();
                    let create_key = format!("{}.create", name.data);
                    if let Some(e) = cxt.decl().get(create_key.as_str()).cloned() {
                        let mut v = e.val.clone();
                        for ((_, _, icit), pv) in
                            params.iter().zip(class_param_vals.into_iter())
                        {
                            v = self.v_app(cxt.decl(), v, pv, *icit);
                        }
                        if let Some(bv) = bn_val {
                            v = self.v_app(cxt.decl(), v, bv, Icit::Impl);
                        }
                        // 声明期自检 pass 也是「检查」：它的设计状态全局写入
                        // （ModuleTree / ModuleRegistry / BlackBox* …）是检查器的临时状态，
                        // 运行时 create 会重新产生；只有诊断/历史通道保留。
                        let _ = self.force(cxt.decl(), v);
                    }
                    self.check_globals_restore(globals_before);
                }
                // 3) 头部每个 `impl Trait` 生成一个 **class 派生** 的 trait impl。
                //    from_class=true 让 impl 臂先丢弃 trait 未声明的方法（它们归
                //    inherent impl），再按 trait 声明序补齐——否则记录按位置绑错字段。
                for (t_name, t_params) in traits.iter() {
                    let (_, _, nc) = self.infer_owned(
                        cxt.clone(),
                        Decl::ImplDecl {
                            name: self_ty.clone(),
                            params: params.clone(),
                            trait_name: t_name.clone(),
                            trait_params: t_params.clone(),
                            methods: methods
                                .iter()
                                .filter(|(_, st)| !*st)
                                .map(|(d, _)| d.clone())
                                .collect(),
                            assoc: Vec::new(),
                            statics: Vec::new(),
                            from_class: true,
                            need_create: false,
                        },
                    )?;
                    cxt = nc;
                }
                // 4) 方法：inherent impl（静态方法走限定名，实例方法挂 this）
                let (_, _, c) = self.infer_owned(
                    cxt,
                    Decl::ImplDecl {
                        name: self_ty,
                        params: params.clone(),
                        trait_name: name.clone().map(|n| SmolStr::new(format!("$trait_name${n}"))),
                        trait_params: params.iter().map(|p| Raw::Var(p.0.clone())).collect(),
                        methods: methods.iter().filter(|(_, st)| !*st).map(|(d, _)| d.clone()).collect(),
                        assoc: Vec::new(),
                        statics: methods.iter().filter(|(_, st)| *st).map(|(d, _)| d.clone()).collect(),
                        from_class: false,
                        need_create: true,
                    },
                )?;
                Ok((DeclTm::TraitImpl, Val::U(0), c))
            }

            Decl::Def {
                name,
                params,
                ret_type,
                body,
                trusted,
            } => {
                // 本次 def 的检查阶段是否新建过 `_` 洞的 meta（没建就跳过收尾的
                // 深度扫描：绝大多数 def 没有洞，不必为它们走整棵 t_tm）。
                let hole_meta_before = self.hole_meta_count;
                let meta_base_this_def = self.meta_len_now();
                let typ = params.iter().rev().fold(ret_type.clone(), |a, b| {
                    Raw::Pi(b.0.clone(), b.2, Box::new(b.1.clone()), Box::new(a))
                });
                let bod = params.iter().rev().fold(body.clone(), |a, b| {
                    Raw::Lam(b.0.clone(), Either::Icit(b.2), Box::new(a))
                });
                let typ_tm = self.check_ty(&cxt, typ)?;
                let vtyp = self.eval(cxt.decl(), &cxt.env, &typ_tm);
                // 重定义检查（L13 `fake_bind` 移植）：名字已登记（builtin /
                // 先前 def / enum）→ 定向报错，不再静默覆盖。先类型后重定义，
                // 与 L13 检查顺序一致。
                if cxt.decl().contains_key(name.data.as_str()) {
                    return Err(Error::new(format!("redefine {}", name.data)));
                }
                // 递归：先把名字登记成指向自身的中性占位，检查体，再用真实值覆盖。
                // 就地插入（L13 `fake_bind` + `decl` 模式）：cxt 由调用方移交、
                // Rc 计数=1，make_mut 原地写；旧实现每次先 clone 整表再 make_mut
                // ⇒ 强计数恒 2 ⇒ 每个顶层 def 深拷整张表（strchain/global 的
                // O(D²) 放大器）。
                cxt.decl_insert_mut(
                    name.data.to_string(),
                    DeclEntry { prim: None, eta: None, prim_names: None, self_ref: std::cell::OnceCell::new(),
                        ty: vtyp.clone(),
                        val: Val::Decl(SmolStr::new(&name.data), List::new()),
                    },
                );
                // 声明期检查不是程序求值：检查期间为算值写入全局存储的内容在检查
                // 结束后丢弃（诊断/历史通道 CheckIssues、ModuleSigs 除外，见
                // `check_globals_restore` 的说明）。
                let globals_before = self.check_globals_snapshot();
                let t_tm = self.check(&cxt, bod, vtyp.clone());
                self.check_globals_restore(globals_before);
                let t_tm = t_tm?;
                // L13a 终止性检查（健全的 size-change 判据；见 termination.rs）。
                // 体检查通过后、求值缓存 / 副作用重放 / trait 求解之前执行。
                // 仅显式 `//#[trusted]` 标注的 def 或合成 trait 字典记录 def 跳过。
                if !trusted {
                    let term_n_params = if params.is_empty() {
                        super::termination::leading_lam_arity(&t_tm)
                    } else {
                        params.len()
                    };
                    if super::termination::check_def_termination(
                        cxt.decl(),
                        &name.data,
                        term_n_params,
                        &t_tm,
                    )
                    .is_err()
                    {
                        return Err(Error::at(
                            format!("cannot prove termination of recursive call to '{}'", name.data),
                            name.to_span().map(|_| ()),
                        ));
                    }
                }
                // L10：def 体检查完后统一求解本 def 期间挂起的 trait 期望 meta。
                self.solve_multi_trait(cxt.decl(), &cxt, MetaVar(0), true).map_err(|_| {
                    let span = self.take_trait_error_span();
                    Error(
                        self.take_trait_error()
                            .unwrap_or_else(|| "trait solve failed".to_owned()),
                        span,
                    )
                })?;
                // 未求解 hole 检查（参考 L13 Def 臂的 `t_tm.no_metas`）：
                // 体检查 + 本 def 的 trait 求解之后仍有源码 `_` 创建的 meta 未解
                // ⇒ 报错（没有这一条时 `def bad : Nat = _` 会被静默接受，`?N`
                // 变成一个永不归约的值）。
                let unsolved = if self.hole_meta_count != hole_meta_before {
                    self.first_unsolved_hole_meta_in_tm(cxt.decl(), &t_tm)
                } else {
                    None
                };
                if let Some(m) = unsolved {
                    let ty = match self.lookup_meta(m) {
                        MetaEntry::Unsolved(ty) => ty.clone(),
                        _ => unreachable!("first_unsolved_hole_meta_in_tm 返回的必须是未解 meta"),
                    };
                    let q = self.quote(cxt.decl(), cxt.lvl, ty);
                    let msg = format!(
                        "find unsolved meta with type `{}`",
                        pretty_tm(0, cxt.names(), &q)
                    );
                    let span = self
                        .meta_spans
                        .get(m.0 as usize)
                        .copied()
                        .flatten()
                        .map(|s| s.map(|_| ()))
                        .or_else(|| Some(name.to_span().map(|_| ())));
                    // Canonical quickfix（L13 `elaboration.rs` 同款）：仅当
                    // `mark_hole_meta` 记下了 (cxt, 期望类型) 才挂惰性搜索闭包。
                    // 每次 click 才 clone Infer + 跑 iddfs；正常类型检查不付搜索成本。
                    // 闭包**不放进 Error**（保持 Error 40 字节 + Send）；旁挂到
                    // `quickfix_records`，由 `elaborate_l13a` 按 message 取出。
                    if let Some((mut search_cxt, oty)) = self.meta_search.get(&m.0).cloned() {
                        // `mark_hole_meta` 的快照不持有 decl Rc（见该函数）；在
                        // 这里补回同一个 def 的 decl。def 体内只有开头的递归
                        // 占位会写 decl，它的名字已被 `avoid_recurse` 排除，
                        // 所以补回后的候选集与洞当时相同（也不会把后续 def 带进来）。
                        search_cxt.decl = Rc::clone(&cxt.decl);
                        let infer = self.clone();
                        let avoid_recurse = name.data.to_string();
                        let ret = move || {
                            let mut infer = infer.clone();
                            // 搜索只做类型探测：候选 `check` 产生的观察面条目
                            // 与 quickfix 旁挂记录随这个 clone 一起丢弃，没有
                            // 消费方；关掉可省渲染开销与随候选数增长的快照。
                            infer.lsp_collect = false;
                            infer.quickfix_collect = false;
                            // search 会在目标 Π 上 `bind` 出新名字（改 name trail），
                            // 而候选 `check` 用的是 origin_cxt；两者若共享同一个
                            // `NameState`，check 的 `lookup_src` 会把 trail unwind
                            // 到 origin 的 mark，把 search 侧的 bind 抹掉（之后
                            // search cxt 的 mark 越过 trail 长度：debug 断言 /
                            // release 下名字表错位——曾把 Nat 当函数应用）。
                            // 所以搜索上下文与 origin 上下文各用一份独立快照。
                            let cxt = search_cxt.detached_snapshot();
                            let origin_cxt = search_cxt.detached_snapshot();
                            infer
                                .iddfs(
                                    &cxt,
                                    std::slice::from_ref(&oty),
                                    &origin_cxt,
                                    &oty,
                                    Rc::new(|x| x.head().unwrap().clone()),
                                    5,
                                    6,
                                    &avoid_recurse,
                                )
                                .ok()
                        };
                        self.quickfix_records.push((msg.clone(), Box::new(ret)));
                    }
                    return Err(Error(msg, span));
                }
                // 走到这里说明本 def 已通过未解源码 `_` 检查：本 def 新建的源码洞快照全已无用
                // （quickfix 闭包已在上方失败分支为未解洞复制好 search_cxt）。清掉释放名字表副本。
                if self.quickfix_collect && !self.meta_search.is_empty() {
                    self.meta_search.retain(|i, _| (*i as usize) < meta_base_this_def);
                }
                // def-replay（L13 同语义）：0 参 def 的 body 若（传递）调用
                // effectful builtin，声明期不求值（避免在无 module 上下文时提前
                // 跑副作用 / get_global 缺键 panic），改为存 body 并在每次 lookup
                // 重放；非 effectful 0 参 def 与有参 def 走原来的求值缓存。
                let has_effect = self.tm_has_effect(cxt.decl(), &t_tm);
                if has_effect {
                    self.def_effectful.insert(SmolStr::new(&name.data));
                }
                let vt = if params.is_empty() && has_effect {
                    self.def_replay_body
                        .insert(SmolStr::new(&name.data), Rc::new(t_tm.clone()));
                    Val::Decl(SmolStr::new(&name.data), List::new())
                } else {
                    // 注册值归约到 WHNF：builtin 副作用（可变全局写 / 文件 IO）
                    // 在声明序上驱动——L06「应用时触发」的等价物（否则
                    // change_mutable 等只在别处 force 到它时才生效）。递归
                    // 自引用由 force 的占位守卫兜住，不会展开。
                    self.force(cxt.decl(), self.eval(cxt.decl(), &cxt.env, &t_tm))
                };
                // 观察面（def 登记处）：span 旁表 + 登记期渲染串 + def-site hover；
                // 无显式返回类型注解时补一条 inlay（锚点 = 最后参数结束 +1）。
                // 形状登记（方案 3）：把 def 返回类型里的 match 形状记下来，供显示层
                // 在展开出的 `Val::Match` 上认回这个名字（无类型注解的 def 也能保真）。
                // 只在 lsp_collect 时做（纯显示用途，cost 可忽）。
                if self.lsp_collect {
                    // **观察面不得改设计状态**（2026-12-25）：`shapes_for` 为了剥 λ 会
                    // 把 def 的值**应用**到层级变量上（`shape::peel` → closure_apply），
                    // 也就是会真的求值 def 体。对 `module p[w: Nat]` 的 `create`，这次
                    // 求值用的是 fresh rigid 类参，模块体里的 HDL 原语会把带 rigid 的
                    // ModuleDef 写进 `ModuleRegistry`（FIRST-WINS，真实例化轮的 ground def
                    // 反而被丢弃）⇒ 端口宽度冻结成 1 位。
                    // 形状只是显示用元数据：求值期间的全局写入必须丢弃。
                    let globals_before = self.check_globals_snapshot();
                    let shapes = super::shape::shapes_for(self, cxt.decl(), vtyp.clone(), vt.clone());
                    self.check_globals_restore(globals_before);
                    if !shapes.is_empty() {
                        self.decl_shapes
                            .borrow_mut()
                            .insert(SmolStr::new(&name.data), shapes);
                    }
                }
                if self.lsp_collect {
                    let key = SmolStr::new(&name.data);
                    self.decl_spans.insert(key.clone(), name.to_span());
                    let want_def_hover = self
                        .hover_query
                        .map_or(true, |q| name.to_span().contains(q));
                    if want_def_hover {
                        // 方案 4（源码注解渲染）：有显式类型注解的 def 直接打**源码文本**——
                        // 于是 `def g(n: Nat): T n` 显示 `(n: Nat) → T n`，而不是求值后
                        // 展开的 `match n { … }`。无注解（ret_type 是洞）仍走值渲染。
                        let src_ty = super::raw_pretty::has_source_type(&ret_type).then(|| {
                            super::raw_pretty::def_type_from_source(&params, &ret_type)
                        });
                        let rendered_vtyp = vtyp.clone();
                        let (s, fin) = match src_ty {
                            Some(s) => (s, true),
                            None => self.render_typ_pretty(&cxt, rendered_vtyp),
                        };
                        self.decl_pretty.insert(key.clone(), (Rc::new(s.clone()), fin));
                        self.push_hover_rendered(name.to_span(), name.to_span(), &s);
                    } else if super::raw_pretty::has_source_type(&ret_type) {
                        // prelude 装载轮（hover 查询永不命中）：仍要缓存源码注解，
                        // 否则用户文件里 hover prelude def 会回落到值渲染，把
                        // 已登记的定理类型展开成 `match`/重写后的内部形态。
                        // 与 L13 reference 的 def 表 `typ_pretty` 同口径。
                        let s = super::raw_pretty::def_type_from_source(&params, &ret_type);
                        self.decl_pretty.insert(key.clone(), (Rc::new(s), true));
                    }
                    if matches!(ret_type, Raw::Hole(_)) {
                        let pos = params
                            .last()
                            .map(|p| surface::raw_span(&p.1).end_offset + 1)
                            .unwrap_or_else(|| name.to_span().end_offset);
                        if self.inlay_wanted(pos) {
                            let (ret_val, ret_lvl, peeled) = self.peel_pi_collect(&cxt, vtyp.clone());
                            let q = self.quote(cxt.decl(), ret_lvl, ret_val);
                            if !self.tm_has_unsolved_meta(&q) {
                                let mut names = cxt.names();
                                for pn in peeled.iter().rev() {
                                    names = names.prepend(SmolStr::new(&*pn));
                                }
                                let label = surface::inlay_label(&pretty_tm(0, names, &q));
                                self.push_inlay_label(pos, label);
                            }
                        }
                    }
                }
                cxt.decl_insert_mut(
                    name.data.clone(),
                    DeclEntry { prim: None, eta: None, prim_names: None, self_ref: std::cell::OnceCell::new(),
                        ty: vtyp,
                        val: vt,
                    },
                );
                Ok((DeclTm::Def, Val::U(0), cxt))
            }
            Decl::Println(t) => Ok((
                DeclTm::Println(self.infer_expr(&cxt, t)?.0),
                Val::U(0),
                cxt,
            )),
            Decl::Enum {
                name,
                params,
                cases,
            } => {
                // 隐式参数是类型参数：无标注（Hole）的域钉为 U。域洞若保留，
                // 第 2+ 个参数的域 meta 会带 pruning（形如 `?m A` 的部分应用
                // meta），使用点解 `?m A := U` 时 invert 无法倒序 Decl 头
                // spine（Nat 等）而失败——显式提供隐式实参（`P1[Nat][Bool]`）
                // 即报 can't unify。语言定义上方括号参数就是类型参数（任意
                // 类型的索引留给圆括号），钉 U 从声明处消除该 meta；用户
                // 显式标注的域（`[A : Nat]`）与显式参数（索引）不动。
                let params: Vec<(Span<SmolStr>, Raw, Icit)> = params
                    .into_iter()
                    .map(|(n, a, i)| {
                        let a = if i == Icit::Impl && matches!(a, Raw::Hole(_)) {
                            Raw::U(0)
                        } else {
                            a
                        };
                        (n, a, i)
                    })
                    .collect();
                // enum 的 universe 层级（L09 分层宇宙）：取参数域与构造子字段域
                // 的 universe 最大者——enum 本体的类型是 `Type N` 上的 Π 链，
                // 高宇宙 enum（`HighLvl[Nat] : Type 2`）由此成立。扫描不改变
                // 检查结果：`infer_expr`/`check_universe` 只用于取层级（洞会被
                // check_universe 解为 U(0)，与随后正式检查同口径）。
                let uni_meta_snap = self.meta_snapshot();
                let uni_kind_before = self.unify_kind();
                let mut universe_lvl = 0;
                for p in params.iter() {
                    if let Ok((Tm::U(lvl), _)) = self.infer_expr(&cxt, p.1.clone()) {
                        universe_lvl = std::cmp::max(lvl, universe_lvl);
                    }
                }
                for case in cases.iter() {
                    for c in case.1.iter() {
                        // **跳过 `Raw::Quoted`**：它是 class Phase A 存下的**类型值**
                        // （按当前层级 on-demand quote），此刻 params 还没绑，
                        // 在这里 check 会拿 0 层级去 quote 引用 params 的值 ⇒ `lvl2ix`。
                        // 宇宙层级扫描只是估值：Quoted 的类别恒为 `Type 0`，跳过即可；
                        // 真正的字段类型检查在构造子快速检查（params 已绑）里做。
                        if matches!(c.1, Raw::Quoted(_)) {
                            continue;
                        }
                        if let Ok((_, lvl)) = self.check_universe(&cxt, c.1.clone()) {
                            universe_lvl = std::cmp::max(lvl, universe_lvl);
                        }
                    }
                }
                // 宇宙估值是纯只读探测：不回滚则 `if let Ok` 吞掉的 Err 会留下部分 meta 解。
                self.meta_restore(uni_meta_snap); self.unify_kind.set(uni_kind_before);
                // enum 类型本体：λ params → Sum(name, [(p, Var p, type-of-p, icit)], cases)
                let new_params: Vec<_> = params
                    .iter()
                    .map(|x| (x.0.clone(), x.2, Raw::Var(x.0.clone())))
                    .collect();
                // 构造子缺省返回类型：Name 逐个应用到隐式参数（显式索引留给构造子的 -> 给出）
                let default_ret = params
                    .iter()
                    .filter(|x| x.2 == Icit::Impl)
                    .fold(Raw::Var(name.clone()), |ret, x| {
                        Raw::App(
                            Box::new(ret),
                            Box::new(Raw::Var(x.0.clone())),
                            Either::Icit(Icit::Impl),
                        )
                    });
                // 构造子类型：Pi(枚举隐式参数 ++ 构造子绑定器) -> (用户 -> ret || 缺省)
                let new_cases = cases
                    .iter()
                    .map(|(case_name, p, bind)| {
                        let ty = params
                            .iter()
                            .filter(|x| x.2 == Icit::Impl)
                            .cloned()
                            .chain(p.clone())
                            .rev()
                            .fold(bind.clone().unwrap_or(default_ret.clone()), |ret, x| {
                                Raw::Pi(x.0.clone(), x.2, Box::new(x.1.clone()), Box::new(ret))
                            });
                        (case_name.clone(), ty)
                    })
                    .collect::<Vec<_>>();
                let sum = Raw::Sum(
                    name.clone(),
                    new_params,
                    new_cases.iter().map(|x| x.0.clone()).collect(),
                    universe_lvl,
                );
                let typ = params
                    .iter()
                    .rev()
                    .fold(Raw::U(universe_lvl), |a, b| {
                        Raw::Pi(b.0.clone(), b.2, Box::new(b.1.clone()), Box::new(a))
                    });
                let bod = params.iter().rev().fold(sum, |a, b| {
                    Raw::Lam(b.0.clone(), Either::Icit(b.2), Box::new(a))
                });
                let typ_tm = self.check_ty(&cxt, typ)?;
                let vtyp = self.eval(cxt.decl(), &cxt.env, &typ_tm);
                // 重定义检查（L13 `fake_bind` 移植）：同名 enum / def / builtin
                // → 定向报错，不再静默覆盖。
                if cxt.decl().contains_key(name.data.as_str()) {
                    return Err(Error::new(format!("redefine {}", name.data)));
                }
                // 先占位再检查本体（本体内部引用自身时报"指向自身的中性值"）；
                // 就地插入，避免每个 enum 深拷整表。
                cxt.decl_insert_mut(
                    name.data.clone(),
                    DeclEntry { prim: None, eta: None, prim_names: None, self_ref: std::cell::OnceCell::new(),
                        ty: vtyp.clone(),
                        val: Val::Decl(SmolStr::new(&name.data), List::new()),
                    },
                );
                let t_tm = self.check(&cxt, bod, vtyp.clone())?;
                let vt = self.eval(cxt.decl(), &cxt.env, &t_tm);
                cxt.decl_insert_mut(
                    name.data.clone(),
                    DeclEntry { prim: None, eta: None, prim_names: None, self_ref: std::cell::OnceCell::new(),
                        ty: vtyp,
                        val: vt,
                    },
                );
                // 逐构造子注册：体 = λ(隐式参数, 字段) → SumCase{typ: ret, datas: 字段自身}
                for ((case_name, binders, ret), (ctor_name, ctor_ty)) in
                    cases.into_iter().zip(new_cases.into_iter())
                {
                    let body_ret = Raw::SumCase {
                        typ: Box::new(ret.unwrap_or(default_ret.clone())),
                        case_name: case_name.clone(),
                        datas: binders
                            .iter()
                            .map(|(n, _, i)| (n.clone(), Raw::Var(n.clone()), *i))
                            .collect(),
                    };
                    let bod = params
                        .iter()
                        .filter(|x| x.2 == Icit::Impl)
                        .cloned()
                        .chain(binders)
                        .rev()
                        .fold(body_ret, |a, b| {
                            Raw::Lam(b.0.clone(), Either::Icit(b.2), Box::new(a))
                        });
                    let typ_tm = self.check_ty(&cxt, ctor_ty)?;
                    let vtyp = self.eval(cxt.decl(), &cxt.env, &typ_tm);
                    // 构造子良构性（2026-09-18）：ret 必须是本 enum 的 Sum
                    // 且参数位是 telescope 内的 bare rigid（防 phantom 构造
                    // 子注入，见 check_ctor_wf）
                    self.check_ctor_wf(&cxt, &name.data, &ctor_name.data, &vtyp)?;
                    let t_tm = self.check(&cxt, bod, vtyp.clone())?;
                    let vt = self.eval(cxt.decl(), &cxt.env, &t_tm);
                    let entry = DeclEntry { prim: None, eta: None, prim_names: None, self_ref: std::cell::OnceCell::new(),
                        ty: vtyp,
                        val: vt,
                    };
                    // 观察面：登记 enum 与构造子的定义处 span（限定键 E.c 与
                    // 裸名都记，def_span 统一指向源码 name token）。
                    if self.lsp_collect {
                        self.decl_spans.insert(SmolStr::new(&name.data), name.to_span());
                        // 限定键 + 裸名别名都记（裸名引用走 Raw::Var → push_hover_decl）
                        self.decl_spans.insert(
                            SmolStr::new(format!("{}.{}", name.data, ctor_name.data)),
                            ctor_name.to_span(),
                        );
                        self.decl_spans
                            .insert(SmolStr::new(&ctor_name.data), ctor_name.to_span());
                    }
                    // 限定名 `Enum.case` + 裸名别名（后注册者覆盖同名裸名）
                    cxt.decl_insert_mut(
                        SmolStr::new(format!("{}.{}", name.data, ctor_name.data)),
                        entry.clone(),
                    );
                    cxt.decl_insert_mut(ctor_name.data.clone(), entry);
                }
                Ok((DeclTm::Enum, Val::U(0), cxt))
            }
            Decl::TraitDecl {
                name,
                supertraits,
                assoc_defaults,
                mut params,
                methods,
            } => {
                // trait 声明 = 带 out 掩码与方法表的 enum：Self 作第一个隐式参数，
                // 方法签名成为构造子字段（this: Self 显式接收者 + 方法参数）。
                self.trait_solver.new_trait(name.data.to_string());
                // 关联类型默认值（特性 #12）：impl 未给 `type X = …` 时用它
                if !assoc_defaults.is_empty() {
                    Rc::make_mut(&mut self.trait_assoc).insert(name.data.to_string(), assoc_defaults.clone());
                }
                // ── supertrait（缺口特性 #13）：环检测 + 传递合并方法表 ──────────
                // 合并顺序 = own 方法在前、继承方法在后（记录按位置应用，顺序即
                // 契约）；同名时自己声明的覆盖继承来的。
                let mut methods = methods;
                if !supertraits.is_empty() {
                    let mut inherited: Vec<(
                        Span<SmolStr>,
                        Vec<(Span<SmolStr>, Raw, Icit)>,
                        Raw,
                        Option<Raw>,
                    )> = Vec::new();
                    // 已访问集合从自己开始：`trait A: A` 与 `A → B → A` 都会命中
                    let mut seen: Vec<String> = vec![name.data.to_string()];
                    let mut stack: Vec<(String, Span<SmolStr>)> = supertraits
                        .iter()
                        .map(|s| (s.data.to_string(), s.clone()))
                        .collect();
                    while let Some((sup, sup_span)) = stack.pop() {
                        if seen.iter().any(|x| *x == sup) {
                            return Err(Error::new(format!(
                                "trait 继承环：`{}` 经 `{}` 回到自身",
                                name.data, sup
                            )));
                        }
                        seen.push(sup.clone());
                        let Some((_, _, smethods)) = self.trait_definition.get(&sup).cloned() else {
                            return Err(Error::new(format!(
                                "trait `{}` 未声明：不能作为 `{}` 的 supertrait",
                                sup, name.data
                            )));
                        };
                        for m in smethods.into_iter() {
                            if !inherited.iter().any(|(n, ..)| n.data == m.0.data) {
                                inherited.push(m);
                            }
                        }
                        if let Some(grand) = self.trait_supertraits.get(&sup).cloned() {
                            for g in grand {
                                stack.push((g, sup_span.clone()));
                            }
                        }
                    }
                    for m in inherited {
                        if !methods.iter().any(|(n, ..)| n.data == m.0.data) {
                            methods.push(m);
                        }
                    }
                }
                Rc::make_mut(&mut self.trait_supertraits).insert(
                    name.data.to_string(),
                    supertraits.iter().map(|s| s.data.to_string()).collect(),
                );
                let mut param = vec![(name.clone().map(|_| SmolStr::new("Self")), Raw::Hole(empty_span(())), Icit::Impl)];
                param.append(&mut params);
                let out_param = param
                    .iter()
                    .map(|x| match &x.1 {
                        Raw::App(t, ..)
                            if matches!(t.as_ref(), Raw::Var(d) if d.data.as_str() == "outParam") =>
                        {
                            true
                        }
                        _ => false,
                    })
                    .collect::<Vec<_>>();
                // 新 trait（含每个 inherent impl 合成的 trait）⇒ 歧义方法名缓存失效。
                self.trait_table_gen += 1;
                *self.ambiguous_method_cache.borrow_mut() = None;
                Rc::make_mut(&mut self.trait_definition).insert(
                    name.data.to_string(),
                    (param.clone(), out_param.clone(), methods.clone()),
                );
                Rc::make_mut(&mut self.trait_out_param).insert(name.data.to_string(), out_param);
                let (_, _, c) = self.infer_owned(
                    cxt,
                    Decl::Enum {
                        name: name.clone(),
                        params: param,
                        cases: vec![(
                            name.map(|x| SmolStr::new(format!("{x}.mk"))),
                            methods
                                .into_iter()
                                .map(|x| {
                                    // 记录字段只取签名：默认体不参与类型（特性 #11）
                                    let (m_name, m_params, m_ret, _m_default) = x;
                                    (
                                        m_name.clone(),
                                        std::iter::once((
                                            m_name.clone().map(|_| SmolStr::new("this")),
                                            Raw::Var(m_name.map(|_| SmolStr::new("Self"))),
                                            Icit::Expl,
                                        ))
                                        .chain(m_params.into_iter())
                                        .rev()
                                        .fold(m_ret, |a, b| {
                                            Raw::Pi(b.0.clone(), b.2, Box::new(b.1.clone()), Box::new(a))
                                        }),
                                        Icit::Expl,
                                    )
                                })
                                .collect(),
                            None,
                        )],
                    },
                )?;
                Ok((DeclTm::Trait, Val::U(0), c))
            }
            Decl::ImplDecl {
                name,
                params,
                trait_name,
                trait_params,
                methods,
                assoc,
                statics,
                from_class,
                need_create,
            } => {
                // impl 声明：把方法登记为实例（Synth 表），再合成一个以实例类型
                // 为参数的 def（构造 trait 的单构造子 enum 值）。

                let mut cxt = cxt;
                // 同一类型可以有**多个** inherent impl 块（真实 prelude 里 `bool.typort`
                // 就有两个 `impl Boolean`）。每个块合成一个 trait，名字必须互不相同，
                // 否则第二个块会撞 `$inherent$<T>` 的 redefine。
                //
                // 为什么唯一化是安全的：`trait_wrap` 的派发路径是「按**方法名**遍历
                // trait 定义 + 求解断言」，不看 trait 名的字面；各块方法名不同 ⇒ 无歧义。
                let trait_name = if need_create
                    && self.trait_definition.contains_key(trait_name.data.as_str())
                {
                    let n = self.inherent_seq;
                    self.inherent_seq += 1;
                    trait_name.clone().map(|x| SmolStr::new(format!("{x}#{n}")))
                } else {
                    trait_name.clone()
                };
                let trait_name = &trait_name;
                if need_create {
                    let new_methods = methods
                        .iter()
                        .filter_map(|x| match x {
                            Decl::Def {
                                name,
                                params,
                                ret_type,
                                ..
                            } => Some((name.clone(), params.clone(), ret_type.clone(), None)),
                            _ => None,
                        })
                        .collect::<Vec<_>>();
                    let (_, _, nc) = self.infer_owned(
                        cxt,
                        Decl::TraitDecl {
                            name: trait_name.clone(),
                            supertraits: Vec::new(),
                            assoc_defaults: Vec::new(),
                            params: params.clone(),
                            methods: new_methods,
                        },
                    )?;
                    cxt = nc;
                }
                for (x, a, _) in params.iter() {
                    let (a_checked, _) = self.check_universe(&cxt, a.clone())?;
                    let a_eval = self.eval(cxt.decl(), &cxt.env, &a_checked);
                    cxt = cxt.bind(
                        x.clone(),
                        Rc::new(self.quote(cxt.decl(), cxt.lvl, a_eval.clone())),
                        a_eval,
                    );
                }
                // 观察面：impl 体里的方法名是 trait 方法声明的使用处（L13 口径）：
                // hover 定义处指向 trait 声明的方法名，渲染串取 impl 侧签名。
                if self.lsp_collect && !need_create {
                    let trait_methods = self
                        .trait_definition
                        .get(trait_name.data.as_str())
                        .map(|x| x.2.clone());
                    if let Some(trait_methods) = trait_methods {
                        for decl in methods.iter() {
                            if let Decl::Def {
                                name: def_name,
                                params: m_params,
                                ret_type: m_ret,
                                ..
                            } = decl
                            {
                                if let Some((tm_name, _, _, _)) = trait_methods
                                    .iter()
                                    .find(|(mn, ..)| mn.data == def_name.data)
                                {
                                    let mty = m_params.iter().rev().fold(m_ret.clone(), |a, b| {
                                        Raw::Pi(
                                            b.0.clone(),
                                            b.2,
                                            Box::new(b.1.clone()),
                                            Box::new(a),
                                        )
                                    });
                                    let mty_val = self
                                        .infer_expr(&cxt, mty)
                                        .map(|(t, _)| self.eval(cxt.decl(), &cxt.env, &t))
                                        .unwrap_or(Val::U(0));
                                    self.push_hover(
                                        &cxt,
                                        def_name.to_span(),
                                        tm_name.to_span(),
                                        mty_val,
                                    );
                                }
                            }
                        }
                    }
                }
                // ── inherent 实例方法 → `Type.method` 顶层 def（命名空间派发）──
                // 必须在**记录的方法体精化之前**登记：方法体内部的 `ys.snoc x` 会按命名空间
                // 派发到这里，晚登记就派发不到。同时把方法登记成限定名 def，让 `Obj` 的兜底路径可以按接收者类型的
                // 具体参数显式应用它（实参就从 `Val::Sum` 的参数槽里取，不经求解器）。
                //
                // def 的参数序 = impl 参数 ++ [`this`: Self] ++ 方法参数，与记录的字段
                // λ 同序；因此方法体（引用 `this` 与 impl 参数）在这两种形态下都成立。
                //
                // **只在 inherent impl（`need_create`）登记**：trait impl 的方法名已经在
                // 记录里，再登记同名限定 def 会直接 `redefine`。
                if need_create {
                    let mut cr = cxt.clone();
                    let type_key = raw_head_name(&name);
                    if let Some(type_key) = type_key {
                        let self_ty = name.clone();
                        for d in methods.iter() {
                            let Decl::Def {
                                name: m_name,
                                params: m_params,
                                ret_type: m_ret,
                                body: m_body,
                                trusted: m_trusted,
                            } = d
                            else {
                                continue;
                            };
                            let mut def_params = params.clone();
                            def_params.push((
                                m_name.clone().map(|_| SmolStr::new("this")),
                                self_ty.clone(),
                                Icit::Expl,
                            ));
                            def_params.extend(m_params.iter().cloned());
                            let qualified = m_name
                                .clone()
                                .map(|_| SmolStr::new(format!("{}.{}", type_key, m_name.data)));
                            let (_, _, nc) = self.infer_owned(
                                cr,
                                Decl::Def {
                                    name: qualified,
                                    params: def_params,
                                    ret_type: m_ret.clone(),
                                    body: m_body.clone(),
                                    trusted: *m_trusted,
                                },
                            )?;
                            cr = nc;
                        }
                    }
                    // 关键：把带登记的上下文**回写**——否则录制出的 def 只存在于克隆里
                    cxt = cr;
                }
                let self_typ = self.check_universe(&cxt, name.clone())?.0;
                let self_typ = self.force(
                    cxt.decl(),
                    self.eval(cxt.decl(), &cxt.env, &self_typ),
                );
                let mut trait_param = vec![self_typ];
                for a in trait_params.iter() {
                    // 这里取的是**参数的值**作为实例实参，不要求它是宇宙：
                    // `impl[T, len: Nat] Vec[T] len` 里 `len` 是**值级**参数（类型是 `Nat`），
                    // 用 `check_universe` 会把「必须是类型」这条错误地套在它身上
                    // （实测报 `expected universe, got Nat`）。
                    // 推断后取值：类型参数取到的仍是「它的类型值」，值参数取到的是它本身。
                    let inf = self.infer_expr(&cxt, a.clone());
                    let (a_tm, _) = self.insert(&cxt, inf)?;
                    let a_eval = self.force(cxt.decl(), self.eval(cxt.decl(), &cxt.env, &a_tm));
                    trait_param.push(a_eval);
                }
                let out_param = self
                    .trait_out_param
                    .get(trait_name.data.as_str())
                    .cloned()
                    .ok_or_else(|| Error::new(format!("trait `{}` not declared", trait_name.data)))?;
                // 关联类型（特性 #12）：按 trait 声明序取值——impl 的 `type X = T`
                // 优先，缺省用 trait 的默认类型，两者都没有则报错。
                // 这些值是 trait 的 out 参数：不进求解断言（out 位被滤掉），
                // 但要按位置喂给 Trait.mk 的隐式参数，也必须进入
                // `full_arguments` 与目标全实参一一对齐（否则 goal_filter
                // 因长度不符把该实例整体过滤掉，关联类型派发报同形不能合一）。
                let assoc_decls = self
                    .trait_assoc
                    .get(trait_name.data.as_str())
                    .cloned()
                    .unwrap_or_default();
                let mut assoc_values: Vec<Raw> = Vec::with_capacity(assoc_decls.len());
                for (assoc_name, default) in assoc_decls.iter() {
                    let provided = assoc
                        .iter()
                        .find(|(n, _)| n.data == *assoc_name)
                        .and_then(|(_, v)| v.clone());
                    match (provided, default.clone()) {
                        (Some(v), _) => assoc_values.push(v),
                        (None, Some(d)) => assoc_values.push(d),
                        (None, None) => {
                            return Err(Error::new(format!(
                                "关联类型 `{}` 既没有默认值、impl 也没给出（trait `{}`）",
                                assoc_name, trait_name.data
                            )))
                        }
                    }
                }
                // 期望类型定向派发需要**未过滤**的实参（含 out 位的声明值），
                // 先留一份再过滤（2026-12-09，旧 L13a 修法回移植）；关联类型
                // out 值按声明序追加到尾部（traits 的 params 也是这个顺序）。
                let mut full_args = trait_param.clone();
                for a in assoc_values.iter() {
                    let (a_tm, _) = self.check_universe(&cxt, a.clone())?;
                    let a_eval = self.force(
                        cxt.decl(),
                        self.eval(cxt.decl(), &cxt.env, &a_tm),
                    );
                    full_args.push(a_eval);
                }
                let trait_param = trait_param
                    .into_iter()
                    .zip(out_param.iter())
                    .filter(|x| !*x.1)
                    .map(|x| x.0)
                    .collect::<Vec<_>>();
                // 实例记录（trait 字典 def）的名字必须**唯一标识这个 impl**。
                // 用**过滤前**的实参：out 位的值也是区分不同 impl 的关键——
                // `Into` 的参数全是 out 位，过滤后只剩 `[Self]`，于是
                // `impl Into[Bool] for Boolean` 与 `impl Into[String] for Boolean`
                // 会撞同一个名字 `Into[Boolean]` ⇒ redefine（hdl-types 装载失败）。
                let typ_name = format!("{:?}{:?}", trait_name.data, full_args);
                let inst = Instance {
                    assertion: Assertion {
                        name: trait_name.data.to_string(),
                        arguments: trait_param,
                    },
                    full_arguments: full_args,
                    dependencies: List::new(),
                    lvl: trait_name.clone().map(|_| SmolStr::new(&typ_name)),
                };
                self.trait_solver
                    .impl_trait_for(trait_name.data.to_string(), inst);
                // 合成实例值：Trait.mk self traitParams... assocValues... method-lambdas...
                let mut ret = std::iter::once(name.clone())
                    .chain(trait_params.iter().cloned())
                    .chain(assoc_values.iter().cloned())
                    .fold(
                        Raw::Var(trait_name.clone().map(|x| SmolStr::new(format!("{x}.mk")))),
                        |ret, x| Raw::App(Box::new(ret), Box::new(x), Either::Icit(Icit::Impl)),
                    );
                // ── 默认方法补齐（缺口特性 #11）────────────────────────────
                // 记录按**位置**应用，所以方法表必须按 trait 声明序产出：
                // impl 提供的方法按名字取、缺的用默认体补；trait 未声明的方法
                // 追加到尾部（保持既有行为；L12 没有 inherent impl 概念）。
                let trait_methods = self
                    .trait_definition
                    .get(trait_name.data.as_str())
                    .cloned();
                let mut ordered: Vec<Decl> = Vec::with_capacity(methods.len());
                if let Some((_, _, tms)) = trait_methods.clone() {
                    for (tm_name, tm_params, tm_ret, tm_default) in tms {
                        let provided = methods.iter().find(|d| {
                            matches!(d, Decl::Def { name, .. } if name.data == tm_name.data)
                        });
                        match (provided, tm_default) {
                            (Some(d), _) => ordered.push(d.clone()),
                            (None, Some(body)) => ordered.push(Decl::Def {
                                name: tm_name,
                                params: tm_params,
                                ret_type: tm_ret,
                                body,
                                trusted: false,
                            }),
                            (None, None) => {
                                return Err(Error::new(format!(
                                    "method `{}` has no default implementation",
                                    tm_name.data
                                )))
                            }
                        }
                    }
                }
                for d in methods.iter() {
                    // class 派生的 impl：trait 未声明的方法**丢弃**（它们属于 class
                    // 的 inherent impl）。不丢就会按位置挤进记录、绑错字段。
                    if from_class {
                        continue;
                    }
                    let known = trait_methods
                        .as_ref()
                        .map(|(_, _, tms)| match d {
                            Decl::Def { name, .. } => {
                                tms.iter().any(|(n, ..)| n.data == name.data)
                            }
                            _ => false,
                        })
                        .unwrap_or(false);
                    if !known {
                        ordered.push(d.clone());
                    }
                }
                let methods = ordered;
                for decl in methods.iter() {
                    if let Decl::Def {
                        name: def_name,
                        params,
                        ret_type: _,
                        body,
                        ..
                    } = decl
                    {
                        ret = Raw::App(
                            Box::new(ret),
                            Box::new(Raw::Lam(
                                def_name.clone().map(|_| SmolStr::new("this")),
                                Either::Icit(Icit::Expl),
                                Box::new(params.iter().rev().fold(body.clone(), |ret, x| {
                                    Raw::Lam(x.0.clone(), Either::Icit(x.2), Box::new(ret))
                                })),
                            )),
                            Either::Icit(Icit::Expl),
                        );
                    }
                }
                let ret_type = trait_params.iter().fold(
                    Raw::App(
                        Box::new(Raw::Var(trait_name.clone())),
                        Box::new(name.clone()),
                        Either::Icit(Icit::Impl),
                    ),
                    |a, b| Raw::App(Box::new(a), Box::new(b.clone()), Either::Icit(Icit::Impl)),
                );
                let (_, _, mut c) = self.infer_owned(
                    cxt,
                    Decl::Def {
                        // 合成实例 def 不带源码位置：名字 span 若复用 impl 头的
                        // trait 名 token，def-site hover 会把「impl Show」的 Show
                        // 指向它自己（jump-to-self，L13 同款用 empty_span）。
                        name: empty_span(SmolStr::new(&typ_name)),
                        params: params.clone(),
                        ret_type,
                        body: ret,
                        // synthesized trait dictionary record: its body is a
                        // record literal wrapping method lambdas (methods refer
                        // back to this dictionary via neutral Decl values). The
                        // dictionary construction itself is non-recursive; method
                        // dispatch recursion is outside the def self-call model.
                        trusted: true,
                    },
                )?;
                // ── `static def`（缺口特性 #14）──────────────────────────
                // 静态方法**不挂 `this`**：不参与记录，按限定名 `Type.method`
                // 登记成顶层 def（L12 的字典名已经是扁平键，构造子就用 `Name.mk`）。
                // 只支持实例类型写成裸名（`impl Foo { … }`）的情形：泛型实例
                // （`impl[T] … for T`）的静态方法需要按实例实例化命名空间，
                // 那是另一层机制，这里明确不支持而不是静默登记到错误的名字下。
                let mut c = c;
                if !statics.is_empty() {
                    let Some(type_key) = (match &name {
                        Raw::Var(n) => Some(n.data.to_string()),
                        _ => None,
                    }) else {
                        return Err(Error::new(
                            "`static def` 只支持实例类型为裸类型名（例：impl Foo { static def f … }）"
                                .to_owned(),
                        ));
                    };
                    for st in statics.iter() {
                        let Decl::Def {
                            name: m_name,
                            params: m_params,
                            ret_type: m_ret,
                            body: m_body,
                            trusted: m_trusted,
                        } = st
                        else {
                            continue;
                        };
                        let qualified = m_name
                            .clone()
                            .map(|_| SmolStr::new(format!("{}.{}", type_key, m_name.data)));
                        let (_, _, nc) = self.infer_owned(
                            c,
                            Decl::Def {
                                name: qualified,
                                params: m_params.clone(),
                                ret_type: m_ret.clone(),
                                body: m_body.clone(),
                                trusted: *m_trusted,
                            },
                        )?;
                        c = nc;
                    }
                }
                Ok((DeclTm::TraitImpl, Val::U(0), c))
            }
        }
    }

/// 构造子返回类型良构性：实例化构造子类型的全部绑定器后，ret 的
    /// WHNF 必须是 `enum_name` 的 `Sum`，且其隐式参数位逐一等于 telescope
    /// 内的 bare rigid。允许构造子重绑定参数（`p[A,B](a,b) -> Pack[A][B]
    /// a b`——使用点经特化方程解回枚举参数，v3_multi_index_gadt 钉），
    /// 拒绝参数位为非变量的特化（`c -> Foo[Bool]`）与非本 enum 的 ret
    /// （`c -> Nat`）：后者向构造子名字空间注入永不匹配任何模式的
    /// phantom 值，对覆盖检查完备的 match 在封闭输入上卡死。
    /// **命名空间派发**：用 `Type.method` 限定 def 做 inherent 方法派发。
    ///
    /// 存在理由：inherent 方法的记录派发（`trait_wrap` 的通用路径）会留下
    /// **部分应用**（尾部字典隐式 `$$` 没填），接收者类型随之变成 `Π($$$ : …)`，
    /// 一旦再投影就全线失败（`xs.foldl` / `ys.snoc`）；而且索引族/复合自类型上的
    /// 实例匹配要解「刚性对刚性」的等式，普通匹配做不到。
    ///
    /// 限定 def 是一等公民函数：`this` 的 domain 写着自类型形状（如
    /// `List[Product[T, B]]`），与接收者类型做一级结构匹配即可解出**全部** impl
    /// 参数，然后逐个显式应用——不依赖隐式插入，也不经过求解器。
    ///
    /// `None` = 不适用（无限定 def / 形状对不上）；`Some(r)` = 已尝试，结果交给调用方。
    fn namespace_project(
        &mut self,
        cxt: &Cxt,
        f: &Span<SmolStr>,
        recv: &Raw,
        recv_ty: Val,
    ) -> Option<Result<(Tm, Val), Error>> {
        let decl = cxt.decl();
        // 归一：构造子值类型（`SumCase`）的**族**才是 `Sum`——GADT 分支里的接收者
        // （`case cons(x, xs) => xs.foldl`）就是这种形态，不归一会被直接判「不适用」。
        let recv_norm = match &recv_ty {
            Val::SumCase { typ, .. } => self.force_deep(decl, (*typ).as_ref().clone()),
            _ => recv_ty.clone(),
        };
        let sname = match &recv_norm {
            Val::Sum(n, _, _) => n.clone(),
            _ => return None,
        };
        let qualified = format!("{}.{}", sname.data, f.data);

        let def_ty = cxt.decl_get(&qualified)?.ty.clone();
        // 用 fresh rigid 逐个应用 closure，搭出 `this` 的**符号 domain**
        // （直接取未实例化的 `bdom` 会让层级/引用全错）。
        let mut walk = self.force(decl, def_ty.clone());
        let mut binders: Vec<(Lvl, Icit)> = Vec::new();
        let mut self_pat: Option<Val> = None;
        loop {
            let Val::Pi(bname, icit, bdom, closure) = self.force(decl, walk.clone()) else {
                break;
            };
            if bname.data == "this" {
                self_pat = Some((*bdom).clone());
                break;
            }
            let lvl = Lvl(cxt.lvl.0 + binders.len() as u32);
            binders.push((lvl, icit));
            let fresh = Val::Rigid(lvl, List::new());
            walk = self.closure_apply(decl, &closure, fresh);
        }

        let pat = self.force_deep(decl, self_pat?);
        let mut subst: rustc_hash::FxHashMap<u32, Val> = Default::default();
        if !match_val_pat(&pat, &recv_norm, &mut subst) {
            return None;
        }
        if *NS_DBG_ON {
            eprintln!(
                "[ns] {} recv_norm = {}",
                qualified,
                pretty_tm(0, cxt.names(), &self.quote(decl, cxt.lvl, recv_norm.clone())),
            );
            eprintln!("[ns] {} pat = {:?}", qualified, pat);
            eprintln!("[ns] {} subst = {:?}", qualified, subst);
        }
        let mut app: Raw = Raw::Var(f.clone().map(|_| SmolStr::new(&qualified)));
        let mut cur_ty = self.force(decl, def_ty);
        for (lvl, icit) in binders.iter() {
            let Val::Pi(_, _, bdom, closure) = self.force(decl, cur_ty.clone()) else {
                return None;
            };
            let v = self.force_deep(decl, subst.get(&lvl.0)?.clone());
            if *NS_DBG_ON {
                eprintln!("[ns] {} binder arg = {:?}", qualified, v);
            }
            let idx = {
                let tm = self.quote(decl, cxt.lvl, v.clone());
                self.intern_quoted(tm, (*bdom).clone())
            };
            app = Raw::App(Box::new(app), Box::new(Raw::Quoted(idx)), Either::Icit(*icit));
            cur_ty = self.closure_apply(decl, &closure, v);
        }
        let app = Raw::App(Box::new(app), Box::new(recv.clone()), Either::Icit(Icit::Expl));

        Some(self.infer_expr(cxt, app))
    }
    fn check_ctor_wf(
        &mut self,
        cxt: &Cxt,
        enum_name: &str,
        ctor_name: &str,
        ctor_vtyp: &Val,
    ) -> Result<(), Error> {
        let decl = cxt.decl();
        let base = cxt.lvl.0;
        let mut ty = ctor_vtyp.clone();
        let mut bound = 0u32;
        let ret = loop {
            match self.force(decl, ty) {
                Val::Pi(_, _, _, closure) => {
                    let u = Val::vvar(Lvl(base + bound));
                    bound += 1;
                    ty = self.closure_apply(decl, &closure, u);
                }
                ret => break ret,
            }
        };
        let ret_sum = match self.force(decl, ret) {
            s @ Val::Sum(..) => s,
            _ => {
                return Err(Error::new(format!(
                    "构造子 {ctor_name} 的返回类型不是和类型"
                )))
            }
        };
        let (sname, sparams) = match &ret_sum {
            Val::Sum(n, ps, _) => (n, ps),
            _ => unreachable!(),
        };
        if sname.data != enum_name {
            return Err(Error::new(format!(
                "构造子 {ctor_name} 的返回类型是 {}，不是 {enum_name}",
                sname.data
            )));
        }
        let non_rigid = sparams
            .iter()
            .filter(|(_, _, _, i)| *i == Icit::Impl)
            .map(|(_, v, _, _)| v.as_ref())
            .find(|v| {
                !matches!(v, Val::Rigid(l, sp) if base <= l.0 && l.0 < base + bound && sp.is_empty())
            });
        if let Some(v) = non_rigid {
            let _ = v;
            return Err(Error::new(format!(
                "构造子 {ctor_name} 的返回类型参数必须是 {enum_name} 的参数变量（参数不得特化，特化请用显式索引）"
            )));
        }
        Ok(())
    }

    /// L10：接收者方法调用脱糖。`x.foo(args)` 在投影字段查找失败后，扫全部
    /// trait 方法表找同名方法，对每个候选以 `(接收者类型, Any×out位数)` 构造
    /// 断言让 Synth 试解；命中后拼一个 Let 包裹的「实例参数应用」项交给常规
    /// 推断（`$this` / `$$` 合成参数 + 方法 β 应用）。找不到可解候选报
    /// `has no object`（与 L09 的投影失败口径一致）。
    /// `Tm` → `Raw` 的回写（2026-12-09，旧 L13a 修法回移植）：期望类型定向派发与
    /// 「具体化实参的应用链」都要把已检查的项送回语法层再精化。只走规范形态；
    /// 无法走查的形态返回 None（调用方退回更保守的路径）。
    fn tm_to_raw(&self, cxt: &Cxt, tm: &Tm) -> Option<Raw> {
        Some(match tm {
            Tm::Var(ix) => {
                let name = cxt.names().iter().nth(ix.0 as usize)?.clone();
                Raw::Var(empty_span(name))
            }
            Tm::Decl(n) | Tm::Prim(n) => Raw::Var(empty_span(n.clone())),
            Tm::U(u) => Raw::U(*u),
            Tm::LiteralType => Raw::Var(empty_span(SmolStr::new("String"))),
            Tm::LiteralIntro(s) => Raw::LiteralIntro(s.clone()),
            Tm::App(f, a, i) => Raw::App(
                Box::new(self.tm_to_raw(cxt, f)?),
                Box::new(self.tm_to_raw(cxt, a)?),
                Either::Icit(*i),
            ),
            Tm::Obj(h, n) => Raw::Obj(Box::new(self.tm_to_raw(cxt, h)?), n.clone()),
            Tm::Pi(n, i, a, b) => Raw::Pi(
                n.clone(),
                *i,
                Box::new(self.tm_to_raw(cxt, a)?),
                Box::new(self.tm_to_raw(cxt, b)?),
            ),
            Tm::Lam(n, i, b) => Raw::Lam(
                n.clone(),
                Either::Icit(*i),
                Box::new(self.tm_to_raw(cxt, b)?),
            ),
            Tm::Sum(n, params, _) => {
                let mut out = Raw::Var(n.clone());
                for (_, v, _, i) in params.iter() {
                    out = Raw::App(Box::new(out), Box::new(self.tm_to_raw(cxt, v)?), Either::Icit(*i));
                }
                out
            }
            Tm::SumCase { case_name, datas, .. } => {
                let mut out = Raw::Var(case_name.clone());
                for (_, v, i) in datas.iter() {
                    out = Raw::App(Box::new(out), Box::new(self.tm_to_raw(cxt, v)?), Either::Icit(*i));
                }
                out
            }
            _ => return None,
        })
    }

    /// `Raw` 里的**变量替换**：`Raw::Var(name)` → `rep`（不在同名绑定器下替换，
    /// 避免遮蔽捕获）。只用于期望类型定向派发：把 trait 的 out 参数名换成期望项。
    fn raw_subst_var(t: &Raw, name: &str, rep: &Raw) -> Raw {
        match t {
            Raw::Var(x) if x.data == name => rep.clone(),
            Raw::Var(_) | Raw::U(_) | Raw::LiteralIntro(_) | Raw::Quoted(_) => t.clone(),
            Raw::Hole(_) => t.clone(),
            Raw::Obj(h, f) => Raw::Obj(Box::new(Self::raw_subst_var(h, name, rep)), f.clone()),
            Raw::App(f, a, i) => Raw::App(
                Box::new(Self::raw_subst_var(f, name, rep)),
                Box::new(Self::raw_subst_var(a, name, rep)),
                i.clone(),
            ),
            Raw::Lam(x, i, b) => Raw::Lam(
                x.clone(),
                i.clone(),
                Box::new(Self::raw_subst_var(b, name, rep)),
            ),
            Raw::Pi(x, i, a, b) => Raw::Pi(
                x.clone(),
                *i,
                Box::new(Self::raw_subst_var(a, name, rep)),
                Box::new(Self::raw_subst_var(b, name, rep)),
            ),
            Raw::Let(x, ty, v, b) => Raw::Let(
                x.clone(),
                Box::new(Self::raw_subst_var(ty, name, rep)),
                Box::new(Self::raw_subst_var(v, name, rep)),
                Box::new(Self::raw_subst_var(b, name, rep)),
            ),
            Raw::Match(s, arms) => Raw::Match(
                Box::new(Self::raw_subst_var(s, name, rep)),
                arms.iter()
                    .map(|(p, b)| (p.clone(), Self::raw_subst_var(b, name, rep)))
                    .collect(),
            ),
            Raw::Sum(n, params, cases, u) => Raw::Sum(
                n.clone(),
                params
                    .iter()
                    .map(|(x, i, t)| (x.clone(), *i, Self::raw_subst_var(t, name, rep)))
                    .collect(),
                cases.clone(),
                *u,
            ),
            Raw::SumCase { typ, case_name, datas } => Raw::SumCase {
                typ: Box::new(Self::raw_subst_var(typ, name, rep)),
                case_name: case_name.clone(),
                datas: datas
                    .iter()
                    .map(|(x, v, i)| (x.clone(), Self::raw_subst_var(v, name, rep), *i))
                    .collect(),
            },
        }
    }
    /// 投影/成员访问的字段候选（name span、名字、字段类型值）：
    /// - Sum 索引参数槽；
    /// - 单构造子 struct/class（`.mk`）构造子的 Π 链绑定器（用接收者参数
    ///   实例化隐式枚举参数，构造子类型在接收者上下文里求值）；
    /// - 构造子值（SumCase）的字段（族类型参数 + 各字段 Π 绑定器）。
    fn member_candidates(
        &self,
        cxt: &Cxt,
        recv_tm: &Tm,
        ty: &Val,
    ) -> Vec<(Span<()>, SmolStr, Val)> {
        let decl = cxt.decl();
        let mut out: Vec<(Span<()>, SmolStr, Val)> = Vec::new();
        match ty {
            Val::Sum(_, params, cases) => {
                for (pn, _, pty, _) in params.iter() {
                    out.push((pn.to_span(), pn.data.clone(), (**pty).clone()));
                }
                if cases.len() == 1 && cases[0].data.contains(".mk") {
                    if let Some(e) = cxt.decl_get(&cases[0].data) {
                        let impl_vals: Vec<Val> = params
                            .iter()
                            .filter(|(_, _, _, i)| *i == Icit::Impl)
                            .map(|(_, v, _, _)| (**v).clone())
                            .collect();
                        let mut impl_idx = 0usize;
                        let mut cty = e.ty.clone();
                        let mut recv_val_cached: Option<Val> = None;
                        loop {
                            match self.force(decl, cty) {
                                Val::Pi(bname, _icit, bdom, closure) => {
                                    out.push((bname.to_span(), bname.data.clone(), (*bdom).clone()));
                                    let u = if impl_idx < impl_vals.len() {
                                        let v = impl_vals[impl_idx].clone();
                                        impl_idx += 1;
                                        v
                                    } else if !tm_uses_env_slot(&closure.1, 0, 0) {
                                        Val::U(0)
                                    } else {
                                        // 与 infer 的字段查找同款：接收者只求值一次。
                                        let rv = match &recv_val_cached {
                                            Some(v) => v.clone(),
                                            None => {
                                                let v = self.eval(decl, &cxt.env, recv_tm);
                                                recv_val_cached = Some(v.clone());
                                                v
                                            }
                                        };
                                        match super::project(&rv, &bname) {
                                            Some(p) => p,
                                            None => Val::Obj(
                                                Rc::new(rv),
                                                bname.clone(),
                                                List::new(),
                                            ),
                                        }
                                    };
                                    cty = self.closure_apply(decl, &closure, u);
                                }
                                _ => break,
                            }
                        }
                    }
                }
            }
            Val::SumCase {
                typ,
                case_name,
                datas,
            } => {
                let (sname, params) = match self.force(decl, (**typ).clone()) {
                    Val::Sum(sname, params, _) => (sname, params),
                    _ => return out,
                };
                for (pn, _, pty, _) in params.iter() {
                    out.push((pn.to_span(), pn.data.clone(), (**pty).clone()));
                }
                let ctor_key = format!("{}.{}", sname.data, case_name.data);
                if let Some(e) = cxt.decl_get(&ctor_key) {
                    let impl_vals: Vec<Val> = params
                        .iter()
                        .filter(|(_, _, _, i)| *i == Icit::Impl)
                        .map(|(_, v, _, _)| (**v).clone())
                        .collect();
                    let mut impl_idx = 0usize;
                    let mut cty = e.ty.clone();
                    let mut recv_val_cached: Option<Val> = None;
                    loop {
                        match self.force(decl, cty) {
                            Val::Pi(bname, _icit, bdom, closure) => {
                                out.push((bname.to_span(), bname.data.clone(), (*bdom).clone()));
                                let u = if impl_idx < impl_vals.len() {
                                    let v = impl_vals[impl_idx].clone();
                                    impl_idx += 1;
                                    v
                                } else if !tm_uses_env_slot(&closure.1, 0, 0) {
                                    Val::U(0)
                                } else if let Some((_, v, _)) =
                                    datas.iter().find(|(n, _, _)| n.data == bname.data)
                                {
                                    (**v).clone()
                                } else {
                                    let rv = match &recv_val_cached {
                                        Some(v) => v.clone(),
                                        None => {
                                            let v = self.eval(decl, &cxt.env, recv_tm);
                                            recv_val_cached = Some(v.clone());
                                            v
                                        }
                                    };
                                    match super::project(&rv, &bname) {
                                        Some(p) => p,
                                        None => Val::Obj(
                                            Rc::new(rv),
                                            bname.clone(),
                                            List::new(),
                                        ),
                                    }
                                };
                                cty = self.closure_apply(decl, &closure, u);
                            }
                            _ => break,
                        }
                    }
                }
            }
            _ => {}
        }
        out
    }

    /// 把 trait 方法的声明签名渲染成 hover 串（`(this: Self) → ...`）。
    /// 只在观察面命中时调用；用临时上下文绑定 trait 参数（隐式 `Hole` 参数
    /// 域按 `Type 0`，与生成 enum 的参数口径一致），返回前回滚 meta 状态
    /// ——纯观察路径不得改变待解约束。
    fn render_trait_method_type(
        &mut self,
        cxt: &Cxt,
        trait_params: &[(Span<SmolStr>, Raw, Icit)],
        m_params: &[(Span<SmolStr>, Raw, Icit)],
        m_ret: &Raw,
    ) -> Option<String> {
        let snap = self.meta_snapshot();
        let mut out: Option<String> = None;
        'blk: {
            let mut tcxt = cxt.clone();
            for (pn, pty, picit) in trait_params.iter() {
                let ty_val = if *picit == Icit::Impl && matches!(pty, Raw::Hole(_)) {
                    Val::U(0)
                } else {
                    let Ok((tm, _)) = self.infer_expr(&tcxt, pty.clone()) else { break 'blk; };
                    self.eval(tcxt.decl(), &tcxt.env, &tm)
                };
                tcxt = tcxt.bind(
                    pn.clone(),
                    Rc::new(self.quote(tcxt.decl(), tcxt.lvl, ty_val.clone())),
                    ty_val,
                );
            }
            let self_span = trait_params
                .first()
                .map(|x| x.0.clone())
                .unwrap_or_else(|| empty_span(SmolStr::new("Self")));
            let mut mty = m_ret.clone();
            for (pn, pty, picit) in m_params.iter().rev() {
                mty = Raw::Pi(pn.clone(), *picit, Box::new(pty.clone()), Box::new(mty));
            }
            mty = Raw::Pi(
                self_span.clone().map(|_| SmolStr::new("this")),
                Icit::Expl,
                Box::new(Raw::Var(self_span.map(|_| SmolStr::new("Self")))),
                Box::new(mty),
            );
            if let Ok((tm, _)) = self.infer_expr(&tcxt, mty) {
                let v = self.eval(tcxt.decl(), &tcxt.env, &tm);
                out = Some(self.render_val(&tcxt, v));
            }
        }
        self.meta_restore(snap);
        out
    }

    fn trait_wrap(
        &mut self,
        cxt: &Cxt,
        t: Span<SmolStr>,
        a: Val,
        x: Box<Raw>,
        tm: Tm,
        receiver_span: Span<()>,
    ) -> Result<Option<(Tm, Val)>, Error> {
        let decl = cxt.decl();
        // L12 Val 级求解：接收者类型直接作为断言第 1 实参（不再经 Typ 桥）。
        // 门槛与原 to_typ 同口径：只有可作类型的接收者才尝试 trait 候选，
        // 其余保留原投影错误（has no field / cannot project field）。
        let recv_typ = self.force_deep(decl, a);
        // 门槛：只有「可作类型」的接收者才尝试 trait 候选。
        //
        // 基元类型（`String` 的 `val` 是 `Val::LiteralType`）也是类型；
        // **未解 meta（`Flex`）与 `Pi` 也放行**：`cong(x => x + b, e1)` 里 lambda 的域
        // 是 fresh meta（`cong` 的 A 还没被 `e1`/期望类型钉住），`x + b` 的接收者类型
        // 就是 `Flex`——不让候选留下就只能报 `cannot project field +`（`theorem_proving`
        // 的 `add_cong` 即此）。放行后由后续合一钉住实例（旧 L13a 2026-12-10 的同一修法）。
        let typ_ok = matches!(
            &recv_typ,
            Val::Sum(..) | Val::U(_) | Val::LiteralType | Val::Pi(..) | Val::Flex(..)
        ) || matches!(&recv_typ, Val::Rigid(_, sp) if sp.is_empty());
        if !typ_ok {
            return Ok(None);
        }
        // 观察面：接收者类型上可用的 trait/inherent 方法补全（与 L13 的
        // failure/success 双路径补全同口径——补全键统一指向接收者 span）。
        if self.lsp_collect {
            let recv_is_sum = matches!(&recv_typ, Val::Sum(..) | Val::SumCase { .. });
            let mut seen: Vec<String> = Vec::new();
            for (tn, (_, _, methods)) in self.trait_definition.iter() {
                let ok = self.trait_solver.receiver_match_count(tn, &recv_typ) > 0
                    || (tn.starts_with("$inherent") && recv_is_sum);
                if !ok {
                    continue;
                }
                for m in methods.iter() {
                    let name = m.0.data.to_string();
                    if !seen.contains(&name) {
                        seen.push(name.clone());
                        self.completion_table.push((receiver_span, name));
                    }
                }
            }
        }
        // ── inherent 方法：先走**命名空间派发** ─────────────────────────
        // 必须在「候选求解」之前判：inherent 的毯式实例在索引族/复合自类型上常常
        // 解不出来（`synth` 返回 None），那份「has no object」的错误会把后面的
        // 命名空间路径整个挡掉。
        //
        // 只对**声明了该方法的 inherent trait** 生效：非 inherent trait（`Add` 等）
        // 今天走通用路径是对的，抢过来反而会回归（`string` 的 `+`）。
        if self.trait_definition.iter().any(|(n, (_, _, ms))| {
            n.starts_with("$inherent") && ms.iter().any(|m| m.0.data == t.data)
        }) {
            if let Some(r) = self.namespace_project(cxt, &t, &x, recv_typ.clone()) {
                return r.map(Some);
            }
        }
        // 通配实参（out 位/后续参数）：未解 Flex 在 val_match 里匹配一切。
        let wildcard = Val::Flex(MetaVar(u32::MAX), List::new());
        // 期望类型提示（2026-12-09，旧 L13a 修法回移植）：`check` 在投影位置设置；
        // 只在同名方法、且该 trait 恰有一个 out 位时生效。
        let hint: Option<Val> = self
            .out_hint
            .as_ref()
            .filter(|(m, _)| m.as_str() == t.data.as_str())
            .map(|(_, e)| e.clone());
        let mut traits = Vec::new();
        let mut has_method = false;
        // 直接借用方法表：旧实现每次 trait_wrap 都深克隆整张
        // trait_definition（含每个 trait 的全部方法 Raw）。
        // **候选顺序不是语义**：多个 trait 可声明同名方法（`impl Boolean { def && }` 与
        // `impl Bool { def && }` 就是两个 `$inherent` 候选），收集顺序不能直接决定派发。
        // 旧实现取「收集到的第一个」；按 trait 名排序后先撞到不适用候选，实测使
        // `examples/hdl_ripple_adder.typort` 由 Ok 变 `can't unify Bool == Boolean`
        // （2026-12-26 merge 复核，docs/l13a-review-fixes-2026-12-25.md §5）。
        // 修法：收集后 ① 按 trait 名排序（确定性）；② 取第一个**接收者实例匹配**的候选。
        for (trait_name, (trait_params, out_param, methods)) in self.trait_definition.iter() {
            let Some(method) = methods.iter().find(|m| m.0.data == t.data) else {
                continue;
            };
            has_method = true;
            let len = out_param.iter().filter(|x| !**x).count();
            let mut args = vec![wildcard.clone(); len];
            if !args.is_empty() {
                args[0] = recv_typ.clone();
            }
            // **具体化 trait 实参**（2026-12-09，旧 L13a 修法回移植）：只对**无 out 位**
            // 的 trait 做——有 out 位时过滤后的断言位置与合成 let 的参数位对不齐。
            // 具体化后方法签名里的参数类型跟着实例化，`x => x.zz_expr` 的 x 不再是
            // 未解 meta（此前整片 cannot project field）。
            let mut instantiated: Option<Vec<Val>> = None;
            if out_param.iter().all(|x| !*x) && !args.is_empty() {
                if let Some(filled) = self
                    .trait_solver
                    .instantiate_for(trait_name, &recv_typ, &wildcard)
                {
                    if filled.len() == args.len() {
                        args = filled.clone();
                        instantiated = Some(filled);
                    }
                }
            }
            self.trait_solver.clean();
            let assertion = Assertion {
                name: trait_name.clone(),
                arguments: args.clone(),
            };
            let synth_outcome = match &hint {
                Some(exp) if out_param.iter().filter(|x| **x).count() == 1 => self
                    .trait_solver
                    .synth_hinted_outcome(assertion, out_param, exp),
                _ => self.trait_solver.synth_outcome(assertion),
            };
            // 求解器分档直接消费：只有 NoSolution 才落到后面的"has no object"；
            // 预算耗尽 / 内部不变量破坏是"判不出来"，必须返回诚实错误（不能
            // 伪装成没有实例，也不能 panic——LSP 常驻进程）。
            let synth_ok = match &synth_outcome {
                SynthOutcome::Solved(_) => true,
                SynthOutcome::Failed(SynthFailure::NoSolution) => false,
                SynthOutcome::Failed(SynthFailure::BudgetExhausted) => {
                    self.note_unify_kind(super::UnifyKind::Fuel);
                    let recv_disp =
                        pretty_tm(0, cxt.names(), &self.quote(decl, cxt.lvl, recv_typ.clone()));
                    return Err(Error::new(format!(
                        "typeclass solving exceeded the effort budget (1000 steps) while resolving method `{}` of trait `{}` on `{}` (the instance search may be cyclic or too large)",
                        t.data, trait_name, recv_disp
                    )));
                }
                SynthOutcome::Failed(SynthFailure::InvariantBroken) => {
                    self.note_unify_kind(super::UnifyKind::Undecided);
                    let recv_disp =
                        pretty_tm(0, cxt.names(), &self.quote(decl, cxt.lvl, recv_typ.clone()));
                    return Err(Error::new(format!(
                        "typeclass solver aborted while resolving method `{}` of trait `{}` on `{}`: internal invariant violated (resume with empty subgoals)",
                        t.data, trait_name, recv_disp
                    )));
                }
            };
            if *TW_DBG_ON {
                eprintln!("[trait_wrap] method={} trait={} synth={} args={:?}", t.data, trait_name, synth_ok, args);
                if let Some(insts) = self.trait_solver.class_instances.get(trait_name.as_str()) {
                    for inst in insts.iter().take(3) {
                        eprintln!("   [inst] {}{:?}", inst.assertion.name, inst.assertion.arguments);
                    }
                }
            }
            if synth_ok {
                traits.push((
                    trait_name.clone(),
                    trait_params.clone(),
                    method.clone(),
                    instantiated,
                    out_param.clone(),
                ));
            }
        }
        // ── 临时测量探针（L13A_TW_PROBE）──────────────────────────────────
        // 派发点 = 「同名方法有 ≥2 个可解候选 + 接收者类型不可判定」。记录收集序
        // 首个（= 当前实际选中）与排序后首个（= 确定性序会选中），以及接收者
        // 头部 meta，供声明收尾报告最终类型——deferred-dispatch 可行性测量的
        // 原始证据。探针关闭时零成本（`LazyLock` + 一次 false 分支）。
        if *TW_PROBE_ON && traits.len() > 1 && !matches!(&recv_typ, Val::Sum(..) | Val::SumCase { .. }) {
            let mut cands_sorted: Vec<String> = traits.iter().map(|c| c.0.to_string()).collect();
            cands_sorted.sort();
            let head_meta = match &recv_typ {
                Val::Flex(m, _) => Some(m.0),
                _ => None,
            };
            self.tw_probe.push(TwProbeEntry {
                method: t.data.clone(),
                chosen: traits[0].0.to_string(),
                sorted_first: cands_sorted[0].clone(),
                cands_sorted,
                recv: recv_typ.clone(),
                head_meta,
                reported: std::cell::Cell::new(false),
            });
        }
        // 候选选择（确定性 + 适用性）：
        // - 具体接收者（`Sum` / `SumCase`）：按 trait 名排序消除顺序漂移，并取第一个
        //   `receiver_match_count > 0`（与观察面补全同一实例匹配谓词）的候选；
        // - **不可判定接收者（`Flex`/`Pi` 等）**：实例匹配对未解 meta 无区分力（实测
        //   `||` 的 Flex 接收者在 `$inherent Bool` 与 `$inherent$Boolean#0` 上都报 1），
        //   按收集序取第一个会让**哈希收集顺序决定成败**（`examples/hdl_ripple_adder`
        //   由 Ok 变 `can't unify Bool == Boolean`，见 docs/l13a-deferred-dispatch.md §2）。
        //   在 def 体的候选搜索上下文里（`def_search` 为 Some）：按 trait 名字典序枚举，
        //   被完整检查反驳就回滚并换下一个候选重跑（`infer_def_with_search`）——通过的那
        //   次尝试被完整类型检查验证过，穷尽则报规范序首个尝试的错误；结果与候选收集
        //   顺序无关（理由见 [`DefSearch`]）。
        //   **不在搜索上下文时（顶层 `println` 实参、class Phase A 类型探测等）保留旧
        //   的收集序「先留一个、后续合一钉住」**——这是诚实记录的残差，见该文档 §5。
        let recv_decidable = matches!(&recv_typ, Val::Sum(..) | Val::SumCase { .. });
        let matched = if recv_decidable && traits.len() > 1 {
            traits.sort_by(|a, b| a.0.cmp(&b.0));
            traits
                .iter()
                .position(|c| self.trait_solver.receiver_match_count(c.0.as_str(), &recv_typ) > 0)
                .map(|i| traits.remove(i))
        } else if !recv_decidable && traits.len() > 1 && self.def_search.is_some() {
            // **不可判定接收者的确定性派发**（docs/l13a-deferred-dispatch.md §4）：
            // 不按收集序「先取一个、后续合一钉住」——实例匹配对未解 meta 没有区分力
            // （`||` 的 Flex 接收者对两个 `$inherent` 都报 1），那样哈希收集序会决定
            // 成败（`hdl_ripple_adder` 的 `can't unify Bool == Boolean`）。
            // 改为按 trait 名字典序枚举：先取首个；若本 def 的完整检查失败，
            // `infer_def_with_search` 回滚到 def 起始状态并换下一个候选重跑。
            // 通过的那次尝试被完整类型检查验证过 ⇒ 不依赖接收者类型的「猜」。
            traits.sort_by(|a, b| a.0.cmp(&b.0));
            let cands: Vec<String> = traits.iter().map(|c| c.0.to_string()).collect();
            let idx = self
                .def_search
                .as_mut()
                .map(|ds| ds.choose(&cands))
                .unwrap_or(0);
            Some(traits.remove(idx))
        } else {
            None
        };
        let Some((
            trait_name,
            trait_params,
            (methods_name, methods_params, ret_type, _default),
            instantiated,
            out_param,
        )) = matched.or_else(|| traits.into_iter().next())
        else {
            if has_method {
                // 只在错误路径才渲染接收者（成功派发不付 pretty 成本）。
                let recv_disp = pretty_tm(0, cxt.names(), &tm);
                return Err(Error::new(format!(
                    "`{}`: has no object `{}`",
                    recv_disp, t.data
                ))
                .with_span_if_none(Some(t.to_span())));
            }
            return Ok(None);
        };
        // 观察面：trait 方法使用处 hover（定义处指向 trait 声明里的方法名；
        // 渲染串用声明签名，声明期上下文经 render_trait_method_type 重建）。
        if self.lsp_collect && self.hover_wanted(t.to_span()) {
            if let Some((trait_params_def, _, methods)) =
                self.trait_definition.get(trait_name.as_str()).cloned()
            {
                if let Some((m_span, m_params, m_ret, _)) =
                    methods.iter().find(|m| m.0.data == t.data)
                {
                    if let Some(s) =
                        self.render_trait_method_type(cxt, &trait_params_def, m_params, m_ret)
                    {
                        self.push_hover_rendered(t.to_span(), m_span.to_span(), &s);
                    }
                }
            }
        }
        // ── inherent trait：命名空间派发兜底（本轮既有机制） ───────────────
        // 通用记录路径在多参数 trait 上会留下部分应用（尾部字典没填）；索引族/复合
        // 自类型还会撞「刚性对刚性」。inherent 方法的限定 def 是一等公民，用结构匹配
        // 解出全部 impl 参数再显式应用。非 inherent trait（`Add` 等）不走这条。
        if trait_name.starts_with("$inherent") {
            let recv_deep = self.force_deep(decl, recv_typ.clone());
            if let Some(r) = self.namespace_project(cxt, &t, &x, recv_deep) {
                return r.map(Some);
            }
        }
        // **out 位钉成期望类型**（2026-12-09，旧 L13a 修法回移植）：期望已知且 trait
        // 恰一个 out 位时，把合成项断言里该位、返回类型以及方法参数里的 out 参数名
        // 都换成期望项（`quote` → `tm_to_raw` 引回）。否则派发项的 out 是未解 meta，
        // 兜底实例（`impl[T] Into[T] for T`）会先把它解成 Self。
        let out_pos = out_param.iter().position(|x| *x);
        let exp_raw: Option<Raw> = hint
            .as_ref()
            .filter(|_| out_param.iter().filter(|x| **x).count() == 1)
            .and_then(|exp| {
                let tm = self.quote(decl, cxt.lvl, exp.clone());
                self.tm_to_raw(cxt, &tm)
            });
        let (ret_type, methods_params) = match (&exp_raw, out_pos) {
            (Some(exp), Some(oi)) if oi > 0 => {
                let out_name = trait_params[oi].0.data.clone();
                let sub = |t: &Raw| Self::raw_subst_var(t, out_name.as_str(), exp);
                (
                    sub(&ret_type),
                    methods_params
                        .iter()
                        .map(|(n, ty, ic)| (n.clone(), sub(ty), *ic))
                        .collect::<Vec<_>>(),
                )
            }
            _ => (ret_type.clone(), methods_params.clone()),
        };
        // 合成项：let $m : Π(params ++ [$$: Trait self params, $this: Self] ++ methodParams)
        //              -> ret = λ... . $$.$m $this args ; $m …
        //
        // **`$$` 必须排在 `$this` 之前**（2026-12-09）：派发项只给一个显式实参，
        // 它之前的隐式位（Self / T / $$）由隐式插入补齐、`x` 落到 `$this` 上；
        // 若 `$$` 排在 `$this` 之后，应用后类型停在 `Π($$: Trait…)`，继续投影会把
        // 接收者当成函数类型 ⇒ 派发 no-candidate。
        let params = {
            let mut params = trait_params.clone();
            params.push((
                methods_name.clone().map(|_| SmolStr::new("$$")),
                {
                    let mut ret =
                        Raw::Var(methods_name.clone().map(|_| SmolStr::new(&trait_name)));
                    for (i, x) in trait_params.iter().enumerate() {
                        let arg = match (&exp_raw, out_param.get(i)) {
                            (Some(exp), Some(true)) if i > 0 => exp.clone(),
                            _ => Raw::Var(x.0.clone()),
                        };
                        ret = Raw::App(Box::new(ret), Box::new(arg), Either::Icit(Icit::Impl));
                    }
                    ret
                },
                Icit::Impl,
            ));
            params.push((
                methods_name.clone().map(|_| SmolStr::new("$this")),
                Raw::Var(methods_name.clone().map(|_| SmolStr::new("Self"))),
                Icit::Expl,
            ));
            params.append(&mut methods_params.clone());
            params
        };
        let body = std::iter::once((
            Raw::Var(methods_name.clone().map(|_| SmolStr::new("$this"))),
            Icit::Expl,
        ))
        .chain(methods_params.iter().map(|x| (Raw::Var(x.0.clone()), x.2)))
        .fold(
            Raw::Obj(
                Box::new(Raw::Var(methods_name.clone().map(|_| SmolStr::new("$$")))),
                methods_name.clone(),
            ),
            |ret, (x, icit)| Raw::App(Box::new(ret), Box::new(x), Either::Icit(icit)),
        );
        let decl_raw = Raw::Let(
            methods_name.clone().map(|x| SmolStr::new(format!("${x}"))),
            Box::new(params.iter().rev().fold(ret_type.clone(), |a, b| {
                Raw::Pi(b.0.clone(), b.2, Box::new(b.1.clone()), Box::new(a))
            })),
            Box::new(params.iter().rev().fold(body, |a, b| {
                Raw::Lam(b.0.clone(), Either::Icit(b.2), Box::new(a))
            })),
            Box::new({
                // **具体化实参的应用链**（2026-12-09）：推导出的 trait 实参作为项喂回
                // `$m`（icit 取合成 let 的 trait 参数位），方法签名里的绑定器类型随之
                // 实例化。任一实参转不回 Raw ⇒ 退回单实参应用。
                let mut call =
                    Raw::Var(methods_name.clone().map(|x| SmolStr::new(format!("${x}"))));
                if let Some(vals) = &instantiated {
                    let raw_args: Option<Vec<Raw>> = vals
                        .iter()
                        .map(|v| {
                            let tm = self.quote(decl, cxt.lvl, v.clone());
                            self.tm_to_raw(cxt, &tm)
                        })
                        .collect();
                    if let Some(raw_args) = raw_args {
                        for (i, a) in raw_args.into_iter().enumerate() {
                            let icit = trait_params.get(i).map(|p| p.2).unwrap_or(Icit::Impl);
                            call = Raw::App(Box::new(call), Box::new(a), Either::Icit(icit));
                        }
                    }
                }
                call
            }),
        );
        // **接收者在项层应用，不再重精化其 Raw**（2026-12-10，旧 L13a 修法回移植）：
        // 接收者表达式已由调用方精化过（`tm`）；把它的 Raw 塞回合成项会让每个投影
        // 重新精化整棵接收者子树（长链因此指数爆炸）。这里只让合成项产生派发 shim，
        // 事后 insert 隐式参数并 `Tm::App` 到 `tm` 上。
        let (shim_tm, shim_ty) = self.infer_expr(cxt, decl_raw)?;
        let (ins_tm, ins_ty) = self.insert(cxt, Ok((shim_tm, shim_ty)))?;
        match self.force(decl, ins_ty) {
            Val::Pi(_, icit, dom, cl) => {
                self.unify_catch(decl, cxt, recv_typ.clone(), (*dom).clone())?;
                // 返回类型若与接收者 binder 无关，不必求值接收者（module 类的
                // 方法返回类型如 `ModuleTree` 就与 this 无关）。
                let ret_ty = if tm_uses_env_slot(&cl.1, 0, 0) {
                    let recv_val = self.eval(decl, &cxt.env, &tm);
                    self.closure_apply(decl, &cl, recv_val)
                } else {
                    self.closure_apply(decl, &cl, Val::U(0))
                };
                Ok(Some((
                    Tm::App(Box::new(ins_tm), Box::new(tm), icit),
                    ret_ty,
                )))
            }
            _ => {
                let recv_disp = pretty_tm(0, cxt.names(), &tm);
                Err(Error::new(format!("`{}`: has no object `{}`", recv_disp, t.data))
                    .with_span_if_none(Some(t.to_span())))
            }
        }    }

    
    /// 被 ≥2 个 trait 声明的方法名（潜在派发歧义点）。按 `trait_table_gen` 缓存：
    /// 任何 TraitDecl 插入后 gen+1，下一次按需重算（O(#traits × #methods)）。
    pub(crate) fn ambiguous_method_names(&self) -> Rc<Vec<SmolStr>> {
        if let Some((table_gen, names)) = self.ambiguous_method_cache.borrow().as_ref() {
            if *table_gen == self.trait_table_gen {
                return Rc::clone(names);
            }
        }
        let mut counts: rustc_hash::FxHashMap<SmolStr, usize> = Default::default();
        for (_, (_, _, methods)) in self.trait_definition.iter() {
            for (mn, ..) in methods.iter() {
                *counts.entry(mn.data.clone()).or_insert(0) += 1;
            }
        }
        let mut names: Vec<SmolStr> = counts
            .into_iter()
            .filter(|(_, c)| *c > 1)
            .map(|(n, _)| n)
            .collect();
        names.sort();
        let names = Rc::new(names);
        *self.ambiguous_method_cache.borrow_mut() = Some((self.trait_table_gen, Rc::clone(&names)));
        names
    }

    /// def 体预扫描：**保守**判定是否需要进入可重试路径。判据是必要条件（一个派发
    /// 歧义点必然来自某个被 ≥2 个 trait 声明的方法名），因此不会漏；命中的普通 def
    /// 只多付一次 body 克隆 + 一次尝试。
    fn def_body_needs_search(&self, body: &Raw) -> bool {
        let names = self.ambiguous_method_names();
        if names.is_empty() {
            return false;
        }
        Self::raw_mentions_method(body, &names)
    }

    fn raw_mentions_method(t: &Raw, names: &[SmolStr]) -> bool {
        match t {
            Raw::Quoted(_) | Raw::Var(_) | Raw::U(_) | Raw::Hole(_) | Raw::LiteralIntro(_) => false,
            Raw::Obj(h, f) => {
                names.iter().any(|n| n == &f.data) || Self::raw_mentions_method(h, names)
            }
            Raw::Lam(_, _, b) => Self::raw_mentions_method(b, names),
            Raw::App(a, b, _) => {
                Self::raw_mentions_method(a, names) || Self::raw_mentions_method(b, names)
            }
            Raw::Pi(_, _, a, b) => {
                Self::raw_mentions_method(a, names) || Self::raw_mentions_method(b, names)
            }
            Raw::Let(_, ty, v, b) => {
                Self::raw_mentions_method(ty, names)
                    || Self::raw_mentions_method(v, names)
                    || Self::raw_mentions_method(b, names)
            }
            Raw::Match(s, arms) => {
                Self::raw_mentions_method(s, names)
                    || arms.iter().any(|(_, b)| Self::raw_mentions_method(b, names))
            }
            Raw::Sum(_, params, _, _) => params
                .iter()
                .any(|(_, _, ty)| Self::raw_mentions_method(ty, names)),
            Raw::SumCase { typ, datas, .. } => {
                Self::raw_mentions_method(typ, names)
                    || datas.iter().any(|(_, v, _)| Self::raw_mentions_method(v, names))
            }
        }
    }

    /// `Decl::Def` 的候选搜索入口（见 [`DefSearch`]）。只在保守预扫描命中时使用；
    /// 每次尝试都是**同一个 def 的完整一轮精化**（含收尾登记），失败则把 Infer 侧
    /// 状态回滚到尝试前、换下一个候选从零再跑。decl 表靠 `cxt.clone()` 的 COW 隔离：
    /// 尝试内第一次 `decl_insert_mut`（递归占位）会拷贝出新表，失败尝试的占位写不进
    /// 外层 `cxt`；通过尝试返回它自己那份表。
    fn infer_def_with_search(&mut self, cxt: Cxt, t: Decl) -> Result<(DeclTm, Val, Cxt), Error> {
        let prev_search = self.def_search.take();
        self.def_search = Some(Box::new(DefSearch::new()));
        let mut first_err: Option<Error> = None;
        let res = loop {
            {
                let ds = self
                    .def_search
                    .as_mut()
                    .expect("infer_def_with_search: def_search 刚被置位");
                ds.begin_attempt();
                ds.attempts = ds.attempts.saturating_add(1);
            }
            let snap = self.def_attempt_snapshot();
            match self.infer_owned_inner(cxt.clone(), t.clone()) {
                Ok(x) => break Ok(x),
                Err(e) => {
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                    let advanced = self
                        .def_search
                        .as_mut()
                        .map(|ds| ds.advance())
                        .unwrap_or(false);
                    let attempts = self.def_search.as_ref().map(|ds| ds.attempts).unwrap_or(0);
                    if !advanced || attempts >= DEF_SEARCH_MAX_ATTEMPTS {
                        break Err(first_err.expect("至少有一次失败尝试"));
                    }
                    self.def_attempt_restore(snap);
                }
            }
        };
        self.def_search = prev_search;
        res
    }

    fn def_attempt_snapshot(&self) -> DefAttemptSnap {
        DefAttemptSnap {
            meta: self.meta_snapshot(),
            mutable_map: self.mutable_map.borrow().clone(),
            accumulated_errors: self.accumulated_errors.len(),
            hover_table: self.hover_table.len(),
            completion_table: self.completion_table.len(),
            inlay_hint_table: self.inlay_hint_table.len(),
            println_spans: self.println_spans.len(),
        }
    }

    fn def_attempt_restore(&mut self, snap: DefAttemptSnap) {
        self.meta_restore(snap.meta);
        *self.mutable_map.borrow_mut() = snap.mutable_map;
        self.accumulated_errors.truncate(snap.accumulated_errors);
        self.hover_table.truncate(snap.hover_table);
        self.completion_table.truncate(snap.completion_table);
        self.inlay_hint_table.truncate(snap.inlay_hint_table);
        self.println_spans.truncate(snap.println_spans);
        self.meta_refuel();
        self.match_cmp_budget.set(super::MATCH_CMP_BUDGET);
        self.reset_unify_kind();
        self.trait_error.replace(None);
        self.trait_error_span.replace(None);
        self.trait_solver.clean();
        self.meta_expanding.borrow_mut().clear();
        self.out_hint = None;
        self.binding_name = None;
    }
    /// 临时测量探针报告（`L13A_TW_PROBE`，证据见 docs/l13a-deferred-dispatch.md）：
    /// 逐条打印本声明期间记录的多候选派发点，并给出**最终**接收者类型与
    /// 「当前选中候选 / 排序首候选」对它的实例匹配数、头部 meta 的求解形态。
    fn tw_probe_report(&self, decl: &super::cxt::Decls, name: &str, ok: bool, base: usize) {
        for e in self.tw_probe.iter().skip(base) {
            if e.reported.get() {
                continue;
            }
            e.reported.set(true);
            let forced = self.force(decl, e.recv.clone());
            let final_desc = self.tw_probe_desc(decl, &forced);
            let chosen_match = self.trait_solver.receiver_match_count(&e.chosen, &forced);
            let sorted_match = self
                .trait_solver
                .receiver_match_count(&e.sorted_first, &forced);
            let head = match e.head_meta {
                None => "none".to_owned(),
                Some(m) => match &self.meta[m as usize] {
                    MetaEntry::Solved(v, _) => format!("solved:{}", self.tw_probe_desc(decl, v)),
                    MetaEntry::Unsolved(_) => "unsolved".to_owned(),
                },
            };
            eprintln!(
                "[tw-probe] decl={} ok={} method={} cands={:?} chosen={} first_sorted={} recv={} final={} chosen_match={} sorted_match={} head_meta={}",
                name,
                ok,
                e.method,
                e.cands_sorted,
                e.chosen,
                e.sorted_first,
                self.tw_probe_desc(decl, &e.recv),
                final_desc,
                chosen_match,
                sorted_match,
                head
            );
        }
    }

    /// 探针用：把值描述成一个稳定的短串（不展开结构）。
    fn tw_probe_desc(&self, decl: &super::cxt::Decls, v: &Val) -> String {
        match self.force(decl, v.clone()) {
            Val::Sum(n, ..) => format!("Sum({})", n.data),
            Val::SumCase { case_name, .. } => format!("SumCase({})", case_name.data),
            Val::Flex(m, sp) => format!("Flex({};sp{})", m.0, sp.len()),
            Val::Pi(..) => "Pi".to_owned(),
            Val::U(u) => format!("U({u})"),
            Val::Rigid(l, sp) => format!("Rigid({};sp{})", l.0, sp.len()),
            Val::LiteralType => "LiteralType".to_owned(),
            Val::LiteralIntro(_) => "LiteralIntro".to_owned(),
            Val::Obj(..) => "Obj".to_owned(),
            Val::Decl(n, _) => format!("Decl({})", n),
            Val::Lam(..) => "Lam".to_owned(),
            Val::Prim(n, _) => format!("Prim({})", n),
            Val::VSub(..) => "VSub".to_owned(),
            Val::Match(..) => "Match".to_owned(),
        }
    }

    pub fn infer_expr(&mut self, cxt: &Cxt, t: Raw) -> Result<(Tm, Val), Error> {
        // 同 check：记录当前源码 span，供 fresh_meta 记下 trait 约束位置，
        // 并在错误没有更具体 span 时回填（LSP 诊断才不会丢到文件头）。
        let sp = if self.source_path_id.is_some() {
            surface::raw_span_pref(&t, self.source_path_id)
        } else {
            empty_span(())
        };
        let has = sp.end_offset > sp.start_offset;
        let saved = self.current_span;
        if has {
            self.current_span = Some(sp);
        }
        let res = self.infer_expr_inner(cxt, t);
        self.current_span = saved;
        res.map_err(|e| e.with_span_if_none(if has { Some(sp) } else { saved }))
    }

    fn infer_expr_inner(&mut self, cxt: &Cxt, t: Raw) -> Result<(Tm, Val), Error> {
        let decl = cxt.decl();
        // 预检查项（缺口特性 #5 的 Phase A 载体）：直接取回已检查的项与类型。
        // 它只由本模块在 class Phase A 里 intern，parser 不产生。
        if let Raw::Quoted(idx) = &t {
            let entry = self.quoted.borrow().get(*idx as usize).cloned();
            return match entry {
                Some(super::QEntry::Term(tm, ty)) => Ok((tm, ty)),
                // 类型值：按**当前层级** quote ⇒ 与复用处的上下文一致（与层级无关）。
                Some(super::QEntry::Type(v)) => {
                    let tm = self.quote(decl, cxt.lvl, v);
                    Ok((tm, Val::U(0)))
                }
                None => Err(Error::new(format!("预检查项索引越界：{idx}"))),
            };
        }
        match t {
            // 变量：先局部（名字表），再全局（decl 表）
            Raw::Var(x) => {
                if let Some(e) = cxt.lookup_src(&x.data) {
                    let (lvl, ty) = e.as_ref();
                    // 观察面：局部名使用处 hover（def_span 从 Locals 轨迹取）
                    if self.lsp_collect {
                        let def_span = self.local_binder_span(cxt, *lvl);
                        self.push_hover(cxt, x.to_span(), def_span, ty.clone());
                    }
                    Ok((Tm::Var(lvl2ix(cxt.lvl, *lvl)), ty.clone()))
                } else if let Some(e) = cxt.decl_get(&x.data) {
                    // 观察面：全局名使用处 hover（登记期串 final 时直取）
                    if self.lsp_collect {
                        let ty = e.ty.clone();
                        self.push_hover_decl(cxt, x.to_span(), &x.data, ty);
                    }
                    Ok((Tm::Decl(SmolStr::new(&x.data)), e.ty.clone()))
                } else {
                    Err(Error::new(format!("name not in scope: {}", x.data)))
                }
            }

            Raw::Obj(x, f) => {
                // 限定构造子引用 `Enum.case`——**局部遮蔽优先**：接收者名字
                // 已被局部 binder 占用时必须走正常投影（与 Raw::Var 的
                // 「局部先于全局」同序），否则同名局部会让 `Foo.c2` 静默
                // 解析成全局构造子（类型恰巧对上即是错误的 Ok）。
                // b66f5e4（L08 评审修复）回合：L07 同码潜伏。
                if let Raw::Var(n) = &*x {
                    if !cxt.has_src(&n.data) {
                        // 观察面：限定投影 `E.c` 的补全候选 = 该枚举的构造子名
                        // （receiver span = 枚举名 token）；结构体脱糖的
                        // `Point.mk` 候选只露出成员名 `mk`（编辑器中 `Point.`
                        // 之后应补 `mk`，不是再写一遍 `Point.mk`）。
                        if self.lsp_collect {
                            let enum_val = cxt.decl_get(&n.data).map(|e| e.val.clone());
                            if let Some(v) = enum_val {
                                if let Val::Sum(_, _, cases) = self.force(decl, v) {
                                    for c in cases.iter() {
                                        let name = c
                                            .data
                                            .rsplit('.')
                                            .next()
                                            .unwrap_or(c.data.as_str())
                                            .to_string();
                                        self.completion_table.push((n.to_span(), name));
                                    }
                                }
                            }
                        }
                        let key = format!("{}.{}", n.data, f.data);
                        if let Some(e) = cxt.decl_get(&key) {
                            let ety = e.ty.clone();
                            let eval = e.val.clone();
                            if self.lsp_collect {
                                let hover_val = match &eval {
                                    Val::Lam(..) => ety.clone(),
                                    _ => eval.clone(),
                                };
                                let whole_span =
                                    surface::span_union(n.to_span(), f.to_span());
                                self.push_ctor_hover(cxt, f.to_span(), &key, hover_val.clone());
                                self.push_ctor_hover(cxt, whole_span, &key, hover_val);
                            }
                            return Ok((Tm::Decl(SmolStr::new(key)), ety));
                        }
                    }
                }
                let recv_span = surface::raw_span(&x);
                let (tm, ty) = self.infer_expr(cxt, (*x).clone())?;
                // **投影接收者走隐式插入**（L13 在投影位置插入）：接收者类型可能是
                // 带隐式 Π 的（`basicDecls.create[8] : Π(bn: BindingName) → …`），
                // 不插入就会在函数类型上投影（`has no object tree`）。
                // 插入同时负责 `BindingName` 隐参的**合成**（见 `insert_go`）。
                let (tm, ty) = self.insert(cxt, Ok((tm, ty)))?;
                let ty_orig = ty.clone();
                let ty_forced = self.force(decl, ty);
                // 观察面：投影的补全候选 = 接收者类型上的字段名（Sum 的索引参数、
                // struct/class 单构造子字段、构造子值字段）；receiver span 取表达式
                // 折叠出的源码区间（L13 同口径）。trait/inherent 方法候选由
                // trait_wrap 另外补入。
                if self.lsp_collect {
                    let member_cands = self.member_candidates(cxt, &tm, &ty_forced);
                    for (_, name, _) in member_cands.iter() {
                        self.completion_table
                            .push((recv_span, name.to_string()));
                    }
                }
                // 深归一：接收者类型可能是**卡住的 `VSub`**（σ 包裹值，force 后仍是包裹），
                // 只在浅层看会把它误判成「不可作 trait 接收者」⇒ `cannot project field +`
                // （`theorem_proving` 的 `cong(x => x + b, e1)` 即此）。
                let ty_deep = self.force_deep(decl, ty_orig.clone());
                match ty_forced {
                    // 接收者类型是 Sum：字段=索引参数，类型取参数的**类型槽**
                    Val::Sum(sname, params, cases) => {
                        if let Some((pname, _, fty, _)) = params.iter().find(|(n, ..)| n == &f) {
                            if self.lsp_collect {
                                self.push_hover(
                                    cxt,
                                    f.to_span(),
                                    pname.to_span(),
                                    fty.as_ref().clone(),
                                );
                            }
                            return Ok((
                                Tm::Obj(Box::new(tm), f.clone()),
                                fty.as_ref().clone(),
                            ));
                        }
                        if cases.len() == 1 && cases[0].data.contains(".mk") {
                            if let Some(e) = cxt.decl_get(&cases[0].data) {
                                let impl_vals: Vec<Val> = params
                                    .iter()
                                    .filter(|(_, _, _, i)| *i == Icit::Impl)
                                    .map(|(_, v, _, _)| v.as_ref().clone())
                                    .collect();
                                let mut ty = e.ty.clone();
                                let mut impl_idx = 0;
                                // 沿构造子 telescope 走依赖字段时，前置字段的值要从
                                // 接收者上投影。接收者项在这里只求值一次：旧实现每个
                                // 显式 binder 都 eval 一次 `recv.field`，等价于对
                                // 每个前置字段重跑整棵接收者（module 类的 create 体
                                // 有几十个字段，`.tree` 这类方法查找会重复执行几十次
                                // 整个模块体）。值求值一次后，后续字段直接投影。
                                let mut recv_val_cached: Option<Val> = None;
                                while let Val::Pi(bname, _, bdom, closure) =
                                    self.force(decl, ty)
                                {
                                    if bname.data == f.data {
                                        if self.lsp_collect {
                                            self.push_hover(
                                                cxt,
                                                f.to_span(),
                                                bname.to_span(),
                                                (*bdom).clone(),
                                            );
                                        }
                                        return Ok((
                                            Tm::Obj(Box::new(tm), f.clone()),
                                            (*bdom).clone(),
                                        ));
                                    }
                                    let u = if impl_idx < impl_vals.len() {
                                        let v = impl_vals[impl_idx].clone();
                                        impl_idx += 1;
                                        v
                                    } else if !tm_uses_env_slot(&closure.1, 0, 0) {
                                        // 当前 binder 的值不会进入后续字段类型：
                                        // 不需要从接收者投影，避免为了跳过它而求值
                                        // 整个接收者（module 类方法查找的 .tree 即此）。
                                        Val::U(0)
                                    } else {
                                        let rv = match &recv_val_cached {
                                            Some(v) => v.clone(),
                                            None => {
                                                let v = self.eval(decl, &cxt.env, &tm);
                                                recv_val_cached = Some(v.clone());
                                                v
                                            }
                                        };
                                        match super::project(&rv, &bname) {
                                            Some(p) => p,
                                            None => Val::Obj(
                                                Rc::new(rv),
                                                bname.clone(),
                                                List::new(),
                                            ),
                                        }
                                    };
                                    ty = self.closure_apply(decl, &closure, u);
                                }
                            }
                        }
                        match self.trait_wrap(cxt, f.clone(), ty_deep.clone(), x, tm, recv_span)? {
                            Some(v) => Ok(v),
                            None => Err(Error::new(format!(
                                "{} has no field {}",
                                sname.data, f.data
                            ))
                            .with_span_if_none(Some(f.to_span()))),
                        }
                    }
                    // 接收者类型是构造子值：索引参数优先，否则剥构造子类型取字段真实类型
                    Val::SumCase {
                        typ,
                        case_name,
                        datas,
                    } => {
                        let (sname, params) = match self.force(decl, super::rc_take(typ)) {
                            Val::Sum(sname, params, _) => (sname, params),
                            _ => return Err(Error::new("ill-scoped SumCase".to_owned())),
                        };
                        if let Some((pname, _, fty, _)) =
                            params.iter().find(|(n, ..)| n == &f)
                        {
                            if self.lsp_collect {
                                self.push_hover(
                                    cxt,
                                    f.to_span(),
                                    pname.to_span(),
                                    fty.as_ref().clone(),
                                );
                            }
                            return Ok((
                                Tm::Obj(Box::new(tm), f.clone()),
                                fty.as_ref().clone(),
                            ));
                        }
                        let ctor_ty = cxt
                            .decl_get(&format!("{}.{}", sname.data, case_name.data))
                            .ok_or_else(|| Error::new("missing constructor decl".to_owned()))?
                            .ty
                            .clone();
                        let impl_vals: Vec<Val> = params
                            .iter()
                            .filter(|(_, _, _, i)| *i == Icit::Impl)
                            .map(|(_, v, _, _)| v.as_ref().clone())
                            .collect();
                        let mut ty = ctor_ty;
                        let mut impl_idx = 0;
                        loop {
                            match self.force(decl, ty) {
                                Val::Pi(bname, _, bdom, closure) => {
                                    if bname.data == f.data {
                                        if self.lsp_collect {
                                            self.push_hover(
                                                cxt,
                                                f.to_span(),
                                                bname.to_span(),
                                                (*bdom).clone(),
                                            );
                                        }
                                        return Ok((
                                            Tm::Obj(Box::new(tm), f.clone()),
                                            (*bdom).clone(),
                                        ));
                                    }
                                    let u = if impl_idx < impl_vals.len() {
                                        let v = impl_vals[impl_idx].clone();
                                        impl_idx += 1;
                                        v
                                    } else {
                                        datas
                                            .iter()
                                            .find(|(n, _, _)| n == &bname)
                                            .map(|(_, v, _)| v.as_ref().clone())
                                            .ok_or_else(|| {
                                                Error::new(format!(
                                                    "no field {} on {}",
                                                    f.data, sname.data
                                                ))
                                                .with_span_if_none(Some(f.to_span()))
                                            })?
                                    };
                                    ty = self.closure_apply(decl, &closure, u);
                                }
                                _ => {
                                    return match self.trait_wrap(cxt, f.clone(), ty_deep.clone(), x, tm, recv_span)? {
                                        Some(v) => Ok(v),
                                        None => Err(Error::new(format!(
                                            "{} has no field {}",
                                            sname.data, f.data
                                        ))
                                        .with_span_if_none(Some(f.to_span()))),
                                    };
                                }
                            }
                        }
                    }
                    _ => match self.trait_wrap(cxt, f.clone(), ty_deep.clone(), x, tm, recv_span)? {
                        Some(v) => Ok(v),
                        None => {
                            // 诊断：把接收者类型印出来（投影失败最常见的根因是类型不可作 trait 接收者）。
                            let ty_disp = pretty_tm(
                                0,
                                cxt.names(),
                                &self.quote(decl, cxt.lvl, ty_deep.clone()),
                            );
                            Err(Error::new(format!(
                                "cannot project field {} on `{}`",
                                f.data, ty_disp
                            ))
                            .with_span_if_none(Some(f.to_span())))
                        }
                    },
                }
            }

            // λ 推断：域用 fresh meta，值域闭包封口
            Raw::Lam(x, Either::Icit(i), t) => {
                let new_meta = self.fresh_meta(decl, cxt, Val::U(0));
                let a = self.eval(decl, &cxt.env, &new_meta);
                let new_cxt = cxt.bind(x.clone(), Rc::new(self.quote(decl, cxt.lvl, a.clone())), a.clone());
                let infered = self.infer_expr(&new_cxt, *t);
                let (t_inferred, b) = self.insert(&new_cxt, infered)?;
                let b_closure = self.close_val(decl, cxt, b);
                Ok((
                    Tm::Lam(x.clone(), i, Rc::new(t_inferred)),
                    Val::Pi(super::vspan(x), i, Rc::new(a), b_closure),
                ))
            }

            Raw::Lam(x, Either::Name(_), _) => Err(Error::new(format!("infer named lambda {x:?}"))),

            // 应用
            Raw::App(t, u, i) => {
                // 位选兜底需要原始语法（`a[7]` 的 `a`/`7`）：克隆一份。
                let t_raw = (*t).clone();
                let u_raw = (*u).clone();
                // 观察面：元组字面量 `(e0, e1)` 脱糖成 `TupleN.mk e0 e1`，
                // 给每个实参元素单独补一条 hover（类型 = 该位置的 Π 域），
                // 让元素上的最窄条目胜过整个 tuple 的构造子条目（L13 同口径）。
                let tuple_head = self.lsp_collect && is_tuple_mk_head(&t_raw);
                let u_span = if tuple_head {
                    surface::raw_span(&u_raw)
                } else {
                    empty_span(())
                };
                // App 层的「被调函数不是 Π」类错误（含隐参插入失败 / icit 不符）
                // 归因到函数子表达式（L13 `infer_expr` 的 t_span = t.to_span() 同口径），
                // 而不是 union 整个 App（wrapper 的兜底只给无更具体 span 的错误）。
                let fn_span = if self.source_path_id.is_some() {
                    surface::raw_span_pref(&t_raw, self.source_path_id)
                } else {
                    empty_span(())
                };
                let (i, t, tty) = (|| -> Result<(Icit, Tm, Val), Error> {
                    Ok(match i {
                        Either::Name(name) => {
                            let infered = self.infer_expr(cxt, *t);
                            let (t, tty) = self.insert_until_name(cxt, name, infered)?;
                            (Icit::Impl, t, tty)
                        }
                        Either::Icit(Icit::Impl) => {
                            let (t, tty) = self.infer_expr(cxt, *t)?;
                            (Icit::Impl, t, tty)
                        }
                        Either::Icit(Icit::Expl) => {
                            let infered = self.infer_expr(cxt, *t);
                            let (t, tty) = self.insert_t(cxt, infered)?;
                            (Icit::Expl, t, tty)
                        }
                    })
                })()
                .map_err(|e| e.with_span_if_none(Some(fn_span)))?;
                let (a, b_closure) = match self.force(decl, tty) {
                    Val::Pi(_, i_t, a, b_closure) => {
                        if i == i_t {
                            ((*a).clone(), b_closure)
                        } else {
                            return Err(Error::new(format!("icit mismatch {i:?} {i_t:?}"))
                                .with_span_if_none(Some(fn_span)));
                        }
                    }
                    tty => {
                        // **位选 / 隐式应用兜底**（L13 `infer_expr` 的 `apply` 分支）：
                        // `a[7]` 在语法层是 `App(a, 7, Impl)`，但 `a` 不是函数——
                        // 先试 `a.apply 7`（方法调用），成功即返回；失败回滚 meta 计数，
                        // 再走原来的「把非函数当 Pi（fresh meta）并合一」路径。
                        // 必须走 undo-log 快照回滚而不是裸 meta.truncate：否则试探期间对
                        // 既有 meta 的覆写既不撤销，又会在 meta_undo 留下 idx >= meta.len()
                        // 的悬空条目，后续 meta_restore 越界 panic（index out of bounds）。
                        let snap = self.meta_snapshot();
                        let kind_before = self.unify_kind();
                        let apply_obj = Raw::Obj(
                            Box::new(t_raw.clone()),
                            empty_span(SmolStr::new("apply")),
                        );
                        let apply_call =
                            Raw::App(Box::new(apply_obj), Box::new(u_raw.clone()), Either::Icit(i));
                        if let Ok(result) = self.infer_expr(cxt, apply_call) {
                            return Ok(result);
                        }
                        self.meta_restore(snap);
                        self.unify_kind.set(kind_before);
                        let new_meta = self.fresh_meta(decl, cxt, Val::U(0));
                        let a = self.eval(decl, &cxt.env, &new_meta);
                        let b_closure = Closure(
                            cxt.env.clone(),
                            Rc::new(self.fresh_meta(
                                decl,
                                &cxt.bind(
                                    empty_span(SmolStr::new("x")),
                                    Rc::new(self.quote(decl, cxt.lvl, a.clone())),
                                    a.clone(),
                                ),
                                Val::U(0),
                            )),
                        );
                        self.unify_catch(
                            decl,
                            cxt,
                            Val::Pi(
                                super::vspan(empty_span(SmolStr::new("x"))),
                                i,
                                Rc::new(a.clone()),
                                b_closure.clone(),
                            ),
                            tty,
                        )
                        .map_err(|e| e.with_span_if_none(Some(fn_span)))?;
                        (a, b_closure)
                    }
                };
                let tuple_arg_ty = if tuple_head { Some(a.clone()) } else { None };
                let u_checked = self.check(cxt, *u, a)?;
                if let Some(ty) = tuple_arg_ty {
                    self.push_hover(cxt, u_span, u_span, ty);
                }
                // 返回类型闭包体不引用本实参 binder 时，不需要求值实参来实例化
                // 返回类型（避免 module 类方法调用在类型检查期重跑 create）。
                let ret_ty = if tm_uses_env_slot(&b_closure.1, 0, 0) {
                    self.closure_apply(decl, &b_closure, self.eval(decl, &cxt.env, &u_checked))
                } else {
                    self.closure_apply(decl, &b_closure, Val::U(0))
                };
                Ok((
                    Tm::App(Box::new(t), Box::new(u_checked), i),
                    ret_ty,
                ))
            }

            Raw::U(x) => Ok((Tm::U(x), Val::U(x + 1))),

            Raw::Pi(x, i, a, b) => {
                let (a_checked, a_lvl) = self.check_universe(cxt, *a)?;
                let a_eval = self.eval(decl, &cxt.env, &a_checked);
                let (b_checked, b_lvl) = self.check_universe(
                    &cxt.bind(x.clone(), Rc::new(self.quote(decl, cxt.lvl, a_eval.clone())), a_eval),
                    *b,
                )?;
                Ok((
                    Tm::Pi(x, i, Rc::new(a_checked), Rc::new(b_checked)),
                    Val::U(std::cmp::max(a_lvl, b_lvl)),
                ))
            }

            Raw::Let(x, a, t, u) => {
                let a_is_hole = matches!(a.as_ref(), Raw::Hole(_));
                let a_checked = self.check_ty(cxt, *a)?;
                let va = self.eval(decl, &cxt.env, &a_checked);
                let t_checked = self.check(cxt, *t, va.clone())?;
                let vt = self.eval(decl, &cxt.env, &t_checked);
                if self.lsp_collect {
                    if a_is_hole && !self.is_macro_template_span(&x) {
                        self.push_inlay_hint(cxt, x.to_span().end_offset, va.clone());
                    }
                    self.push_hover(cxt, x.to_span(), x.to_span(), va.clone());
                }
                let (u_inferred, b) = self.infer_expr(
                    &cxt.define(
                        x.clone(),
                        Rc::new(t_checked.clone()),
                        vt.clone(),
                        Rc::new(a_checked.clone()),
                        va,
                    ),
                    *u,
                )?;
                Ok((
                    Tm::Let(
                        x,
                        Box::new(a_checked),
                        Box::new(t_checked),
                        Box::new(u_inferred),
                    ),
                    b,
                ))
            }

            Raw::Hole(_) => {
                let meta_ty = Val::U(0);
                let new_meta = self.fresh_meta(decl, cxt, meta_ty.clone());
                self.mark_hole_meta(&new_meta, cxt, &meta_ty);
                let a = self.eval(decl, &cxt.env, &new_meta);
                let t = self.fresh_meta(decl, cxt, a.clone());
                self.mark_hole_meta(&t, cxt, &a);
                Ok((t, a))
            }

            Raw::LiteralIntro(literal) => {
                // 观察面：字面量自身的类型
                if self.hover_wanted(literal.to_span()) {
                    self.hover_table
                        .push((literal.to_span(), literal.to_span(), "String".to_owned()));
                }
                Ok((Tm::LiteralIntro(literal), Val::LiteralType))
            }

            // match 只能在检查模式下使用（期望类型决定分支体怎么查）
            Raw::Match(..) => Err(Error::new(
                "match cannot be inferred; give it an expected type".to_owned(),
            )),

            Raw::Sum(name, params, cases, universe) => {
                let new_params = params
                    .iter()
                    .map(|(n, i, raw)| {
                        let (value_checked, value_ty) = self.infer_expr(cxt, raw.clone())?;
                        let ty = self.quote(decl, cxt.lvl, value_ty);
                        Ok((n.clone(), value_checked, ty, *i))
                    })
                    .collect::<Result<Vec<_>, Error>>()?;
                Ok((Tm::Sum(name, new_params, cases), Val::U(universe)))
            }

            Raw::SumCase {
                typ,
                case_name,
                datas,
            } => {
                let (typ_checked, _) = self.infer_expr(cxt, *typ)?;
                let typ_val = self.eval(decl, &cxt.env, &typ_checked);
                let datas = datas
                    .into_iter()
                    .map(|(n, raw, i)| {
                        let (tm, _) = self.infer_expr(cxt, raw)?;
                        Ok((n, tm, i))
                    })
                    .collect::<Result<Vec<_>, Error>>()?;
                // 观察面：构造子使用处 hover（键 = 枚举名.构造子名，与 decl 表键一致；
                // 类型从 decl 表取，按限定键记忆化渲染串）。
                if self.lsp_collect {
                    if let Val::Sum(sname, _, _) = &self.force(decl, typ_val.clone()) {
                        let key = format!("{}.{}", sname.data, case_name.data);
                        if let Some(e) = cxt.decl_get(&key) {
                            let ty = e.ty.clone();
                            self.push_ctor_hover(cxt, case_name.to_span(), &key, ty);
                        }
                    }
                }
                Ok((
                    Tm::SumCase {
                        typ: Box::new(typ_checked),
                        case_name,
                        datas,
                    },
                    typ_val,
                ))
            }

            // 预检查项已在函数开头早退；此臂只为穷尽性（不得 panic）
            Raw::Quoted(_) => Err(Error::new(
                "预检查项在当前上下文不可用（内部不变量：Phase A 的 intern 早退应已命中）".to_owned(),
            )),
        }
    }
}
