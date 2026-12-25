//! 项的 pretty printing。约定与 L07/L07a 保持一致：
//! 隐式参数用 `[..]`、构造子值打印成 `Enum::case(...)`、卡住的 match
//! 打印出完整的分支结构。相比 L07a 修复：`AppPruning` 不再 `todo!()`，
//! `SumCase.typ` 不是展开的 `Tm::Sum` 时也不再 panic（沿 App 链找头名）。

use smol_str::SmolStr;
use crate::list::List;

use super::{parser::syntax::Icit, Tm};

/// 显示层递归深度上限（README §7.6b 的"定深拒绝"路线）。
///
/// `go` 对 `Tm` 结构递归；深值（`succ^N zero` 经 quote 得到 10^5 层
/// `Tm::SumCase`）在默认 2 MB 栈下会爆栈。显示层不需要完整性：超过上限
/// 输出 `…` 截断即可（不 panic、不改变类型检查结果）。取 1024 是因为
/// 正常教学程序远低于此（最深是嵌套 def 的项），且 1024 帧在默认 2 MB
/// 测试栈下留足余量（实测 256/1024 均通过；2000 帧偏高，保守取 1024）。
const MAX_DEPTH: u32 = 1_024;

thread_local! {
    static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

struct DepthGuard;

impl Drop for DepthGuard {
    fn drop(&mut self) {
        DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

const ATP: i32 = 3; // atom
const APPP: i32 = 2; // app
const PIP: i32 = 1; // pi
const LETP: i32 = 0; // let / lam

fn bracket(s: String) -> String {
    format!("[{s}]")
}

fn paren(f: String) -> String {
    format!("({f})")
}

fn fresh(ns: List<SmolStr>, suggested: &str) -> SmolStr {
    if suggested == "_" {
        return SmolStr::new("_");
    }
    let mut candidate = suggested.to_string();
    while ns.iter().any(|x| x.as_str() == candidate.as_str()) {
        candidate = format!("{candidate}'");
    }
    SmolStr::new(&candidate)
}

fn go_ix(ns: List<SmolStr>, ix: u32) -> String {
    let mut current_ix = ix;
    let mut current_ns = ns.iter();
    while let Some(name) = current_ns.next() {
        if current_ix == 0 {
            if name == "_" {
                return format!("@{ix}");
            }
            return name.to_string();
        }
        current_ix -= 1;
    }
    // 越界说明显示上下文里没有这个名字，退化显示索引而不是 panic
    format!("@{ix}")
}

/// 显示层的 Nat 归一：把构造子链（`Nat::succ(...Nat::zero)` / 限定名
/// `Nat.succ(...Nat.zero)` 的应用链）压缩成十进制，与 L13 参考版的
/// display quote_dec / pretty_nat 对齐。L13a 没有原生 Val::Nat，数字字面量
/// 会以 `Nat.zero`/`Nat.succ` 链或 SumCase 链残留；显示层统一在此认回数字。
fn is_nat_base(base: &Tm, ns: &List<SmolStr>) -> bool {
    match base {
        Tm::Decl(n) => n.as_str() == "Nat",
        Tm::Var(ix) => go_ix(ns.clone(), ix.0) == "Nat",
        _ => false,
    }
}

fn nat_ctor_of<'a>(tm: &'a Tm, ns: &List<SmolStr>) -> Option<&'a str> {
    match tm {
        Tm::Decl(n) => {
            let c = n.as_str().strip_prefix("Nat.")?;
            if c == "zero" || c == "succ" {
                Some(c)
            } else {
                None
            }
        }
        Tm::Obj(base, f) if is_nat_base(base, ns) => {
            let c = f.data.as_str();
            if c == "zero" || c == "succ" {
                Some(c)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn nat_chain_len(tm: &Tm, ns: &List<SmolStr>) -> Option<u64> {
    let mut cur = tm;
    let mut n: u64 = 0;
    loop {
        match cur {
            Tm::SumCase {
                typ,
                case_name,
                datas,
            } => {
                if sum_head_name(typ) != "Nat" {
                    return None;
                }
                let ctor = case_name
                    .data
                    .rsplit('.')
                    .next()
                    .unwrap_or(case_name.data.as_str());
                if ctor == "zero" && datas.is_empty() {
                    return Some(n);
                }
                if ctor == "succ" && datas.len() == 1 {
                    n = n.checked_add(1)?;
                    cur = &datas[0].1;
                } else {
                    return None;
                }
            }
            Tm::App(f, arg, _) if nat_ctor_of(f, ns) == Some("succ") => {
                n = n.checked_add(1)?;
                cur = arg;
            }
            Tm::Decl(_) | Tm::Obj(..) => {
                if nat_ctor_of(cur, ns) == Some("zero") {
                    return Some(n);
                }
                return None;
            }
            _ => return None,
        }
    }
}

/// `pretty_tm` 的增量核心：逐节点写入单个输出缓冲，任何字节只写一次。
/// 旧实现逐节点 `format!` 从子串拼新串——深度 d 处的字符串上下文 O(d)，
/// 嵌套链全链 O(n²) 字节复制（perf-debt 剩余机会 9，同 L11/L12 P3 模板）。
/// 输出与旧实现逐字节一致。
fn go(prec: i32, ns: List<SmolStr>, tm: &Tm, out: &mut String) {
    // 显示层定深截断：深值不爆栈（见 `MAX_DEPTH`）
    let depth = DEPTH.with(|d| d.get());
    if depth >= MAX_DEPTH {
        out.push('…');
        return;
    }
    DEPTH.with(|d| d.set(depth + 1));
    let _guard = DepthGuard;
    // 只有 SumCase / 构造子应用链才可能是 Nat 字面量；其余节点跳过扫描。
    if matches!(
        tm,
        Tm::SumCase { .. } | Tm::App(..) | Tm::Decl(_) | Tm::Obj(..)
    ) {
        if let Some(n) = nat_chain_len(tm, &ns) {
            out.push_str(&n.to_string());
            return;
        }
    }
    match tm {
        Tm::Var(ix) => out.push_str(&go_ix(ns, ix.0)),
        Tm::Decl(name) => out.push_str(name),
        Tm::Obj(x, name) => {
            go(prec, ns, x, out);
            out.push('.');
            out.push_str(&name.data);
        }
        Tm::App(t, u, i) => {
            let need_paren = prec > APPP;
            if need_paren {
                out.push('(');
            }
            go(APPP, ns.clone(), t, out);
            out.push(' ');
            match i {
                Icit::Expl => go(ATP, ns, u, out),
                Icit::Impl => {
                    out.push('[');
                    go(ATP, ns, u, out);
                    out.push(']');
                }
            }
            if need_paren {
                out.push(')');
            }
        }
        Tm::Lam(span, i, body) => {
            let need_paren = prec > LETP;
            let x = fresh(ns.clone(), &span.data);
            let new_ns = ns.prepend(x.clone());
            if need_paren {
                out.push('(');
            }
            match i {
                Icit::Expl => out.push_str(&x),
                Icit::Impl => {
                    out.push('[');
                    out.push_str(&x);
                    out.push(']');
                }
            }
            out.push_str(" => ");
            go(LETP, new_ns, body, out);
            if need_paren {
                out.push(')');
            }
        }
        Tm::U(uni) => out.push_str(&format!("Type {uni}")),
        Tm::Pi(name_span, i, a, b) => {
            let need_paren = prec > PIP;
            let is_anonymous = name_span.data == "_";
            if need_paren {
                out.push('(');
            }
            if is_anonymous {
                go(APPP, ns.clone(), a, out);
                out.push_str(" → ");
                go(PIP, ns.prepend(SmolStr::new("_")), b, out);
            } else {
                let x = fresh(ns.clone(), &name_span.data);
                let new_ns = ns.prepend(x.clone());
                // binder 里的域类型是小串，单独渲染（binder 需要整体加括号）
                let dom = pretty_tm(LETP, ns, a);
                match i {
                    Icit::Expl => out.push_str(&paren(format!("{x}: {dom}"))),
                    Icit::Impl => out.push_str(&bracket(format!("{x}: {dom}"))),
                }
                out.push_str(" → ");
                go(PIP, new_ns, b, out);
            }
            if need_paren {
                out.push(')');
            }
        }
        Tm::Let(name_span, a, t, u) => {
            let need_paren = prec > LETP;
            let x = fresh(ns.clone(), &name_span.data);
            let new_ns = ns.prepend(x.clone());
            if need_paren {
                out.push('(');
            }
            out.push_str("let ");
            out.push_str(&x);
            out.push_str(": ");
            go(LETP, ns.clone(), a, out);
            out.push_str(" = ");
            go(LETP, ns, t, out);
            out.push_str(";\n");
            go(LETP, new_ns, u, out);
            if need_paren {
                out.push(')');
            }
        }
        Tm::Meta(m) => out.push_str(&format!("?{}", m.0)),
        // `AppPruning` 只显示内核（它几乎总是 fresh_meta 的 `?m` 包装，
        // pruning 只表示"元变量取哪些可见参数"，对显示无益）：直接续写
        // 同一个缓冲，不再经过一次 `pretty_tm` 的中转 String 分配。
        Tm::AppPruning(t, _) => go(prec, ns, t, out),
        Tm::LiteralType => out.push_str("String"),
        Tm::LiteralIntro(span) => out.push_str(&span.data),
        Tm::Prim(name) => out.push_str(name),
        Tm::Sum(span, params, _) => {
            // 与 L13 reference 同口径：隐式类型实参用 `[..]`，显式索引用
            // `(..)`；旧实现把所有参数套在一层 `[..]` 里并把隐参再包一层
            // （`Vec[[Nat]]`），与 L13 的 `Vec[Nat]` / `Vec[Nat](3)` 不一致。
            let impls: Vec<String> = params
                .iter()
                .filter(|(_, _, _, i)| *i == Icit::Impl)
                .map(|(_, v, _, _)| pretty_tm(ATP, ns.clone(), v))
                .collect();
            let expls: Vec<String> = params
                .iter()
                .filter(|(_, _, _, i)| *i == Icit::Expl)
                .map(|(_, v, _, _)| pretty_tm(ATP, ns.clone(), v))
                .collect();
            out.push_str(&span.data);
            if !impls.is_empty() {
                out.push('[');
                out.push_str(&impls.join(", "));
                out.push(']');
            }
            if !expls.is_empty() {
                if !impls.is_empty() {
                    out.push('\u{200b}');
                }
                out.push('(');
                out.push_str(&expls.join(", "));
                out.push(')');
            }
        }
        Tm::SumCase {
            typ,
            case_name,
            datas,
        } => {
            // 与 L13 reference 的 SumCase 显示对齐：头类型附带隐式类型参数
            // （`Option[Nat]::Some`、`Eq[Nat]::refl`、`Product[Nat, Nat]::Product.mk`），
            // 构造子名统一 `head::case`；字段用 ", " 分隔（`Point.mk(2, 4)`）。
            // 旧实现沿用 L12 的裸头名 / struct 特判 / 空格分隔，会让对照 L13 输出
            // 少掉类型实参且在带索引构造子族里分辨不出实例化。
            let head = match typ.as_ref() {
                Tm::Sum(name, params, _) => {
                    let impls: Vec<String> = params
                        .iter()
                        .filter(|(_, _, _, i)| *i == Icit::Impl)
                        .map(|(_, v, _, _)| pretty_tm(ATP, ns.clone(), v))
                        .collect();
                    if impls.is_empty() {
                        name.data.to_string()
                    } else {
                        format!("{}[{}]", name.data, impls.join(", "))
                    }
                }
                _ => sum_head_name(typ),
            };
            out.push_str(&format!("{head}::{}", case_name.data));
            if !datas.is_empty() {
                out.push('(');
                for (idx, (_, v, i)) in datas.iter().enumerate() {
                    if idx > 0 {
                        out.push_str(", ");
                    }
                    match i {
                        Icit::Expl => go(ATP, ns.clone(), v, out),
                        Icit::Impl => {
                            out.push('[');
                            go(ATP, ns.clone(), v, out);
                            out.push(']');
                        }
                    }
                }
                out.push(')');
            }
        }
        Tm::Match(scrut, cases) => {
            let need_paren = prec > LETP;
            if need_paren {
                out.push('(');
            }
            out.push_str("match ");
            go(ATP, ns.clone(), scrut, out);
            out.push_str(" { ");
            for (idx, (pat, body)) in cases.iter().enumerate() {
                if idx > 0 {
                    out.push_str("; ");
                }
                out.push_str("case ");
                out.push_str(&pretty_pattern(pat));
                out.push_str(" => ");
                go(LETP, prepend_pattern_ns(ns.clone(), pat), body, out);
            }
            out.push_str(" }");
            if need_paren {
                out.push(')');
            }
        }
    }
}

pub fn pretty_tm(prec: i32, ns: List<SmolStr>, tm: &Tm) -> String {
    let mut out = String::with_capacity(64);
    go(prec, ns, tm, &mut out);
    out
}

/// SumCase.typ 可能是 `Decl` / 应用链（构造子的 `-> ret` 原样存储），
/// 沿 App 链找头部的 Sum/Decl 名字；找不到就显示 `?`。
fn sum_head_name(tm: &Tm) -> String {
    sum_head_name_d(tm, 0)
}
fn sum_head_name_d(tm: &Tm, depth: u32) -> String {
    if depth > 4096 { return "?".to_owned(); }
    match tm {
        Tm::Sum(name, _, _) => name.data.to_string(),
        Tm::Decl(name) => name.to_string(),
        Tm::App(f, _, _) => sum_head_name_d(f, depth + 1),
        _ => "?".to_owned(),
    }
}

fn pretty_pattern(pat: &super::PatternDetail) -> String {
    pretty_pattern_d(pat, 0)
}
fn pretty_pattern_d(pat: &super::PatternDetail, depth: u32) -> String {
    if depth > 1024 { return "…".to_owned(); }
    match pat {
        super::PatternDetail::Any(_) => "_".to_owned(),
        super::PatternDetail::Bind(name) => name.data.to_string(),
        super::PatternDetail::Con(name, subs) => {
            if subs.is_empty() {
                name.data.to_string()
            } else {
                format!(
                    "{}({})",
                    name.data,
                    subs.iter()
                        .map(|s| pretty_pattern_d(s, depth + 1))
                        .reduce(|a, b| format!("{a}, {b}"))
                        .unwrap_or_default()
                )
            }
        }
    }
}

/// 分支体的显示名字表：按 bind_count 前置哑名（Con 自身占一槽，名字未知用 `_`）。
fn prepend_pattern_ns(ns: List<SmolStr>, pat: &super::PatternDetail) -> List<SmolStr> {
    prepend_pattern_ns_d(ns, pat, 0)
}
fn prepend_pattern_ns_d(ns: List<SmolStr>, pat: &super::PatternDetail, depth: u32) -> List<SmolStr> {
    if depth > 1024 { return ns; }
    match pat {
        super::PatternDetail::Any(_) => ns.prepend(SmolStr::new("_")),
        super::PatternDetail::Bind(name) => ns.prepend(name.data.clone()),
        super::PatternDetail::Con(_, subs) => {
            let ns = ns.prepend(SmolStr::new("_"));
            subs.iter().rev().fold(ns, |ns, sub| prepend_pattern_ns_d(ns, sub, depth + 1))
        }
    }
}
