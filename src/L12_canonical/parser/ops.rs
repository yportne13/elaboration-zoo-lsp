//! 运算符表达式与数字字面量（L12 缺口特性 #1 / #2）。
//!
//! L12 的 lexer 早就有 Op token（lex.rs:50 的 Op 与 251 的 op()），但 **parser 完全
//! 没有表达式层**：没有中缀/前缀/后缀，也没有数字字面量（Raw::Nat 在 L12 里不存在）。
//! 于是 a + b、n * 2、x == y 一律解析不了（grep expr_bp/binding_power = 0 命中）。
//!
//! 本模块补上这一层，**不改 AST**：
//! - 运算符按方法调用脱糖：x .op y => App(Obj(x, op), y)，由 elaborator 的
//!   trait_wrap 按方法名分发（运算符重载就是 trait 方法调用，该机制 L12 已有）；
//! - 数字字面量按 Nat.zero / Nat.succ 链脱糖（限定名，不是裸名——裸名会被局部
//!   binder 捕获，让 bad(zero: Foo, succ: Foo -> Foo) = 1 这类坏程序被假接受；
//!   L13a 的 bridge 在同一条口径上踩过），见 NAT_LITERAL_* 的注释。
//!
//! 优先级（左/右绑定力）：投影 25/26、限定 24/23、乘除 17/18、加减 15/16、
//! 比较 13/14、位与或 11/12、异或 9/10、兜底 7/8、mux 4/3（右结合）、赋值类 2/1。
//! 前缀（原子位置）绑定力 30：! ~ - 与 Verilog 归约 & | ^。

use smol_str::SmolStr;

use crate::parser_lib::Span;

use super::lex::{TokenKind, TokenNode};
use super::syntax::{Either, Icit, Raw};
use super::{empty_span, BaseMsg, ErrMsg, IError, IResult, MacroState};

use super::TokenKind::*;

/// succ 链规模上限：超过即报错（避免构造百万层 Raw 把内存打爆）。
pub const NAT_SUCC_CHAIN_LIMIT: u64 = 100_000;

/// 数字字面量展开用的**限定名**（仓库内契约：prelude 的 nat 文件定义 enum Nat { zero, succ }）。
const NAT_ENUM: &str = "Nat";
const NAT_ZERO_CTOR: &str = "zero";
const NAT_SUCC_CTOR: &str = "succ";

fn err_at(span: Span<()>, msg: BaseMsg) -> IError {
    IError { msg: respan(span, ErrMsg::Base(msg)) }
}

/// 把一段 Span 的偏移/文件重挂到新数据上（Span::map 要 Fn，无法移动非 Copy 数据）。
fn respan<T>(span: Span<()>, data: T) -> Span<T> {
    Span {
        data,
        start_offset: span.start_offset,
        end_offset: span.end_offset,
        path_id: span.path_id,
    }
}

fn err_custom(span: Span<()>, msg: String) -> IError {
    IError { msg: respan(span, ErrMsg::Custom(msg)) }
}

/// n => Nat.zero / Nat.succ (… Nat.succ Nat.zero)。
///
/// 用限定名（Raw::Obj(Raw::Var("Nat"), "zero")）而不是裸名：裸名会被局部 binder
/// 捕获，def bad(zero: Foo, succ: Foo -> Foo): Foo = 1 在正确的语义下应被拒绝，
/// 裸名版却把两个参数当成构造子、结果类型恰为 Foo => 假接受。
fn nat_literal(n: u64, span: Span<()>) -> Raw {
    let q = |ctor: &str| {
        Raw::Obj(
            Box::new(Raw::Var(span.map(|_| SmolStr::new(NAT_ENUM)))),
            span.map(|_| SmolStr::new(ctor)),
        )
    };
    let mut acc = q(NAT_ZERO_CTOR);
    for _ in 0..n {
        acc = Raw::App(
            Box::new(q(NAT_SUCC_CTOR)),
            Box::new(acc),
            Either::Icit(Icit::Expl),
        );
    }
    acc
}

/// 数字字面量原子：42。Raw::Nat 在 L12 里不存在，故就地脱糖。
pub(super) fn p_num_atom<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    _state: &mut MacroState,
) -> IResult<'a, 'b, Raw> {
    let Some(t) = input.first() else {
        return Err(err_at(empty_span(()), BaseMsg::ExpectAtom));
    };
    if t.data.1 != Num {
        return Err(err_at(t.clone().map(|_| ()), BaseMsg::ExpectAtom));
    }
    let span = t.clone().map(|_| ());
    let text = t.data.0;
    match text.parse::<u64>() {
        Ok(n) if n <= NAT_SUCC_CHAIN_LIMIT => Ok((&input[1..], nat_literal(n, span))),
        Ok(n) => Err(err_custom(
            span,
            format!("数字字面量 {n} 超出上限 {NAT_SUCC_CHAIN_LIMIT}"),
        )),
        Err(_) => Err(err_custom(span, format!("无法解析的数字字面量 {text}"))),
    }
}

fn prefix_bp(op: &str) -> Option<u8> {
    match op {
        "!" | "~" | "-" => Some(30),
        // Verilog 归约运算符 &a / |a / ^a：原子位置唯一（它们在中缀位置另有含义），无歧义。
        "&" | "|" | "^" => Some(30),
        _ => None,
    }
}

fn infix_bp(op: &str) -> Option<(u8, u8)> {
    let res = match op {
        "?" => (4, 3),
        "+" | "-" => (15, 16),
        "*" | "/" | "%" => (17, 18),
        "::" => (24, 23),
        "." => (25, 26),
        x if x.contains(':') => (2, 1),
        x if x.contains(['*', '/', '%']) => (17, 18),
        x if x.contains(['+', '-']) => (15, 16),
        x if x.contains(['=', '<', '>']) => (13, 14),
        x if x.contains(['&', '|']) => (11, 12),
        x if x.contains('^') => (9, 10),
        _ => (7, 8),
    };
    Some(res)
}

/// 表达式入口：绑定力 0。
pub(super) fn p_expr<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState,
) -> IResult<'a, 'b, Raw> {
    expr_bp(0, input, state)
}

fn peek<'a: 'b, 'b>(input: &'b [TokenNode<'a>]) -> Option<(&'a str, TokenKind)> {
    input.first().map(|t| t.data)
}

fn expr_bp<'a: 'b, 'b>(
    min_bp: u8,
    input: &'b [TokenNode<'a>],
    state: &mut MacroState,
) -> IResult<'a, 'b, Raw> {
    // ── 前缀 / 原子 ──
    let (mut input, mut lhs) = match peek(input) {
        Some((text, Op)) if prefix_bp(text).is_some() => {
            let r_bp = prefix_bp(text).unwrap();
            let op = input[0].clone();
            let (rest, rhs) = expr_bp(r_bp, &input[1..], state)?;
            let name = match text {
                "-" => "neg",
                "~" | "!" => "not",
                "&" => "andR",
                "|" => "orR",
                "^" => "xorR",
                other => other,
            };
            (rest, Raw::Obj(Box::new(rhs), op.map(|_| SmolStr::new(name))))
        }
        // 应用（fun_or_spine：p_spine 的原子 + 实参链）比分算符结合更紧，
        // 所以 f a + b 解析成 (f a) + b 而不是 f (a + b)。
        _ => super::fun_or_spine(input, state)?,
    };

    // ── 中缀循环 ──
    loop {
        let Some((text, kind)) = peek(input) else { break };
        // . 在 L12 是独立 token kind（Dot）；= / : / := / -> 是结构 token，不当运算符。
        if kind == Dot {
            let Some(t) = input.get(1) else { break };
            if t.data.1 != Ident {
                break;
            }
            let name = t.clone().map(|(s, _)| SmolStr::new(s));
            lhs = Raw::Obj(Box::new(lhs), name);
            input = &input[2..];
            continue;
        }
        if kind != Op {
            break;
        }
        let Some((l_bp, r_bp)) = infix_bp(text) else { break };
        if l_bp < min_bp {
            break;
        }
        let op = input[0].clone();
        if text == "?" {
            // mux：c ? a : b  =>  ((c.mux) a) b
            let (rest, mhs) = expr_bp(0, &input[1..], state)?;
            let rest = match peek(rest) {
                Some((_, Colon)) => &rest[1..],
                _ => rest,
            };
            let (rest, rhs) = expr_bp(r_bp, rest, state)?;
            let mux = Raw::Obj(Box::new(lhs), op.clone().map(|_| SmolStr::new("mux")));
            lhs = Raw::App(
                Box::new(Raw::App(
                    Box::new(mux),
                    Box::new(mhs),
                    Either::Icit(Icit::Expl),
                )),
                Box::new(rhs),
                Either::Icit(Icit::Expl),
            );
            input = rest;
            continue;
        }
        let (rest, rhs) = expr_bp(r_bp, &input[1..], state)?;
        let m = Raw::Obj(Box::new(lhs), op.map(|(s, _)| SmolStr::new(s)));
        lhs = Raw::App(Box::new(m), Box::new(rhs), Either::Icit(Icit::Expl));
        input = rest;
    }

    Ok((input, lhs))
}

#[cfg(test)]
mod expr_grammar_tests {
    use super::super::syntax::{Decl, Either, Icit, Raw};
    use smol_str::SmolStr;

    /// 解析 `def t: Nat = <expr>`，返回 body 的 Raw。
    fn body(src: &str) -> Raw {
        let src = format!("def t: Nat = {src}");
        let decls = super::super::parser(&src, 0).expect("应当解析成功");
        match decls.into_iter().next().expect("至少一条声明") {
            Decl::Def { body, .. } => body,
            other => panic!("期望 Def，得到 {other:?}"),
        }
    }

    fn var(s: &str) -> Raw {
        Raw::Var(crate::parser_lib::Span { data: SmolStr::new(s), start_offset: 0, end_offset: 0, path_id: 0 })
    }

    /// 展开运算符脱糖后的方法接收者：`x.op`。
    fn got_method(r: &Raw) -> Option<(&str, &Raw)> {
        match r {
            Raw::Obj(recv, name) => Some((name.data.as_str(), recv.as_ref())),
            _ => None,
        }
    }

    #[test]
    fn infix_desugars_to_method_call() {
        // a + b  ==>  App(Obj(a, "+"), b)
        let r = body("a + b");
        match &r {
            Raw::App(f, arg, Either::Icit(Icit::Expl)) => {
                let (name, recv) = got_method(f).expect("左操作数应是方法接收者");
                assert_eq!(name, "+");
                assert!(matches!(recv, Raw::Var(v) if v.data == "a"));
                assert!(matches!(arg.as_ref(), Raw::Var(v) if v.data == "b"));
            }
            other => panic!("期望 App(Obj(a,+), b)，得到 {other:?}"),
        }
    }

    #[test]
    fn precedence_mul_binds_tighter_than_add() {
        // a + b * c  ==>  App(Obj(a, "+"), App(Obj(b, "*"), c))
        let r = body("a + b * c");
        match &r {
            Raw::App(f, rhs, _) => {
                assert_eq!(got_method(f).unwrap().0, "+");
                match rhs.as_ref() {
                    Raw::App(f2, _, _) => assert_eq!(got_method(f2).unwrap().0, "*"),
                    other => panic!("右操作数应是 b * c，得到 {other:?}"),
                }
            }
            other => panic!("期望加法在顶层，得到 {other:?}"),
        }
    }

    #[test]
    fn application_binds_tighter_than_infix() {
        // f a + b  ==>  App(Obj(App(f,a), "+"), b)
        let r = body("f a + b");
        match &r {
            Raw::App(f, _, _) => {
                let (name, recv) = got_method(f).unwrap();
                assert_eq!(name, "+");
                assert!(matches!(recv, Raw::App(..)), "接收者应是 f a，得到 {recv:?}");
            }
            other => panic!("期望 App(Obj(f a,+), b)，得到 {other:?}"),
        }
    }

    #[test]
    fn numeric_literal_desugars_to_nat_succ_chain() {
        // 2  ==>  Nat.succ (Nat.succ Nat.zero)
        let r = body("2");
        let mut depth = 0u32;
        let mut cur = &r;
        loop {
            match cur {
                Raw::App(f, arg, _) => {
                    assert_eq!(got_method(f).unwrap().0, "succ");
                    depth += 1;
                    cur = arg.as_ref();
                }
                Raw::Obj(_, c) => {
                    assert_eq!(c.data.as_str(), "zero");
                    break;
                }
                other => panic!("succ 链结构不对：{other:?}"),
            }
        }
        assert_eq!(depth, 2, "字面量 2 应是两层 succ");
    }

    #[test]
    fn prefix_and_comparison() {
        let r = body("-a");
        assert_eq!(got_method(&r).unwrap().0, "neg");
        let r = body("a == b");
        match &r {
            Raw::App(f, _, _) => assert_eq!(got_method(f).unwrap().0, "=="),
            other => panic!("期望 ==，得到 {other:?}"),
        }
    }

    #[test]
    fn mux_desugars_to_two_applications() {
        // x ? a : b  ==>  App(App(Obj(x, "mux"), a), b)
        let r = body("x ? a : b");
        match &r {
            // 顶层是 (… b)，其函数位是 ((x.mux) a)
            Raw::App(f, _, _) => match f.as_ref() {
                Raw::App(g, _, _) => {
                    let (name, _) = got_method(g).expect("内层应是 x.mux");
                    assert_eq!(name, "mux");
                }
                other => panic!("期望内层是 mux 应用，得到 {other:?}"),
            },
            other => panic!("期望 mux 应用，得到 {other:?}"),
        }
    }

    #[test]
    fn paren_still_works_around_operators() {
        // (a + b) * c  ==>  App(Obj(App(Obj(a,+),b), "*"), c)
        let r = body("(a + b) * c");
        match &r {
            Raw::App(f, _, _) => {
                let (name, recv) = got_method(f).unwrap();
                assert_eq!(name, "*");
                assert!(matches!(recv, Raw::App(..)), "接收者应是 (a+b)，得到 {recv:?}");
            }
            other => panic!("期望 * 在顶层，得到 {other:?}"),
        }
    }
}
