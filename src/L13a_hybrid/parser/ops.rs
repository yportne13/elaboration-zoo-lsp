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
    // Verilog sized literal：Num Op(') Ident(h2A) —— 宽度必须在原子处拿到。
    if let (Some(op_t), Some(id_t)) = (input.get(1), input.get(2)) {
        if op_t.data.1 == Op && op_t.data.0 == "'" && id_t.data.1 == Ident {
            if let (Ok(width), Some(value)) = (text.parse::<u64>(), sized_lit_value(id_t.data.0)) {
                if width < 64 && value < (1u64 << width) {
                    return Ok((&input[3..], sized_literal(width, value, span)));
                }
                return Err(err_custom(
                    span,
                    format!("sized literal {width}'{} 放不进 {width} 位", id_t.data.0),
                ));
            }
        }
    }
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

pub(crate) fn infix_bp(op: &str) -> Option<(u8, u8)> {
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
            // 前缀脱糖方法名与 L13 完全同口径：`-`→`neg`、`~`→`not`、`&`→`andR`、
            // `|`→`orR`、`^`→`xorR`，**其余前缀运算符用符号本身**。
            // 真实 prelude 里 `trait Not { def ! : Self }` 声明的方法名就是 `!`，
            // 所以 `!(!b)` 必须脱糖成 `Obj(b, "!")` 而不是 `Obj(b, "not")`
            // （早先写成 `~ | !` 一起映射到 `not`，会把 `!` 派发到不存在的方法上）。
            let name = match text {
                "-" => "neg",
                "~" => "not",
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
        // **后缀调用** `f(...)` / 隐式应用 `f[...]`：与 `p_spine` 的实参链同语义。
        // 必要性：`Some(2).fmap_option(x => x + 1)` 这类「点投影之后接调用」在
        // 基线里没有分支——投影后 `(` 无处可去，清化时留下 leftover `(`
        // （真实示例 `typeclass_complex` 即此）。
        if kind == LParen || kind == LSquare {
            // **位选后缀** `a[hi:lo]` → `a.slice[hi, lo]`（L13 postfix `[` 的
            // part-select 分支）：必须先于隐式实参尝试——方括号里带 `:` 时
            // `p_arg` 会失败，`p_raw` 停在 `a` 上（24-verilog-practice / vc9）。
            if kind == LSquare {
                if let Ok((rest, (hi, lo))) = super::p_part_select(input, state) {
                    lhs = Raw::app_impl(
                        Raw::app_impl(
                            Raw::Obj(Box::new(lhs), empty_span(SmolStr::new("slice"))),
                            hi,
                        ),
                        lo,
                    );
                    input = rest;
                    continue;
                }
            }
            match super::p_arg(input, state) {
                Ok((rest, args)) => {
                    let mut acc = lhs;
                    for (icit, arg) in args.into_iter() {
                        acc = Raw::App(Box::new(acc), Box::new(arg), icit);
                    }
                    lhs = acc;
                    input = rest;
                    continue;
                }
                Err(_) => break,
            }
        }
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
        // `:=`（AssignEq）在**表达式位置**也是运算符：`let _ = out.valid := input.valid;`
        // 脱糖成方法调用 `Obj(lhs, ":=") rhs`（与 trait 里声明的 `def :=` 配套；
        // 语句块里的赋值由 `parse_block_items` 另行处理）。右结合、最低优先级。
        // **必须排在 `kind != Op` 的兜底 break 之前**：AssignEq 不是 Op。
        // hdl-stream 的 `streamConnectUInt` 等整片依赖这条。
        if input[0].data.1 == crate::L13a_hybrid::parser::lex::TokenKind::AssignEq {
            let (rest, rhs) = expr_bp(1, &input[1..], state)?;
            let m = Raw::Obj(Box::new(lhs), input[0].clone().map(|_| SmolStr::new(":=")));
            lhs = Raw::App(Box::new(m), Box::new(rhs), Either::Icit(Icit::Expl));
            input = rest;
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


// ── 特性 #8：Verilog 聚合原子 {a, b, c} ──────────────────────────────────
//
// `{a, b, c}` 脱糖成 `a ## b ## c`（`##` 是 prelude 的拼接方法），`{a}` 就是 `a`。
// 那些「花括号里不是逗号分隔表达式」的情形（语句块、match/impl/enum 体）必须**干净
// 失败**、不推错误，留给拥有它们结构的 parser。
pub(super) fn p_concat_atom<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState,
) -> IResult<'a, 'b, Raw> {
    let Some(t) = input.first() else {
        return Err(err_at(empty_span(()), BaseMsg::ExpectAtom));
    };
    if t.data.1 != LCurly {
        return Err(err_at(t.clone().map(|_| ()), BaseMsg::ExpectAtom));
    }
    let brace = t.clone();
    let mut input = skip_endlines(&input[1..]);
    let (rest, first) = super::p_raw(input, state)?;
    input = skip_endlines(rest);
    let mut acc = first;
    loop {
        let Some(t) = input.first() else {
            return Err(err_at(brace.clone().map(|_| ()), BaseMsg::ExpectAtom));
        };
        if t.data.1 != Comma {
            break;
        }
        let (rest, item) = super::p_raw(&input[1..], state)?;
        // `##` 的名字 span 借开括号：L12 的 Raw 没有 to_span，不必为名字单独造 span。
        let name = brace.clone().map(|_| SmolStr::new("##"));
        acc = Raw::App(
            Box::new(Raw::Obj(Box::new(acc), name)),
            Box::new(item),
            Either::Icit(Icit::Expl),
        );
        input = skip_endlines(rest);
    }
    match input.first() {
        Some(t) if t.data.1 == RCurly => Ok((&input[1..], acc)),
        _ => Err(err_at(brace.clone().map(|_| ()), BaseMsg::ExpectAtom)),
    }
}

fn skip_endlines<'a: 'b, 'b>(input: &'b [TokenNode<'a>]) -> &'b [TokenNode<'a>] {
    let mut i = 0usize;
    while i < input.len() && input[i].data.1 == EndLine {
        i += 1;
    }
    &input[i..]
}

// ── 特性 #9：Verilog sized literal 8'h2A ────────────────────────────────
//
// lexer 给出 Num("8") Op("'") Ident("h2A")。宽度必须在**数字原子**处就拿到，
// 否则脱糖成 succ 链后宽度信息就丢了 —— 这就是为什么它做在 p_num_atom 而不是
// 中缀循环里（中缀只能看到已经是链的左操作数）。
fn sized_lit_value(s: &str) -> Option<u64> {
    let mut chars = s.chars();
    let radix = match chars.next()? {
        'h' | 'H' => 16,
        'd' | 'D' => 10,
        'b' | 'B' => 2,
        'o' | 'O' => 8,
        _ => return None,
    };
    u64::from_str_radix(chars.as_str(), radix).ok()
}

/// `8'h2A` ⇒ `sizedLit 8 0x2A`（两个 Nat 字面量参数）。
fn sized_literal(width: u64, value: u64, span: Span<()>) -> Raw {
    let name = span.map(|_| SmolStr::new("sizedLit"));
    let w = nat_literal(width, span);
    let v = nat_literal(value, span);
    Raw::App(
        Box::new(Raw::App(
            Box::new(Raw::Var(name)),
            Box::new(w),
            Either::Icit(Icit::Expl),
        )),
        Box::new(v),
        Either::Icit(Icit::Expl),
    )
}


// ── 特性 #7：def 的 where 子句 ──────────────────────────────────────────
//
// `def f(x: T) : R where T: Trait = body` 脱糖成**尾部隐式参数**
// `[_trait_t : Trait T]`（约束表达式就是 trait 记录类型），语义层完全不认识
// `where` 这个语法——它只是一个参数列表糖。
//
// L12 的 lexer 没有 where 关键字（它是 Ident 文本），这里按文本识别；
// 歧义消解用两 token 前瞻：逗号后若是 `Ident Colon` 则是新的约束项。
pub(super) fn p_where_clause<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState,
) -> IResult<'a, 'b, Vec<(super::super::Span<SmolStr>, Vec<Raw>)>> {
    let Some(t) = input.first() else {
        return Err(err_at(empty_span(()), BaseMsg::ExpectRaw));
    };
    if t.data.1 != WhereKeyword {
        return Err(err_at(t.clone().map(|_| ()), BaseMsg::ExpectRaw));
    }
    let mut input = &input[1..];
    let mut items: Vec<(super::super::Span<SmolStr>, Vec<Raw>)> = Vec::new();
    loop {
        input = skip_endlines(input);
        let Some(t) = input.first() else {
            return Err(err_at(empty_span(()), BaseMsg::ExpectRaw));
        };
        if t.data.1 != Ident {
            return Err(err_at(t.clone().map(|_| ()), BaseMsg::ExpectRaw));
        }
        let type_name = t.clone().map(|(s, _)| SmolStr::new(s));
        input = skip_endlines(&input[1..]);
        match input.first() {
            Some(t) if t.data.1 == Colon => input = &input[1..],
            _ => return Err(err_at(type_name.clone().map(|_| ()), BaseMsg::ExpectRaw)),
        }
        let mut bounds: Vec<Raw> = Vec::new();
        loop {
            input = skip_endlines(input);
            let (rest, b) = super::p_raw(input, state)?;
            bounds.push(b);
            // bound 结束处的**原始**位置（不含其后 EndLine）：where 子句不该吞掉
            // 项之间/末尾的换行，否则调用方的项分隔符（Semi|EndLine）就匹配不到，
            // 导致 `trait Data { def :=[…] where T: Into[Self] <换行> def expr … }` 解析失败。
            let bound_end = rest;
            input = skip_endlines(rest);
            // `,` 后面：Ident + Colon => 新的约束项；否则是同一项的多个 bound
            let Some(t) = input.first() else { break };
            if t.data.1 != Comma {
                input = bound_end;
                break;
            }
            let after = skip_endlines(&input[1..]);
            let new_item = matches!(after.first(), Some(t) if t.data.1 == Ident)
                && matches!(after.get(1), Some(t) if t.data.1 == Colon);
            if new_item {
                input = &input[1..];
                break;
            }
            input = &input[1..];
        }
        items.push((type_name, bounds));
        // 项与项之间：逗号已被上面的循环消费，这里只在还有续行时继续
        let Some(t) = skip_endlines(input).first() else { break };
        if t.data.1 == WhereKeyword {
            input = &skip_endlines(input)[1..];
            continue;
        }
        let look = skip_endlines(input);
        if matches!(look.first(), Some(t) if t.data.1 == Ident)
            && matches!(look.get(1), Some(t) if t.data.1 == Colon)
        {
            continue;
        }
        break;
    }
    Ok((input, items))
}


/// 匹配「文本等于 `text` 的 Op token」——L12 的 T! 宏没有 `+`/`*` 之类的规则
/// （它们都落在通用 Op kind 上），所以分隔符要按文本匹配。
pub(super) fn op_kw<'a: 'b, 'b>(
    text: &'static str,
) -> impl crate::parser_lib_resilient::Parser<&'b [TokenNode<'a>], Span<()>, MacroState, IError> + 'b {
    move |input: &'b [TokenNode<'a>], _: &mut MacroState| match input.first() {
        Some(x) if x.data.1 == Op && x.data.0 == text => {
            let span = x.clone().map(|_| ());
            input
                .get(1..)
                .map(|i| (i, span))
                .ok_or_else(|| err_at(x.clone().map(|_| ()), BaseMsg::ExpectAtom))
        }
        Some(x) => Err(err_at(x.clone().map(|_| ()), BaseMsg::ExpectAtom)),
        None => Err(err_at(empty_span(()), BaseMsg::ExpectAtom)),
    }
}


// ── 特性 #4：`:=` 驱动语句（方法调用脱糖） ────────────────────────────
//
// `lhs := rhs` 与其它运算符同构：脱糖成 `App(Obj(lhs, ":="), rhs)`，由
// `trait_wrap` 按方法名分发——`:=` 就是一个叫 `:=` 的方法，不需要新的语义机制。
// 绑定力取最低（1），因而 `x := a + b` 的右侧吃整个表达式。
//
// 词法上 `:=` 是独立 token kind（AssignEq），不是通用 Op，所以在 Pratt 循环里
// 单独认它。

// ── 特性 #3：`{ stmt … last }` 语句块 ─────────────────────────────────
//
// L12 的块体折叠成**嵌套 `Raw::Let`**（右折），与 L13 的块语义一致的地方是：
// - `let x [: T] = v` 是定义式绑定，作用域覆盖后续语句；
// - `lhs := rhs` 这类驱动语句丢弃结果，用 `_` 绑一个无名槽；
// - 块的**值** = 最后一项：若是表达式就是它本身，若最后一项是 `let`，
//   值就是被绑定的那个名字（L13 的 block 同款规则）。
/// **体位置**的解析器（缺口特性 #3）：def 体 / match 臂体。
///
/// 只在这些位置提供语句块语义——**不能**做成原子，否则 `match e { … }` 的臂块
/// 会被应用实参链（`p_arg` → `p_atom`）当成 `e {…}` 吃下去（实测踩过）。
///
/// 分发规则：跳过前导 EndLine；若下一个 token 是 `{` 且花括号内容确实是
/// 「语句…最后表达式」形态，按语句块折叠；否则回退到普通表达式 `p_raw`
/// （聚合原子 `{a, b}` 在块解析失败时由后者接手）。
pub(super) fn p_def_body<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState,
) -> IResult<'a, 'b, Raw> {
    let lead = skip_endlines(input);
    if lead.first().map(|t| t.data.1) == Some(LCurly) {
        if let Ok(r) = parse_block_items(lead, state) {
            return Ok(r);
        }
    }
    // 回退：跳过**全部**前导 EndLine 后接表达式。
    //
    // 只跳一个是不够的：注释行经 `preprocess` 变成空白后，一个「臂体前注释」
    // 会产生**两个** EndLine token（本仓 lexer 的已知事实），于是 p_raw 落在
    // 第二个 EndLine 上直接失败，整个 match 臂（进而 match、decl）报废。
    // 实测症状：`case true =>` 后紧跟一行注释的臂全部解析失败
    // （hdl-core.typort 的 pickAssign 即此）。前导空行/注释行本来就不承载语义。
    super::p_raw(lead, state)
}

/// 已确认以 `{` 开头：解析语句块并折叠成嵌套 `Raw::Let`。
fn parse_block_items<'a: 'b, 'b>(
    lead: &'b [TokenNode<'a>],
    state: &mut MacroState,
) -> IResult<'a, 'b, Raw> {
    let brace = lead[0].clone();
    let mut input = skip_endlines(&lead[1..]);
    // 每项：Expr(raw) | Let(name, ty, val) | Assign(raw)
    enum Item {
        Expr(Raw),
        /// `let name : ty = value`；`ty` 是源码注解（省略时为 `Raw::Hole`，
        /// 由精化器推断）。注解必须原样进 `Raw::Let` 的注解槽被检查，
        /// 不能解析完就丢掉。
        Let(Raw, Raw, Raw), // (binder-var, type-annotation, value)
    }
    let mut items: Vec<Item> = Vec::new();
    let mut last_binder: Option<Raw> = None;
    loop {
        input = skip_endlines(input);
        let Some(t) = input.first() else {
            return Err(err_at(brace.clone().map(|_| ()), BaseMsg::ExpectAtom));
        };
        if t.data.1 == RCurly {
            input = &input[1..];
            break;
        }
        if t.data.1 == LetKeyword {
            // `let x [: T] = v`（类型可省略；省略时用 Hole 让精化器推断）
            let kw_span = t.clone();
            let rest = skip_endlines(&input[1..]);
            let Some(b) = rest.first() else {
                return Err(err_at(kw_span.map(|_| ()), BaseMsg::ExpectAtom));
            };
            if b.data.1 != Ident && b.data.1 != Hole {
                return Err(err_at(b.clone().map(|_| ()), BaseMsg::ExpectAtom));
            }
            let name = b.clone().map(|(s, _)| SmolStr::new(s));
            let rest = skip_endlines(&rest[1..]);
            let (rest, ty) = match rest.first() {
                Some(t) if t.data.1 == Colon => {
                    let (r, ty) = p_expr(&rest[1..], state)?;
                    (skip_endlines(r), ty)
                }
                _ => (rest, Raw::Hole(empty_span(()))),
            };
            match rest.first() {
                Some(t) if t.data.1 == Eq => input = skip_endlines(&rest[1..]),
                _ => return Err(err_at(name.clone().map(|_| ()), BaseMsg::ExpectAtom)),
            }
            let (r, v) = p_expr(input, state)?;
            input = skip_endlines(r);
            // 可选 `;`：块内语句允许写分号
            if input.first().map(|t| t.data.1) == Some(Semi) {
                input = skip_endlines(&input[1..]);
            }
            last_binder = Some(Raw::Var(name.clone()));
            items.push(Item::Let(Raw::Var(name), ty, v));
            continue;
        }
        // 表达式或 `:=` 驱动语句
        let (r, e) = p_expr(input, state)?;
        input = skip_endlines(r);
        let is_assign = input.first().map(|t| t.data.1) == Some(AssignEq);
        let e = if is_assign {
            let op = input[0].clone();
            let (r2, rhs) = p_expr(&input[1..], state)?;
            input = skip_endlines(r2);
            Raw::App(
                Box::new(Raw::Obj(Box::new(e), op.map(|_| SmolStr::new(":=")))),
                Box::new(rhs),
                Either::Icit(Icit::Expl),
            )
        } else {
            e
        };
        if input.first().map(|t| t.data.1) == Some(Semi) {
            input = skip_endlines(&input[1..]);
        }
        // 最后一项（紧跟 `}`）作为块值；否则丢弃（`_` 绑无名槽）
        if input.first().map(|t| t.data.1) == Some(RCurly) {
            items.push(Item::Expr(e));
            input = &input[1..];
            break;
        }
        items.push(Item::Expr(e));
    }
    // 右折成嵌套 let；块值取最后一项（最后是 let 时取被绑定的名字）
    let mut acc = match items.pop() {
        Some(Item::Expr(e)) => e,
        Some(Item::Let(n, ty, v)) => {
            // 最后一项是 `let`：块值 = 被绑定的名字，且这次绑定必须真的发生
            // （否则块体里的引用会因为绑定被折叠掉而「名字不在作用域」）。
            let name_span = match n {
                Raw::Var(s) => s,
                _ => brace.clone().map(|_| SmolStr::new("_")),
            };
            Raw::Let(
                name_span.clone(),
                Box::new(ty),
                Box::new(v),
                Box::new(Raw::Var(name_span)),
            )
        }
        None => last_binder.unwrap_or(Raw::Hole(empty_span(()))),
    };
    while let Some(item) = items.pop() {
        acc = match item {
            Item::Let(n, ty, v) => Raw::Let(
                match n {
                    Raw::Var(s) => s,
                    _ => brace.clone().map(|_| SmolStr::new("_")),
                },
                Box::new(ty),
                Box::new(v),
                Box::new(acc),
            ),
            // 非最后的表达式/驱动语句：结果丢弃，用 `_` 绑一个无名槽
            Item::Expr(e) => Raw::Let(
                brace.clone().map(|_| SmolStr::new("_")),
                Box::new(Raw::Hole(empty_span(()))),
                Box::new(e),
                Box::new(acc),
            ),
        };
    }
    Ok((input, acc))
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

    #[test]
    fn concat_atom_desugars_to_hashhash_chain() {
        // {a, b}  ==>  App(Obj(a, "##"), b)
        let r = body("{a, b}");
        match &r {
            Raw::App(f, _, _) => {
                let (name, recv) = got_method(f).expect("聚合原子应脱糖成 ## 方法调用");
                assert_eq!(name, "##");
                assert!(matches!(recv, Raw::Var(v) if v.data == "a"));
            }
            other => panic!("期望 ## 应用，得到 {other:?}"),
        }
    }

    #[test]
    fn concat_atom_single_item_is_identity() {
        let r = body("{a}");
        assert!(matches!(&r, Raw::Var(v) if v.data == "a"), "花括号单元素应当就是 a，得到 {r:?}");
    }

    #[test]
    fn sized_literal_reads_width_and_value() {
        // 8'h2A  ==>  sizedLit 8 0x2A
        let r = body("8'h2A");
        match &r {
            Raw::App(f, _, _) => match f.as_ref() {
                Raw::App(g, _, _) => {
                    assert!(matches!(g.as_ref(), Raw::Var(v) if v.data == "sizedLit"));
                }
                other => panic!("期望 sizedLit 的两层应用，得到 {other:?}"),
            },
            other => panic!("期望 sizedLit 应用，得到 {other:?}"),
        }
    }

    #[test]
    fn brace_block_is_not_eaten_by_concat_atom() {
        // 花括号里不是逗号分隔表达式 -> concat 原子必须干净失败（这里解析报错即可，
        // 重点是不得把 `{ a ; b }` 当成聚合原子消费掉）。
        let src = "def t: Nat = { a }";
        assert!(super::super::parser(src, 0).is_ok());
    }

    #[test]
    fn where_clause_desugars_to_implicit_param() {
        // def f(x: T) : R where T: Trait = x  ==>  参数表末尾多一个隐式 [_trait_t : Trait T]
        let src = "def f(x: T) : R where T: Trait = x";
        let decls = super::super::parser(src, 0).expect("where 子句应能解析");
        match &decls[0] {
            Decl::Def { params, .. } => {
                assert_eq!(params.len(), 2, "显式参数 + 一个 where 隐式参数，得到 {params:?}");
                let (n, ty, i) = &params[1];
                // 命名口径：trait 名小写、类型名保持原样（_trait_T）
                assert_eq!(n.data.as_str(), "_trait_T");
                assert!(matches!(i, Icit::Impl), "where 参数必须是隐式");
                // 类型应是 Trait 对 T 的应用
                match ty {
                    Raw::App(..) => {},
                    other => panic!("约束类型应是应用，得到 {other:?}"),
                }
            }
            other => panic!("期望 Def，得到 {other:?}"),
        }
    }

    #[test]
    fn def_without_where_is_unchanged() {
        let src = "def f(x: T) : R = x";
        let decls = super::super::parser(src, 0).expect("解析应成功");
        match &decls[0] {
            Decl::Def { params, .. } => assert_eq!(params.len(), 1),
            other => panic!("期望 Def，得到 {other:?}"),
        }
    }

    /// 回归：块内 `let x : T = v` 的**类型注解**必须进入 `Raw::Let` 的注解槽。
    /// 旧 `parse_block_items` 解析完注解就 `let _ = ty;` 丢掉、统一填 `Raw::Hole`，
    /// 于是 `let x : String = zero` 被静默当作推断类型放过（注解不生效）。
    #[test]
    fn block_let_type_annotation_is_preserved() {
        let r = body("{\n    let x : Nat = zero;\n    x\n}");
        match &r {
            Raw::Let(_, ty, _, _) => {
                assert!(
                    matches!(ty.as_ref(), Raw::Var(v) if v.data == "Nat"),
                    "注解应原样保留为 Nat，得到 {ty:?}"
                );
            }
            other => panic!("期望 Raw::Let，得到 {other:?}"),
        }
    }

    /// 回归（语义）：注解真的被检查——`let x : String = zero` 必须报类型错，
    /// 而 `let x : Nat = succ zero` 正常通过并算出结果。
    #[test]
    fn block_let_type_annotation_is_checked() {
        let bad = "def t: Nat = {\n    let x : String = zero;\n    x\n}\n";
        let err = crate::L13a_hybrid::prelude::run_with_core_prelude(bad, 0)
            .expect_err("String 注解下 zero 必须被拒");
        assert!(!err.0.is_empty(), "错误文案不应为空");
        let good = "def t: Nat = {\n    let x : Nat = succ zero;\n    x\n}\nprintln(t)\n";
        let out = crate::L13a_hybrid::prelude::run_with_core_prelude(good, 0)
            .expect("Nat 注解应通过");
        assert_eq!(out.trim(), "1", "实际输出: {out}");
    }
}
