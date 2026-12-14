use crate::parser_lib::*;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum TokenKind {
    DefKeyword,
    LetKeyword,
    PrintlnKeyword,
    EnumKeyword,
    /// L08：`struct` 声明（积类型，脱糖为单 `mk` 构造子 enum）。
    StructKeyword,
    /// L08：`new Name(args)` 构造（脱糖为限定构造子 `Name.mk` 的应用）。
    NewKeyword,
    TypeKeyword, //Universe: Type N
    MatchKeyword,
    CaseKeyword,
    /// L10：`trait` 声明（trait/typeclass 层）。
    TraitKeyword,
    /// L10：`impl` 声明（实例登记，含 inherent impl）。
    ImplKeyword,
    /// L10：`impl ... for ...` 的 `for`。
    ForKeyword,
    /// L10：实例方法体内的接收者 `this`。
    ThisKeyword,
    /// L11：`macro_rules` 声明关键字。
    MacroKeyword,
    /// `class` 声明关键字（缺口特性 #5：HDL/SpinalHDL 风格的 class + 字段/方法）。
    ClassKeyword,
    /// `by`：`calc` 链的证明步骤分隔关键字（`a = b by p`）。
    ///
    /// 它必须是**关键字**而不是 Ident：`calc` 宏的 `$y: raw` 片段靠 p_raw 定界，
    /// 而 p_raw 是并置应用——若 `by` 是 Ident，`z by rfl` 会被吞成 `z by rfl` 三个实参，
    /// 匹配器的 `Token(by)` 就永远等不到（真实 prelude 的 calc 会整条失效）。
    ByKeyword,
    /// `where` 约束子句关键字（def 形参之后的 `where T: Trait`）。
    /// 必须是关键字：否则它在表达式位置会被当成应用实参（`R where T: …`
    /// 里的 `where` 被 `p_spine` 吃成 `App(R, where)`，约束子句就永远读不到）。
    WhereKeyword,

    Hole,
    LParen,
    RParen,
    LSquare,
    RSquare,
    LCurly,
    RCurly,
    Dot,
    Eq,
    /// ;
    Semi,
    /// :
    Colon,
    Arrow,
    DoubleArrow,
    Lambda,
    Comma,
    AssignEq,

    Ident,
    /// L11：宏模式/转写器里的 `$name` 元变量 token（名字含 `$`）。
    MacroIdent,
    Num,
    Op,
    Str,

    EndLine,

    ErrToken,

    Eof,
}

impl std::fmt::Display for TokenKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            TokenKind::DefKeyword     => write!(f, "`def`"),
            TokenKind::LetKeyword     => write!(f, "`let`"),
            TokenKind::PrintlnKeyword => write!(f, "`println`"),
            TokenKind::EnumKeyword    => write!(f, "`enum`"),
            TokenKind::StructKeyword  => write!(f, "`struct`"),
            TokenKind::NewKeyword     => write!(f, "`new`"),
            TokenKind::TypeKeyword    => write!(f, "`Type`"),
            TokenKind::MatchKeyword   => write!(f, "`match`"),
            TokenKind::CaseKeyword    => write!(f, "`case`"),
            TokenKind::TraitKeyword   => write!(f, "`trait`"),
            TokenKind::ImplKeyword    => write!(f, "`impl`"),
            TokenKind::ForKeyword     => write!(f, "`for`"),
            TokenKind::ThisKeyword    => write!(f, "`this`"),
            TokenKind::ClassKeyword    => write!(f, "`class`"),
            TokenKind::ByKeyword       => write!(f, "`by`"),
            TokenKind::WhereKeyword    => write!(f, "`where`"),
            TokenKind::MacroKeyword   => write!(f, "`macro_rules`"),
            TokenKind::Hole           => write!(f, "`_`"),
            TokenKind::LParen         => write!(f, "`(`"),
            TokenKind::RParen         => write!(f, "`)`"),
            TokenKind::LSquare        => write!(f, "`[`"),
            TokenKind::RSquare        => write!(f, "`]`"),
            TokenKind::LCurly         => write!(f, "`{{}}`"),
            TokenKind::RCurly         => write!(f, "`}}`"),
            TokenKind::Dot            => write!(f, "`.`"),
            TokenKind::Eq             => write!(f, "`=`"),
            TokenKind::Semi           => write!(f, "`;`"),
            TokenKind::Colon          => write!(f, "`:`"),
            TokenKind::Arrow          => write!(f, "`->`"),
            TokenKind::DoubleArrow    => write!(f, "`=>`"),
            TokenKind::Lambda         => write!(f, "`\\`"),
            TokenKind::Comma          => write!(f, "`,`"),
            TokenKind::AssignEq       => write!(f, "`:=`"),
            TokenKind::Ident          => write!(f, "identifier"),
            TokenKind::MacroIdent     => write!(f, "macro identifier"),
            TokenKind::Num            => write!(f, "number"),
            TokenKind::Op             => write!(f, "operator"),
            TokenKind::Str            => write!(f, "string"),
            TokenKind::EndLine        => write!(f, "newline"),
            TokenKind::ErrToken       => write!(f, "unexpected token"),
            TokenKind::Eof            => write!(f, "end of file"),
        }
    }
}

pub type Token<'a> = Span<(&'a str, TokenKind)>;

use TokenKind::*;

const KEYWORD: [(&str, TokenKind); 17] = [
    ("def", DefKeyword),
    ("let", LetKeyword),
    ("println", PrintlnKeyword),
    ("enum", EnumKeyword),
    ("struct", StructKeyword),
    ("new", NewKeyword),
    ("Type", TypeKeyword),
    ("match", MatchKeyword),
    ("case", CaseKeyword),
    ("trait", TraitKeyword),
    ("impl", ImplKeyword),
    ("for", ForKeyword),
    ("this", ThisKeyword),
    ("macro_rules", MacroKeyword),
    ("where", WhereKeyword),
    ("class", ClassKeyword),
    ("by", ByKeyword),
];

const OP: [(&str, TokenKind); 16] = [
    ("_", Hole),
    ("(", LParen),
    (")", RParen),
    ("[", LSquare),
    ("]", RSquare),
    ("{", LCurly),
    ("}", RCurly),
    (".", Dot),
    (",", Comma),
    ("=", Eq),
    (";", Semi),
    (":", Colon),
    ("->", Arrow),
    ("=>", DoubleArrow),
    ("\\", Lambda),
    (":=", AssignEq),
];

pub type TokenNode<'a> = Span<(&'a str, TokenKind)>;

fn string(input: Span<&str>) -> Option<(Input<'_>, Token<'_>)> {
    let data = input.data.strip_prefix('"')?;
    let bytes = data.as_bytes();
    let mut end = 0;
    while end < bytes.len() {
        if bytes[end] == b'"' {
            break;
        }
        if bytes[end] == b'\\' {
            end += 2;
        } else {
            end += 1;
        }
    }
    // 终止条件：闭引号必须存在（end==0 合法——`""` 的空内容；未闭合或
    // 转义跳过越过末尾才算失败）。旧组合子版 `pmatch(c != '"')` 至少吃
    // 一字符，空字面量 `""` 被误杀，且 `\` 转义不跳过（`\"` 提前截断）。
    if end >= bytes.len() || bytes[end] != b'"' {
        return None;
    }
    let content = &data[..end];
    let remaining = &data[end + 1..];
    Some((
        Span {
            data: remaining,
            start_offset: input.start_offset + 2 + end as u32,
            end_offset: input.end_offset,
            path_id: input.path_id,
        },
        Span {
            data: (content, Str),
            start_offset: input.start_offset + 1,
            end_offset: input.start_offset + 1 + end as u32,
            path_id: input.path_id,
        },
    ))
}

/// 单独的 `_` 是 Hole；但 `_1` / `_l0` 这类**以下划线开头的标识符**不是——
/// `_` 后面紧跟标识符字符时必须整体按 Ident 读（否则 `struct Tuple2 { _1: A }`
/// 会切成 `Hole` + `Num`，字段名解析不出来：真实 prelude 就靠这个字段名）。
fn hole_only(input: Span<&str>) -> Option<(Input<'_>, Token<'_>)> {
    let (rest, tok) = is('_').map(|x| x.map(|t| (t, Hole))).parse(input)?;
    match rest.data.chars().next() {
        Some(c) if c.is_alphanumeric() || c == '_' => None,
        _ => Some((rest, tok)),
    }
}

fn ident(input: Span<&str>) -> Option<(Input<'_>, Token<'_>)> {
    is(';')
        .map(|x| x.map(|t| (t, Semi)))
        .or(hole_only)
        .or(pmatch(|c: char| c.is_alphabetic() || c == '_')
            .with(pmatch(|c: char| c.is_alphanumeric() || c == '_').option())
            .map(|(head, tail)| {
                let tail_len = tail.map(|t| t.len()).unwrap_or(0);
                // SAFETY: 切片长度 = head（首字符）+ tail_len（后续字符）
                // 之和，head/tail 都派生自同一 `input.data` 的 char 迭代，
                // 字节长度恰好覆盖一个完整 UTF-8 子序列，不会切在字符中间。
                let ident = unsafe {
                    input.data
                        .get_unchecked(..head.len() as usize + tail_len as usize)
                };
                let kind = if let Some((_, k)) = KEYWORD.into_iter().find(|(k, _)| ident == *k) {
                    k
                } else if ident == "until" {
                    // **HDL range operator**（与 L13 lexer 同口径）：`0 until 4` 词法上
                    // 是 Op，表达式层按中缀解析成 `0.until(4)`（`RangeSyntax` 的方法）。
                    // 留在 Ident 会被并置应用读成 `App(App(0, until), 4)`，
                    // 随后对 `Nat` 施加 Pi ⇒ `can not unify (x: ?…) == Nat`（08-control-flow）。
                    Op
                } else {
                    Ident
                };
                Span {
                    data: (ident, kind),
                    start_offset: head.start_offset,
                    end_offset: head.start_offset + head.len() + tail_len,
                    path_id: head.path_id,
                }
            }))
        .parse(input)
}

fn macro_ident(input: Span<&str>) -> Option<(Input<'_>, Token<'_>)> {
    is('$')
        .with(pmatch(|c: char| c.is_alphabetic() || c == '_'))
        .with(pmatch(|c: char| c.is_alphanumeric() || c == '_').option())
        .map(|((head, tail0), tail)| {
            let tail_len = tail.map(|t| t.len()).unwrap_or(0);
            let ident = unsafe {
                input.data
                    .get_unchecked(..head.len() as usize + tail0.len() as usize + tail_len as usize)
            };
            Span {
                data: (ident, MacroIdent),
                start_offset: head.start_offset,
                end_offset: head.start_offset + head.len() + tail0.len() + tail_len,
                path_id: head.path_id,
            }
        })
        .parse(input)
}

fn brace(input: Span<&str>) -> Option<(Input<'_>, Token<'_>)> {
    let lparen = is('(').map(|x| x.map(|y| (y, LParen)));
    let rparen = is(')').map(|x| x.map(|y| (y, RParen)));
    let lsquare = is('[').map(|x| x.map(|y| (y, LSquare)));
    let rsquare = is(']').map(|x| x.map(|y| (y, RSquare)));
    let lcurly = is('{').map(|x| x.map(|y| (y, LCurly)));
    let rcurly = is('}').map(|x| x.map(|y| (y, RCurly)));
    lparen
        .or(rparen)
        .or(lsquare)
        .or(rsquare)
        .or(lcurly)
        .or(rcurly)
        .parse(input)
}

fn op(input: Span<&str>) -> Option<(Input<'_>, Token<'_>)> {
    pmatch(|c: char| {
        ('!'..='\'').contains(&c)
            || ('*'..='/').contains(&c)
            || ((':'..='@').contains(&c) && c != ';')
            || c == '\\'
            || (('^'..='`').contains(&c) && c != '_')
            || c == '|'
            || c == '~'
    })
    .map(|x| {
        let token = if let Some((_, k)) = OP.into_iter().find(|(k, _)| x.data == *k) {
            k
        } else {
            Op
        };
        x.map(move |y| (y, token))
    })
    .parse(input)
}

pub fn lex(input: Span<&str>) -> Option<(Input<'_>, Vec<Token<'_>>)> {
    let num = pmatch(|c: char| c.is_ascii_digit()).map(|x| x.map(|y| (y, Num)));
    let endline = pmatch("\n").map(|x| x.map(|y| (y, EndLine)));
    let err_token = pmatch(|c: char| !c.is_ascii_whitespace()).map(|x| x.map(|y| (y, ErrToken)));
    fn ws<'a, A, P: Parser<Span<&'a str>, A>>(p: P) -> impl Parser<Span<&'a str>, A> {
        let whitespace = pmatch(|c: char| c == ' ' || c == '\t' || c == '\r').option();
        //let whitespace = pmatch(|c: char| c.is_whitespace()).option();
        p.with(whitespace).map(|(a, _)| a)
    }
    //let whitespace = pmatch(|c: char| c == ' ' || c == '\t' || c == '\r').option();
    let whitespace = pmatch(|c: char| c.is_whitespace()).option();
    whitespace
        .with(
            //ws(brace.or(ident).or(num).or(op))
            ws(string.or(macro_ident).or(brace).or(op).or(num).or(ident))
                .or(ws(endline))
                .or(ws(err_token))
                .many0(),
        )
        .map(|(_, token)| token)
        .parse(input)
}

#[test]
fn test() {
    let input = r#"
def Eq[A : U](x: A, y: A): U = (P : A -> U) -> P x -> P y
def refl[A : U, x: A]: Eq[A] x x = _ => px => px

def the(A : U)(x: A): A = x

def m(A : U)(B : U): U -> U -> U = _
def test = a => b => the (Eq (m a a) (x => y => y)) refl

def m : U -> U -> U -> U = _
def test = a => b => c => the (Eq (m a b c) (m c b a)) refl


def pr1 = f => x => f x
def pr2 = f => x => y => f x y
def pr3 = f => f U

def Nat : U
    = (N : U) -> (N -> N) -> N -> N
def mul : Nat -> Nat -> Nat
    = a => b => N => s => z => a _ (b _ s) z
def ten : Nat
    = N => s => z => s (s (s (s (s (s (s (s (s (s z)))))))))
def hundred = mul ten ten

println hundred

def mystr = "hello world"

println mystr

enum Bool {
    true
    false
}

enum Nat {
    zero
    succ(n: Nat)
}

def two = succ(succ(zero))

def add(x: Nat, y: Nat): Nat = {
    match x {
        case zero => y
        case succ(n) => succ(add(n, y))
    }
}

def four = add(two, two)

println four

"#;
    let ret = lex(Span {
        data: input,
        start_offset: 0,
        end_offset: input.len() as u32,
        path_id: 0,
    })
    .unwrap();
    for x in ret.1 {
        println!("{} @ {}", x.data.0, x.start_offset)
    }
}
