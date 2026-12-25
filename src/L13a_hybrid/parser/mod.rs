use smol_str::SmolStr;
use lex::{TokenKind, TokenNode};
use syntax::{ClassItem, Decl, Either, Icit, Pattern, Raw};

use std::rc::Rc;
use rustc_hash::FxHashMap as HashMap;
use serde::{Serialize, Deserialize};

use crate::parser_lib_resilient::*;

use macros::*;
pub use macros::MacroRule;

mod derive;
pub(crate) mod lex;
pub mod syntax;
mod macros;
pub(crate) mod ops;

use TokenKind::*;

use super::empty_span;

/// 解析热路径上的调试开关一次读取：`env::var_os` 每次都会锁进程环境
/// （Windows 上 µs 级），而 `expand_derives` 逐文件、decl-macro 逐规则都会
/// 走到这里。与 mod.rs 的 `L12_DEBUG_ON` 同口径；只影响调试打印。
static DERIVE_DBG_ON: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("L13A_DERIVE_DBG").is_some());
static DECL_MACRO_DBG_ON: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("L13A_DECL_MACRO_DBG").is_some());
/// `L13A_DUMP_DECL_MACROS=<dir>`：逐次 `env::var_os` 还要取到值（分配），
/// 一次读取后沿用 `Option<OsString>`。
static DUMP_DECL_MACROS_DIR: std::sync::LazyLock<Option<std::ffi::OsString>> =
    std::sync::LazyLock::new(|| std::env::var_os("L13A_DUMP_DECL_MACROS"));

#[derive(Debug, Clone, Copy)]
pub enum BaseMsg {
    Expect(TokenKind),
    EmptyVec,
    ExpectRaw,
    ExpectAtom,
    ExpectDecl,
}

#[derive(Debug, Clone)]
pub enum ErrMsg {
    Base(BaseMsg),
    /// A parser-level error with a full user-facing message.
    Custom(String),
}

use std::fmt;

impl fmt::Display for BaseMsg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BaseMsg::Expect(tk) => write!(f, "expected {}", tk),
            BaseMsg::EmptyVec   => write!(f, "expected at least one element"),
            BaseMsg::ExpectRaw  => write!(f, "expected expression"),
            BaseMsg::ExpectAtom => write!(f, "expected atom"),
            BaseMsg::ExpectDecl => write!(f, "expected declaration"),
        }
    }
}

impl fmt::Display for ErrMsg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ErrMsg::Base(msg) => fmt::Display::fmt(msg, f),
            ErrMsg::Custom(msg) => write!(f, "{}", msg),
        }
    }
}

#[derive(Debug, Clone)]
pub struct IError {
    pub msg: Span<ErrMsg>,
}

/// 错误进度 = 错误锚定的 token 源偏移。`or_far` 用它保留"最远失败"的备选
/// 错误，而不是 last-branch-wins 把正确位置吞掉（review R6：`p_decl` 的
/// `or` 链会把 `def` 在 `)` 处的错误换成 `enum` 分支在 `def` 处的错误）。
impl ErrorProgress for IError {
    fn parse_progress(&self) -> u32 {
        self.msg.start_offset
    }
}

type IResult<'a, 'b, O> = Result<(&'b [TokenNode<'a>], O), IError>;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MacroExpansionInfo {
    pub name: String,
    pub start_offset: u32,
    pub end_offset: u32,
    pub expanded_text: String,
    /// Whether the recorded `name` is an actual macro NAME token at the call
    /// site. Direct invocations (p_raw/p_decl) always are. Fragment-driven
    /// invocations (e.g. the `Expr` fragment used by `module`/`when` bodies)
    /// record the first call-site token as `name`, which is only a macro name
    /// when that token itself starts a nested macro call (like `when`); for a
    /// plain body statement (`sum := a +^ b`) the first token is user code and
    /// must not be treated as a macro name by goto-definition.
    pub name_token_is_macro: bool,
    /// Definition location of the macro rule that matched at this use site:
    /// byte offsets of the macro name token in the file that declared
    /// `macro_rules <name>`, plus that file's path_id. All `None` for macros
    /// without a textual definition (built-in `stringify`).
    pub def_start_offset: Option<u32>,
    pub def_end_offset: Option<u32>,
    pub def_path_id: Option<u32>,
}


// macro_rules 状态：错误流 + 宏规则表（Rc 快照）+ 展开记录（LSP）。
/// 累积宏表：整表包 `Rc`、每条规则表包 `Rc`。parse 期只在 `macro_rules`
/// 声明点经 `Rc::make_mut` 增量插入（此时表独占，O(1)）；展开期
/// `p_raw`/`p_decl` 递归用 `state.1.clone()` 传快照——Rc 克隆 O(1)，
/// 取代过去每次展开对整表（含规则匹配器/转写器树）的深克隆；入口
/// `state.1.get(..).cloned()` 同理降为规则表的 Rc 克隆。
pub type MacroState = (Vec<IError>, Rc<HashMap<String, Rc<Vec<MacroRule>>>>, Vec<MacroExpansionInfo>);

/// 宏展开重解析的递归深度上限：自递归宏（`macro_rules m { () => { m } }` +
/// `def x = m`）在展开后再次命中同名宏，若不加限制会无限递归直至栈溢出
/// （LSP 可在任意用户源码上触发）。合法宏/块嵌套深度远小于此值；超限推
/// 一条 IError 并停止展开（不再递归）。
const MAX_MACRO_EXPANSION_DEPTH: u32 = 256;

thread_local! {
    /// 当前线程的宏展开重解析深度（普通解析不计入）。
    static MACRO_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// 本次 parser_with_macros* 调用是否命中过宏展开深度上限（用于穿透多规则
    /// fallback：内层 Err 被规则尝试吞掉后，仍保证顶层 parse 诚实报错而非 Ok）。
    static MACRO_DEPTH_EXHAUSTED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// RAII 深度守卫：`enter` 成功即计数 +1，`Drop`（含 panic 展开）时 -1。
pub(super) struct MacroDepthGuard;

impl MacroDepthGuard {
    /// 进入下一层展开；已达上限返回 `None`（调用方推 IError 并退化）。
    pub(super) fn enter() -> Option<Self> {
        MACRO_DEPTH.with(|d| {
            let n = d.get();
            if n >= MAX_MACRO_EXPANSION_DEPTH {
                MACRO_DEPTH_EXHAUSTED.with(|c| c.set(true));
                None
            } else {
                d.set(n + 1);
                Some(MacroDepthGuard)
            }
        })
    }
}

pub(crate) fn macro_depth_was_exhausted() -> bool {
    MACRO_DEPTH_EXHAUSTED.with(|c| c.get())
}

pub(crate) fn reset_macro_depth_exhausted() {
    MACRO_DEPTH_EXHAUSTED.with(|c| c.set(false));
}

impl Drop for MacroDepthGuard {
    fn drop(&mut self) {
        MACRO_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

/// 展开超限错误（span 取宏调用首 token）。
fn macro_depth_error(input: &[TokenNode<'_>]) -> IError {
    IError {
        msg: input
            .first()
            .map(|x| x.to_span())
            .unwrap_or(empty_span(()))
            .map(|_| ErrMsg::Custom(format!(
                "macro expansion too deep (limit {})",
                MAX_MACRO_EXPANSION_DEPTH
            ))),
    }
}

pub fn debug_owned_tokens_to_string(tokens: &[OwnedToken]) -> String {
    owned_tokens_to_string(tokens)
}

fn owned_tokens_to_string(tokens: &[OwnedToken]) -> String {
    let mut result = String::new();
    for (i, tok) in tokens.iter().enumerate() {
        if i > 0 {
            result.push(' ');
        }
        // Wrap Str tokens in double quotes (string literals)
        if tok.data.1 == TokenKind::Str {
            result.push('"');
            result.push_str(&tok.data.0);
            result.push('"');
        } else {
            result.push_str(&tok.data.0);
        }
    }
    result
}

/// 把展开 token 序列化成文本（仅用于 `MacroExpansionInfo.expanded_text`
/// 的 LSP 记录；展开本身已改为 `splice_transcriber` 直接拼接 token，不再
/// 经过「序列化 → 重词法」往返）。与 `owned_tokens_to_string` 逐字节一致。
fn borrowed_tokens_to_string(tokens: &[TokenNode<'_>]) -> String {
    let mut result = String::new();
    for (i, tok) in tokens.iter().enumerate() {
        if i > 0 {
            result.push(' ');
        }
        // Wrap Str tokens in double quotes (string literals)
        if tok.data.1 == TokenKind::Str {
            result.push('"');
            result.push_str(tok.data.0);
            result.push('"');
        } else {
            result.push_str(tok.data.0);
        }
    }
    result
}

/// 相邻 EndLine 折叠 + 丢弃 Eof：整串重词法按构造具备的两个归一化行为
/// （lexer 的 endline matcher 是 many1——连续换行合一；Eof 不产出）。
/// 直接拼接据此对齐，保证与旧重词法路径的 token 流逐 token 一致。
fn splice_push<'t>(out: &mut Vec<TokenNode<'t>>, tok: TokenNode<'t>) {
    if tok.data.1 == TokenKind::Eof {
        return;
    }
    if tok.data.1 == TokenKind::EndLine
        && out.last().map_or(false, |p| p.data.1 == TokenKind::EndLine)
    {
        return;
    }
    out.push(tok);
}

/// 直接拼接展开 token（不落文本）：沿转写器树行走，
/// - 元变量捕获：按借用原样拼入（捕获 token 在匹配期就带调用点 span/path）；
/// - 模板字面量：span 改写为整个宏调用区间（调用点 path）——定义点 span
///   泄漏进报错文案是过去「直接拼接失败」的根因，按调用点改写即按构造
///   消除；下游消费 TokenNode 切片而非文本。
/// 语义与旧「`replace` 深拷贝 → 序列化 → 重词法 → span_map 回查」路径
/// 一致（Group 的逐迭代选表、BuiltIn 的 Str 化、EndLine 折叠/Eof 过滤），
/// 但免去捕获 token 的 String 深拷贝、整串序列化与二次词法。
fn splice_transcriber<'t>(
    trans: &'t MacroTranscriber,
    metavars: &[(&'t str, &'t [OwnedToken])],
    invocation_start: u32,
    invocation_end: u32,
    call_site_path: u32,
    out: &mut Vec<TokenNode<'t>>,
) -> Result<(), IError> {
    match trans {
        MacroTranscriber::Basic(toks) => {
            for tok in toks.iter() {
                if tok.data.1 == TokenKind::MacroIdent {
                    if let Some((_, cap)) = metavars.iter().find(|z| z.0 == tok.data.0) {
                        for t0 in cap.iter() {
                            splice_push(out, Span {
                                data: (t0.data.0.as_str(), t0.data.1),
                                start_offset: t0.start_offset,
                                end_offset: t0.end_offset,
                                path_id: t0.path_id,
                            });
                        }
                        continue;
                    }
                }
                splice_push(out, Span {
                    data: (tok.data.0.as_str(), tok.data.1),
                    start_offset: invocation_start,
                    end_offset: invocation_end,
                    path_id: call_site_path,
                });
            }
            Ok(())
        }
        MacroTranscriber::Sequence(parts) => {
            for p in parts.iter() {
                splice_transcriber(p, metavars, invocation_start, invocation_end, call_site_path, out)?;
            }
            Ok(())
        }
        MacroTranscriber::Group(x) => {
            let used = x.get_used_metavars();
            // 每个被引用的元变量名 → 该名下的**全部**捕获（按 metavars 条目序）。
            //
            // 这里必须保留全部条目：匹配器的重复体每命中一次就往捕获表追加一组
            // `($x2, $z, $q)`，而转写器的重复体要按**出现次数**逐次展开。
            // 旧实现只取第一组（`vec![*toks]`）⇒ `loop_num` 恒为 1 ⇒ 重复体永远只展开
            // 一次：`calc` 的三步链因此丢掉第三步（2 步链不出错、3 步起全错，
            // 真实示例 `adder_proof` 的 `add_left_eq` 即此）。
            let vars: Vec<(&'t str, Vec<&'t [OwnedToken]>)> = {
                let mut order: Vec<&'t str> = Vec::new();
                let mut by_name: std::collections::HashMap<&'t str, Vec<&'t [OwnedToken]>> =
                    std::collections::HashMap::new();
                for (name, toks) in metavars.iter() {
                    if !used.contains(*name) {
                        continue;
                    }
                    if !by_name.contains_key(*name) {
                        order.push(*name);
                    }
                    by_name.entry(*name).or_default().push(*toks);
                }
                order
                    .into_iter()
                    .map(|n| (n, by_name.remove(n).unwrap()))
                    .collect()
            };
            // 与 `MacroTranscriber::replace` Group 同口径（macros.rs）：任一引用元变量
            // 零捕获 ⇒ 整组展开 0 次（`slices` 为空的元变量不会在 `metavars` 里出现，
            // 因此还需检查 `used` 中是否有变量根本没出现在 vars 里——那说明它零捕获）。
            let used_names: std::collections::HashSet<&str> = used.iter().map(|s| s.as_str()).collect();
            let has_zero_capture = used_names.len() > vars.len()
                || vars.iter().any(|v| v.1.is_empty());
            let loop_num = if has_zero_capture {
                0
            } else {
                vars.iter().map(|v| v.1.len()).max().unwrap_or(0)
            };
            for i in 0..loop_num {
                let tables: Result<Vec<(&'t str, &'t [OwnedToken])>, IError> = vars.iter()
                    .map(|(name, slices)| {
                        if slices.len() == 1 {
                            Ok((*name, slices[0]))
                        } else if slices.len() == loop_num {
                            Ok((*name, slices[i]))
                        } else {
                            Err(IError { msg: empty_span(ErrMsg::Base(BaseMsg::Expect(TokenKind::RParen))) })
                        }
                    })
                    .collect();
                splice_transcriber(x, &tables?, invocation_start, invocation_end, call_site_path, out)?;
            }
            Ok(())
        }
        MacroTranscriber::BuiltIn => {
            for (_, toks) in metavars.iter() {
                for t0 in toks.iter() {
                    splice_push(out, Span {
                        data: (t0.data.0.as_str(), TokenKind::Str),
                        start_offset: t0.start_offset,
                        end_offset: t0.end_offset,
                        path_id: t0.path_id,
                    });
                }
            }
            Ok(())
        }
    }
}

trait ParserExt<I: Copy, A, S> {
    fn many1(self) -> impl Parser<I, Vec<A>, S, IError>;
    fn many1_sep<P: Parser<I, X, S, IError>, X>(self, sep: P) -> impl Parser<I, Vec<A>, S, IError>;
}

impl<'a: 'b, 'b, A, T: Parser<&'b [TokenNode<'a>], A, MacroState, IError>> ParserExt<&'b [TokenNode<'a>], A, MacroState> for T {
    fn many1(self) -> impl Parser<&'b [TokenNode<'a>], Vec<A>, MacroState, IError> {
        move |input, state: &mut MacroState| match self.many0().parse(input, state) {
            Ok((i, v)) if v.is_empty() => Err(IError {
                msg: i.first()
                    .map(|x| x.to_span())
                    .unwrap_or(empty_span(()))
                    .map(|_| ErrMsg::Base(BaseMsg::EmptyVec))
            }),
            x => x,
        }
    }
    fn many1_sep<P, X>(self, sep: P) -> impl Parser<&'b [TokenNode<'a>], Vec<A>, MacroState, IError>
    where
        P: Parser<&'b [TokenNode<'a>], X, MacroState, IError>,
    {
        move |input, state: &mut MacroState| {
            // 先试第一个 item：失败时**保留底层错误**（含失败 token 的真实
            // span），不再像 `many0_sep` 那样吞掉错误、再在包装层用"剩余输
            // 入首 token"伪装成 EmptyVec——后者会把语法错误定位到失败 decl
            // 的起点（review R6）。
            let (mut input, first) = self.parse(input, state)?;
            let mut result = vec![first];
            loop {
                let (after_sep, _) = match sep.parse(input, state) {
                    Ok(x) => x,
                    Err(_) => break,
                };
                match self.parse(after_sep, state) {
                    Ok((i, a)) => {
                        input = i;
                        result.push(a);
                    }
                    // 与 `many0_sep` 旧语义一致：分隔符已消费、下一个 item
                    // 失败即正常结束（尾随换行/空行等），不报错。
                    Err(_) => {
                        input = after_sep;
                        break;
                    }
                }
            }
            Ok((input, result))
        }
    }
}

/// 解析 decl 序列。decl 流必须吃完全部 token：残留 token（`;` / 垃圾
/// token 曾把后续 decl 静默截断）一律报错，并带**首个残余 token**的内容
/// 与偏移——`;` 结尾这类最常见错误不再无从定位。任何解析失败都折叠为
/// 整体 `Err("parse error")`（契约被 l12 blackbox 钉死）。
pub fn parser(input: &str, id: u32) -> Result<Vec<Decl>, String> {
    parser_with_span(input, id).map_err(|(msg, _)| msg)
}

/// 解析错误（P10 第二步）：文案 + 可选位置。
///
/// 文案与 [`parser`] 的契约**逐字节一致**（`"parse error"` / 残余 token 那条），
/// 只有位置是新增的：IError 的 span（失败 token 处）或残余 token 的 span。
pub type ParseError = (String, Option<Span<()>>);

fn span_of(s: &Span<ErrMsg>) -> Option<Span<()>> {
    // 0,0 是"无位置"哨兵（空输入 / lexer 失败）；有偏移才返回
    if s.start_offset == 0 && s.end_offset == 0 {
        None
    } else {
        Some(Span {
            data: (),
            start_offset: s.start_offset,
            end_offset: s.end_offset,
            path_id: s.path_id,
        })
    }
}

/// 带位置的解析入口：[`parser`] 的契约 + 错误位置（供 LSP/诊断消费）。
pub fn parser_with_span(input: &str, id: u32) -> Result<Vec<Decl>, ParseError> {
    // 无外部宏表就是 `parser_with_macros_full` 的 `global = empty` 情形；
    // 共用同一条 lex → 宏展开 → derive 展开 → 残余 token/错误定位的管线，
    // 不再维护第二份逐字节复制出来的副本（错误文案与位置两处必须永远一致）。
    parser_with_macros_full(input, id, &Default::default()).0
}



/// 带**外部宏表**的解析入口（跨文件装载用）：返回 (声明, 导出宏表)。
pub fn parser_with_macros(
    input: &str,
    id: u32,
    global: &HashMap<String, Rc<Vec<MacroRule>>>,
) -> Result<(Vec<Decl>, HashMap<String, Rc<Vec<MacroRule>>>), ParseError> {
    let (res, exports, _expansions) = parser_with_macros_full(input, id, global);
    res.map(|decls| (decls, exports))
}

/// 带外部宏表的完整解析输出：语法错误/派生错误不丢导出宏表与宏展开记录，
/// 供 LSP（诊断 + expandMacro / goto-macro）复用与 `parser_with_macros` 同源。
pub fn parser_with_macros_full(
    input: &str,
    id: u32,
    global: &HashMap<String, Rc<Vec<MacroRule>>>,
) -> (
    Result<Vec<Decl>, ParseError>,
    HashMap<String, Rc<Vec<MacroRule>>>,
    Vec<MacroExpansionInfo>,
) {
    reset_macro_depth_exhausted();
    let clean: HashMap<String, Rc<Vec<MacroRule>>> = global
        .iter()
        .filter(|(k, _)| !k.starts_with("__exported__"))
        .map(|(k, v)| (k.clone(), Rc::clone(v)))
        .collect();
    fn exports_of(
        table: &HashMap<String, Rc<Vec<MacroRule>>>,
    ) -> HashMap<String, Rc<Vec<MacroRule>>> {
        table
            .iter()
            .filter(|(k, _)| {
                !k.starts_with("__exported__")
                    && table.contains_key(&format!("__exported__{}", k))
            })
            .map(|(k, v)| (k.clone(), Rc::clone(v)))
            .collect()
    }
    match lex::lex(Span {
        data: input,
        start_offset: 0,
        end_offset: input.len() as u32,
        path_id: id,
    }) {
        Some((_, ret)) => {
            let mut err_collect: MacroState = (vec![], Rc::new(clean), vec![]);
            Rc::make_mut(&mut err_collect.1)
                .entry("stringify".to_owned())
                .or_insert_with(|| {
                    Rc::new(vec![MacroRule {
                        matcher: MacroMatcher::Metavar {
                            name: empty_span(SmolStr::new("")),
                            fragment: MacroFragment::Ident,
                        },
                        transcriber: MacroTranscriber::BuiltIn,
                        def_start_offset: None,
                        def_end_offset: None,
                        def_path_id: None,
                    }])
                });
            match p_top.many1_sep(kw(EndLine).many1()).parse(&ret, &mut err_collect) {
                Ok((rest, opts)) => {
                    let decls: Vec<Decl> = opts.into_iter().flatten().collect();
                    // **derive 展开**（L13 的 `expand_derives` 同位，宏感知入口）：
                    // 宏展开完成后、精化之前把 `#[derive(Bundle/HdlEnum/Show)]` 与
                    // `impl IMasterSlave` 展开成普通 decl。
                    let (decls, derive_errors) = expand_derives(decls);
                    let exports = exports_of(&err_collect.1);
                    let expansions = std::mem::take(&mut err_collect.2);
                    if rest.is_empty() {
                        if let Some(e) = derive_errors.into_iter().next() {
                            let span = span_of(&e.msg);
                            return (
                                Err((format!("derive error: {}", e.msg.data), span)),
                                exports,
                                expansions,
                            );
                        }
                        if macro_depth_was_exhausted() {
                            return (
                                Err((
                                    format!("macro expansion too deep (limit {})", MAX_MACRO_EXPANSION_DEPTH),
                                    rest.first().map(|t| t.to_span()),
                                )),
                                exports,
                                expansions,
                            );
                        }

                        (Ok(decls), exports, expansions)
                    } else {
                        let t = &rest[0];
                        (
                            Err((
                                format!(
                                    "parse error: leftover token `{}` @ {},{}",
                                    t.data.0, t.start_offset, t.end_offset
                                ),
                                Some(t.to_span()),
                            )),
                            exports,
                            expansions,
                        )
                    }
                }
                Err(e) => {
                    let span = span_of(&e.msg)
                        .or_else(|| err_collect.0.first().and_then(|c| span_of(&c.msg)));
                    let exports = exports_of(&err_collect.1);
                    let expansions = std::mem::take(&mut err_collect.2);
                    (Err(("parse error".to_owned(), span)), exports, expansions)
                }
            }
        }
        None => (Err(("parse error".to_owned(), None)), HashMap::default(), Vec::new()),
    }
}

/// 从 `impl` 头的 Self 类型里取构造子名（`Raw::Var(n)` 或其应用链的头）。
fn raw_ctor_name(r: &Raw) -> Option<SmolStr> {
    match r {
        Raw::Var(n) => Some(n.data.clone()),
        Raw::App(t, ..) => raw_ctor_name(t),
        _ => None,
    }
}

/// derive 展开期的错误：名字的 span 若拿不到就退化为空 span（错误照样上报）。
fn mk_derive_error(r: &Raw, text: String) -> IError {
    let m = ErrMsg::Custom(text);
    IError { msg: raw_ctor_span(r).map(|sp| sp.map(|_| m.clone())).unwrap_or_else(|| empty_span(m)) }
}

/// 同上，返回名字的 span（错误定位用）。
fn raw_ctor_span(r: &Raw) -> Option<Span<()>> {
    match r {
        Raw::Var(n) => Some(n.to_span()),
        Raw::App(t, ..) => raw_ctor_span(t),
        _ => None,
    }
}

/// derive 展开（移植自 L13 `parser::expand_derives`，字段按本层 AST 调整）：
/// 逐 decl 展开 `#[derive(...)]`（Bundle / HdlEnum / Show），并把
/// `impl IMasterSlave for X` 的端口方向规格替换成生成的方向化方法。
fn expand_derives(decls: Vec<Decl>) -> (Vec<Decl>, Vec<IError>) {
    if *DERIVE_DBG_ON {
        for d in decls.iter() {
            if let Decl::Derive { traits, decl } = d {
                eprintln!("[derive-dbg] {} traits={:?} inner-kind={}",
                    decl.name(), traits.iter().map(|t| t.data.to_string()).collect::<Vec<_>>(),
                    match decl.as_ref() { Decl::Enum { .. } => "enum", Decl::Class { .. } => "class", Decl::Def { .. } => "def", _ => "other" });
            }
        }
    }
    let registry = derive::default_derive_registry();
    let mut result = vec![];
    let mut errors = vec![];
    // Pass 1：收集本文件里所有 `#[derive(Bundle)]` 结构（名字 → 参数/字段），
    // 以及所有结构名与「有 impl IMasterSlave」的类型——与声明顺序无关。
    let mut bundle_structs: HashMap<SmolStr, (Span<SmolStr>, Vec<(Span<SmolStr>, Raw, Icit)>, Vec<(Span<SmolStr>, Raw, Icit)>)> = HashMap::default();
    let mut all_structs: std::collections::HashSet<SmolStr> = std::collections::HashSet::new();
    let mut imasterslave_types: derive::BundleSet = std::collections::HashSet::new();
    for decl in &decls {
        match decl {
            Decl::Enum { name, .. } => {
                all_structs.insert(name.data.clone());
            }
            Decl::Derive { traits, decl } => {
                if let Decl::Enum { name, params, cases, .. } = decl.as_ref() {
                    all_structs.insert(name.data.clone());
                    if traits.iter().any(|t| t.data == "Bundle") && cases.len() == 1 {
                        bundle_structs.insert(
                            name.data.clone(),
                            (name.clone(), params.clone(), cases[0].1.clone()),
                        );
                    }
                }
            }
            Decl::ImplDecl { trait_name, name, need_create, .. } => {
                if !*need_create && trait_name.data == "IMasterSlave" {
                    if let Some(struct_name) = raw_ctor_name(name) {
                        imasterslave_types.insert(struct_name);
                    }
                }
            }
            _ => {}
        }
    }
    let bundle_names: derive::BundleSet = bundle_structs.keys().cloned().collect();

    for decl in decls {
        match decl {
            Decl::Derive { traits, decl } => {
                let inner = *decl;
                // **只展开注册表认识的 derive 宏**（Bundle/HdlEnum/Show）。
                // 其余（用户自定义 trait 的 derive、未知 trait）必须**保留**
                // `Decl::Derive` 交给精化层：那里按「trait 方法都有默认体 ⇒
                // 生成空 impl」派生，条件不满足就**明确报错**——解析期静默
                // 吞掉会变成「坏程序静默通过」。
                let known: Vec<_> = traits
                    .iter()
                    .filter(|t| registry.contains_key(t.data.as_str()))
                    .cloned()
                    .collect();
                let unknown: Vec<_> = traits
                    .iter()
                    .filter(|t| !registry.contains_key(t.data.as_str()))
                    .cloned()
                    .collect();
                let generated = derive::expand_derive(&registry, &known, &inner, &bundle_names);
                if unknown.is_empty() {
                    result.push(inner);
                } else {
                    result.push(Decl::Derive { traits: unknown, decl: Box::new(inner) });
                }
                result.extend(generated);
            }
            Decl::ImplDecl { trait_name, name, params, trait_params, methods, need_create, from_class, assoc, statics } => {
                if !need_create && trait_name.data == "IMasterSlave" {
                    if let Some(struct_name) = raw_ctor_name(&name) {
                        if let Some((struct_span, struct_params, fields)) = bundle_structs.get(&struct_name) {
                            match derive::derive_imasterslave(struct_span, struct_params, fields, &params, &methods, &bundle_names, &imasterslave_types) {
                                Ok(methods) => {
                                    result.push(Decl::ImplDecl { trait_name, name, params, trait_params, methods, need_create, from_class, assoc, statics });
                                    continue;
                                }
                                Err(msg) => {
                                    errors.push(mk_derive_error(&name, msg.clone()));
                                }
                            }
                        } else if all_structs.contains(&struct_name) {
                            errors.push(mk_derive_error(&name, format!(
                                "impl IMasterSlave for `{}` requires `#[derive(Bundle)]` on the struct",
                                struct_name
                            )));
                        }
                    }
                }
                result.push(Decl::ImplDecl { trait_name, name, params, trait_params, methods, need_create, from_class, assoc, statics });
            }
            other => result.push(other),
        }
    }
    (result, errors)
}
macro_rules! T {
    [def] => { $crate::L13a_hybrid::parser::TokenKind::DefKeyword };
    [let] => { $crate::L13a_hybrid::parser::TokenKind::LetKeyword };
    [Type] => { $crate::L13a_hybrid::parser::TokenKind::TypeKeyword };
    [this] => { $crate::L13a_hybrid::parser::TokenKind::ThisKeyword };
    [_] => { $crate::L13a_hybrid::parser::TokenKind::Hole };
    ['('] => { $crate::L13a_hybrid::parser::TokenKind::LParen };
    [')'] => { $crate::L13a_hybrid::parser::TokenKind::RParen };
    ['['] => { $crate::L13a_hybrid::parser::TokenKind::LSquare };
    [']'] => { $crate::L13a_hybrid::parser::TokenKind::RSquare };
    ['{'] => { $crate::L13a_hybrid::parser::TokenKind::LCurly };
    ['}'] => { $crate::L13a_hybrid::parser::TokenKind::RCurly };
    [.] => { $crate::L13a_hybrid::parser::TokenKind::Dot };
    [,] => { $crate::L13a_hybrid::parser::TokenKind::Comma };
    [=] => { $crate::L13a_hybrid::parser::TokenKind::Eq };
    [;] => { $crate::L13a_hybrid::parser::TokenKind::Semi };
    [:] => { $crate::L13a_hybrid::parser::TokenKind::Colon };
    [->] => { $crate::L13a_hybrid::parser::TokenKind::Arrow };
    [=>] => { $crate::L13a_hybrid::parser::TokenKind::DoubleArrow };
    ['\\'] => { $crate::L13a_hybrid::parser::TokenKind::Lambda };
    [:=] => { $crate::L13a_hybrid::parser::TokenKind::AssignEq };
}

fn kw<'a: 'b, 'b>(p: TokenKind) -> impl Parser<&'b [TokenNode<'a>], Span<()>, MacroState, IError> {
    move |input: &'b [TokenNode<'a>], _: &mut MacroState| match input.first() {
        Some(x) => if x.data.1 == p {
            input
                .get(1..)
                .map(|i| (i, x.map(|_| ())))
                .ok_or_else(|| IError {
                    msg: x.map(|_| ErrMsg::Base(BaseMsg::Expect(p)))
                })
        } else {
            Err(IError {
                msg: x.map(|_| ErrMsg::Base(BaseMsg::Expect(p)))
            })
        },
        _ => Err(IError {
            msg: empty_span(ErrMsg::Base(BaseMsg::Expect(p)))
        }),
    }
}

/// 名字词法：与 string 同匹配，产出 Span<SmolStr>。
fn smolstr<'a: 'b, 'b>(
    p: TokenKind,
) -> impl Parser<&'b [TokenNode<'a>], Span<SmolStr>, MacroState, IError> {
    move |input: &'b [TokenNode<'a>], _: &mut MacroState| match input.first() {
        Some(x) => {
            if x.data.1 == p {
                input
                    .get(1..)
                    .map(|i| (i, x.map(|s| SmolStr::new(s.0))))
                    .ok_or_else(|| IError {
                        msg: x.map(|_| ErrMsg::Base(BaseMsg::Expect(p))),
                    })
            } else {
                Err(IError {
                    msg: x.map(|_| ErrMsg::Base(BaseMsg::Expect(p))),
                })
            }
        }
        _ => Err(IError {
            msg: empty_span(ErrMsg::Base(BaseMsg::Expect(p))),
        }),
    }
}

fn string<'a: 'b, 'b>(p: TokenKind) -> impl Parser<&'b [TokenNode<'a>], Span<String>, MacroState, IError> {
    move |input: &'b [TokenNode<'a>], _: &mut MacroState| match input.first() {
        Some(x) => if x.data.1 == p {
            input
                .get(1..)
                .map(|i| (i, x.map(|s| s.0.to_owned())))
                .ok_or_else(|| IError {
                    msg: x.map(|_| ErrMsg::Base(BaseMsg::Expect(p)))
                })
        } else {
            Err(IError {
                msg: x.map(|_| ErrMsg::Base(BaseMsg::Expect(p)))
            })
        },
        _ => Err(IError {
            msg: empty_span(ErrMsg::Base(BaseMsg::Expect(p)))
        }),
    }
}

fn kw_is<'a: 'b, 'b>(p: TokenKind, s: &'a str) -> impl Parser<&'b [TokenNode<'a>], Span<()>, MacroState, IError> {
    move |input: &'b [TokenNode<'a>], _: &mut MacroState| match input.first() {
        Some(x) => if x.data.1 == p && x.data.0 == s {
            input
                .get(1..)
                .map(|i| (i, x.map(|_| ())))
                .ok_or_else(|| IError {
                    msg: x.map(|_| ErrMsg::Base(BaseMsg::Expect(p)))
                })
        } else {
            Err(IError {
                msg: x.map(|_| ErrMsg::Base(BaseMsg::Expect(p)))
            })
        },
        _ => Err(IError {
            msg: empty_span(ErrMsg::Base(BaseMsg::Expect(p)))
        }),
    }
}



fn string_is<'a: 'b, 'b>(p: TokenKind, s: &'a str) -> impl Parser<&'b [TokenNode<'a>], Span<String>, MacroState, IError> {
    move |input: &'b [TokenNode<'a>], _: &mut MacroState| match input.first() {
        Some(x) => if x.data.1 == p && x.data.0 == s {
            input
                .get(1..)
                .map(|i| (i, x.map(|s| s.0.to_owned())))
                .ok_or_else(|| IError {
                    msg: x.map(|_| ErrMsg::Base(BaseMsg::Expect(p)))
                })
        } else {
            Err(IError {
                msg: x.map(|_| ErrMsg::Base(BaseMsg::Expect(p)))
            })
        },
        _ => Err(IError {
            msg: empty_span(ErrMsg::Base(BaseMsg::Expect(p)))
        }),
    }
}

/// ( p )
fn paren<'a: 'b, 'b, P, O>(p: P) -> impl Parser<&'b [TokenNode<'a>], O, MacroState, IError>
where
    P: Parser<&'b [TokenNode<'a>], O, MacroState, IError>,
{
    (kw(LParen), kw(EndLine).option(), p, kw(EndLine).option(), kw(RParen)).map(|c| c.2)
}

/// [ p ]
fn square<'a: 'b, 'b, P, O>(p: P) -> impl Parser<&'b [TokenNode<'a>], O, MacroState, IError>
where
    P: Parser<&'b [TokenNode<'a>], O, MacroState, IError>,
{
    (kw(LSquare), kw(EndLine).option(), p, kw(EndLine).option(), kw(RSquare)).map(|c| c.2)
}

/// [ p ]（Cut 版：内层失败记入诊断流并回退，供隐式实参表的软恢复）
fn square_cut<'a: 'b, 'b, P, O>(p: P) -> impl Parser<&'b [TokenNode<'a>], Result<O, Span<()>>, MacroState, IError>
where
    P: Parser<&'b [TokenNode<'a>], O, MacroState, IError>,
{
    Cut((kw(LSquare), (kw(EndLine).option(), p), (kw(EndLine).option(), kw(RSquare))))
        .map(|c| match c.1 {
            Some((_, result)) => Ok(result),
            None => Err(c.0),
        })
}

/// { p }
fn brace<'a: 'b, 'b, P, O>(p: P) -> impl Parser<&'b [TokenNode<'a>], O, MacroState, IError>
where
    P: Parser<&'b [TokenNode<'a>], O, MacroState, IError>,
{
    (
        kw(LCurly),
        // **任意多** EndLine：连续换行被 lexer 合并成**一个** EndLine token，
        // 而「注释行隔开」的换行是两个 token。只容许一个会让「体首/体尾有注释」
        // 的声明解析失败（真实 prelude 里到处都是这种写法）。
        kw(EndLine).many0(),
        p,
        kw(EndLine).many0(),
        kw(RCurly),
    )
        .map(|c| c.2)
}

fn p_atom1<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Raw> {
    smolstr(Ident)
        .map(Raw::Var)
        .or(Cut((kw(TypeKeyword), string(Num))).map(|(_, num)| Raw::U(
            num.and_then(|x| x.data.parse::<u32>().ok()).unwrap_or(0),
        )))
        .or(kw(ThisKeyword).map(|s| Raw::Var(s.map(|_| SmolStr::new("this")))))
        .or(kw(Hole).map(|s| Raw::Hole(s.map(|_| ()))))
        .or(smolstr(Str).map(|x| Raw::LiteralIntro(x.map(|s| unescape(&s)))))
        // 数字字面量（缺口特性 #2）：就地脱糖成 Nat.zero / Nat.succ 链
        .or(ops::p_num_atom)
        // Verilog 聚合原子 {a, b}（缺口特性 #8）：非逗号列表时干净失败
        .or(ops::p_concat_atom)
        // **元组字面量** `(a, b, …)` → `Tuple2.mk`/`Tuple3.mk`/…（L13 表面）：
        // 单项括号组仍是普通括号表达式。示例里的 `Tuple2[Boolean, Boolean]`
        // 与 `((a ^ b) ^ ci, (a & b) | …)` 都靠这条（L12 基线没有它）。
        .or_far(|input: &'b [TokenNode<'a>], state: &mut MacroState| {
            let (input2, _) = kw(LParen).parse(input, state)?;
            let (input3, items) = p_raw
                .many1_sep((kw(T![,]), kw(EndLine).option()))
                .parse(input2, state)?;
            let (rest, _) = kw(RParen).parse(input3, state)?;
            let n = items.len();
            if n == 1 {
                return Ok((rest, items.into_iter().next().unwrap()));
            }
            let mk_name = SmolStr::new(format!("Tuple{n}.mk"));
            // Raw 没有 to_span（L12 基线未提供）：用**括号组**的首尾 token span 拼。
            let first_span = input.first().map(|t| t.to_span()).unwrap_or_else(|| empty_span(()));
            let last_idx = input.len() - rest.len() - 1;
            let last_span = input.get(last_idx).map(|t| t.to_span()).unwrap_or_else(|| empty_span(()));
            let mk_span = (first_span + last_span).map(|_| mk_name.clone());
            Ok((rest, items.into_iter().fold(Raw::Var(mk_span), |acc, it| {
                Raw::App(Box::new(acc), Box::new(it), Either::Icit(Icit::Expl))
            })))
        })
        .or(paren(p_raw))
        .parse(input, state)
}

fn p_atom<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Raw> {
    // L08 积类型：原子 + 左结合多段投影链（`p.x.y`）；L07 只允许单段。
    (p_atom1, (kw(T![.]), smolstr(Ident)).many0())
        .map(|(x, t)| t.into_iter().fold(x, |acc, (_, f)| Raw::Obj(Box::new(acc), f)))
        .parse(input, state)
        .map_err(|_e| {
            IError {
                msg: input
                    .first()
                    .map(|x| x.map(|_| ErrMsg::Base(BaseMsg::ExpectAtom)))
                    .unwrap_or(empty_span(ErrMsg::Base(BaseMsg::ExpectAtom))),
            }
        })
}

fn p_arg<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Vec<(Either, Raw)>> {
    // 方括号内逗号分隔的隐式实参表：`f[A, B]` ≡ `f[A][B]`（L11 起同款，2026-09-19 回移植）
    let named_impl_arg = square_cut(
        (smolstr(Ident), Cut((kw(Eq), p_raw))).map(|(x, t)| (Either::Name(x), t.1.unwrap_or(Raw::Hole(empty_span(())))))
            .or(p_raw.map(|t| (Either::Icit(Icit::Impl), t)))
            .many0_sep(kw(T![,]))
    ).map(|x| x.ok().unwrap_or_default());

    // **调用语法** `f(a, b)`（L13 表面大量使用，例如 `Eq(Self, U)`）：
    // 一对括号里的逗号列表 ⇒ 依次应用（`f a b`），与并置应用等价。
    // 必须排在单原子实参之前，否则 `(a, b)` 会被 p_atom 的括号原子吃掉后失败。
    let call_args = (
        kw(LParen),
        // 实参表可跨行：`(` 之后、逗号之后、`)` 之前都容许 EndLine。
        // - 逗号后不容许 ⇒ 跨行调用退化成**元组字面量**（`Eq (Tuple2.mk A B)`），
        //   `Eq` 只拿到一个实参 ⇒ `expected universe; got (y: Tuple2) → Type 0`；
        // - `(` 后不容许 ⇒ `PortEntry.mk(` + 换行 直接解析失败（hdl-check 的
        //   `registerPortTable` 即此）。与 L13 的括号后缀处理同款。
        // `many0_sep`：支持**零元调用** `f()`（L13 表面里大量出现，例如 `combDepth()`）。
        kw(EndLine).many0(),
        p_raw.many0_sep((kw(Comma), kw(EndLine).many0())),
        kw(EndLine).many0(),
        kw(RParen),
    )
        .map(|(_, _, items, _, _)| {
            items
                .into_iter()
                .map(|t| (Either::Icit(Icit::Expl), t))
                .collect::<Vec<_>>()
        });

    // **并置实参拒收 `{`**（与 L13 的 `p_explicit_arg` 同口径）：花括号块属于外层结构，
    // 不是实参。不拒收的话 `$sel: raw` / `$val: raw` 会把 `switch sel { … }` 的块当成
    // Verilog 聚合实参吃下去（`p_raw` 在 `{ is 0 {…} default {…} }` 上失败但已「试过」，
    // 且更常见的情形 `{ r := a }` 是**单元素**聚合 ⇒ 直接吃成功）⇒ switch 规则永远匹配不上，
    // 落到 `$x: raw` 兜底只吃 `switch sel` 两个 token ⇒ `module` 规则跟着失败。
    let explicit_arg = |input: &'b [TokenNode<'a>], state: &mut MacroState| {
        if matches!(input.first().map(|t| t.data.1), Some(LCurly)) {
            return Err(IError {
                msg: input
                    .first()
                    .map(|t| t.map(|_| ErrMsg::Base(BaseMsg::ExpectAtom)))
                    .unwrap_or_else(|| empty_span(ErrMsg::Base(BaseMsg::ExpectAtom))),
            });
        }
        p_atom(input, state).map(|(rest, t)| (rest, vec![(Either::Icit(Icit::Expl), t)]))
    };

    let arg_parser = named_impl_arg.or(call_args).or(explicit_arg);

    arg_parser.parse(input, state)
}

/// **位选后缀** `a[hi:lo]`（`:` 分隔）→ `a.slice[hi, lo]`（L13 postfix `[` 的
/// part-select 分支同款）。方括号里没有 `:` 时不是位选，留给隐式实参路径。
pub(super) fn p_part_select<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState,
) -> IResult<'a, 'b, (Raw, Raw)> {
    let (input, _) = kw(LSquare).parse(input, state)?;
    let (input, hi) = p_raw(input, state)?;
    let (input, _) = kw(Colon).parse(input, state)?;
    let (input, lo) = p_raw(input, state)?;
    let (input, _) = kw(RSquare).parse(input, state)?;
    Ok((input, (hi, lo)))
}

fn p_spine<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Raw> {
    let (input, head) = p_atom(input, state)?;
    // 位选后缀优先（`a[3:0]`）：必须在隐式实参之前，否则方括号里的 `:` 会让
    // `[3:0]` 解析失败、`p_raw` 停在 `a` 上（24-verilog-practice / vc9）。
    let (mut input, mut head) = (input, head);
    while let Ok((rest, (hi, lo))) = p_part_select(input, state) {
        head = Raw::app_impl(
            Raw::app_impl(
                Raw::Obj(Box::new(head), empty_span(SmolStr::new("slice"))),
                hi,
            ),
            lo,
        );
        input = rest;
    }
    let (input, args) = p_arg.many0().map(|x| x.concat()).parse(input, state)?;

    let result = args.into_iter().fold(head, |acc, (icit, arg)| {
        Raw::App(Box::new(acc), Box::new(arg), icit)
    });

    Ok((input, result))
}

fn p_bind<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Span<SmolStr>> {
    smolstr(Ident).or(smolstr(Hole)).parse(input, state)
}

fn p_lam_binder<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState,
) -> IResult<'a, 'b, (Span<SmolStr>, Either)> {
    let explicit_binder = p_bind.map(|x| (x, Either::Icit(Icit::Expl)));
    let implicit_binder = square(p_bind).map(|x| (x, Either::Icit(Icit::Impl)));
    let named_binder =
        square((smolstr(Ident), kw(Eq), p_bind)).map(|(x, _, y)| (y, Either::Name(x)));

    explicit_binder
        .or(implicit_binder)
        .or(named_binder)
        .parse(input, state)
}

fn p_lam<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Raw> {
    (p_lam_binder.many1(), kw(T![=>]), p_raw)
        .map(|(binder, _, ty)| {
            binder
                .into_iter()
                .rev()
                .fold(ty, |acc, x| Raw::Lam(x.0, x.1, Box::new(acc)))
        })
        .parse(input, state)
}

/// [x: A] or [x]
fn p_pi_impl_binder<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState,
) -> IResult<'a, 'b, Vec<(Span<SmolStr>, Raw, Icit)>> {
    square(
        (
            p_bind,
            (kw(Colon), p_raw).option().map(|x| match x {
                Some((_, x)) => x,
                None => Raw::Hole(empty_span(())),
            }),
        )
            .map(|(xs, a)| (xs, a, Icit::Impl))
            .many0_sep(kw(T![,])),
    )
    .parse(input, state)
}

fn p_pi_binder<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState,
) -> IResult<'a, 'b, Vec<(Span<SmolStr>, Raw, Icit)>> {
    // 解析显式参数 (x : A)
    let explicit_binder = paren(
        (
            p_bind,
            kw(Colon).with(p_raw),
        )
            .map(|(xs, a)| (xs, a.1, Icit::Expl))
            // 参数列表可跨行（`def add_cong(a: Nat, a2: Nat,\n             e1: …)`）：
            // 逗号之后容许任意多 EndLine（真实示例 `theorem_proving` 即此）。
            .many0_sep((kw(T![,]), kw(EndLine).many0())),
    );

    p_pi_impl_binder.or(explicit_binder).parse(input, state)
}

fn p_pi<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Raw> {
    (p_pi_binder.many1(), kw(T![->]), p_raw)
        .map(|(binder, _, ty)| {
            binder
                .into_iter()
                .flat_map(|x| x.into_iter())
                .rev()
                .fold(ty, |acc, (binder, ty, icit)| {
                    Raw::Pi(binder, icit, Box::new(ty), Box::new(acc))
                })
        })
        .parse(input, state)
}

fn fun_or_spine<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Raw> {
    (p_spine, (kw(Arrow), p_raw).option())
        .map(|(sp, tail)| match tail {
            Some((kw, cod)) => Raw::Pi(
                kw.map(|_| SmolStr::new("_")),
                Icit::Expl,
                Box::new(sp),
                Box::new(cod),
            ),
            None => sp,
        })
        .parse(input, state)
}

fn p_let<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Raw> {
    let simple_lhs = smolstr(Ident).or_far(kw(Hole).map(|s| s.map(|_| SmolStr::new("_"))));
    // 解构模式的 span 取**整个括号组**（`(` 到 `)`）：合成的临时绑定代表的是
    // 这个模式整体，观察面（hover/inlay）必须锚在模式上，不能借用 `let`
    // 关键字的 span（否则无注解 let 的类型 inlay 会被挂到 `let` 后面）。
    let tuple_item = smolstr(Ident)
        .or_far(kw(Hole).map(|s| s.map(|_| SmolStr::new("_"))));
    let tuple_lhs = (
        kw(LParen),
        kw(EndLine).option(),
        tuple_item.many1_sep((kw(T![,]), kw(EndLine).many0())),
        kw(EndLine).option(),
        kw(RParen),
    )
        .map(|(lp, _, ids, _, rp)| ((lp + rp).map(|_| ()), ids));
    (
        kw(LetKeyword),
        tuple_lhs
            .map(|v| (Some(v), None))
            .or(simple_lhs.map(|s| (None, Some(s))))
            .or_far(kw(Hole).map(|s| (None, Some(s.map(|_| SmolStr::new("_")))))),
        (kw(Colon), kw(EndLine).many0(), p_raw).map(|(_, _, x)| x).option(),
        kw(Eq),
        // `=` 之后容许换行（`let ret: T =` + 换行 + `calc {…}` —— `adder_proof` 形状）
        kw(EndLine).many0(),
        p_raw,
        kw(Semi),
        // 末尾两项合并成一项：该组合子库的元组 Parser 只实现到 8 元。
        (kw(EndLine).many0(), p_raw),
    )
        .map(|(let_kw, (tuple, simple), ann, _, _, val, _, (_, body))| {
            // **解构 let** `let (x, y) = v; body` 脱糖成：
            // `let _tk = v; let x = _tk._1; let y = _tk._2; body`
            // （TupleN 的字段就是 `_1.._n`；来源是 L13 表面 —— 真实示例
            //  `adder_proof` 的 `let (sum, co) = full_adder(…)` 即此）。
            if let Some((lhs_span, ids)) = tuple {
                let tmp = SmolStr::new(format!("_tk{}", let_kw.start_offset));
                let mut out = body;
                for (i, id) in ids.iter().enumerate().rev() {
                    let proj = Raw::Obj(
                        Box::new(Raw::Var(lhs_span.map(|_| tmp.clone()))),
                        id.clone().map(|_| SmolStr::new(format!("_{}", i + 1))),
                    );
                    out = Raw::Let(
                        id.clone(),
                        Box::new(Raw::Hole(empty_span(()))),
                        Box::new(proj),
                        Box::new(out),
                    );
                }
                return Raw::Let(
                    lhs_span.map(|_| tmp.clone()),
                    Box::new(ann.unwrap_or(Raw::Hole(empty_span(())))),
                    Box::new(val),
                    Box::new(out),
                );
            }
            Raw::Let(
                simple.unwrap_or_else(|| let_kw.map(|_| SmolStr::new("_"))),
                Box::new(ann.unwrap_or(Raw::Hole(empty_span(())))),
                Box::new(val),
                Box::new(body),
            )
        })
        .parse(input, state)
}

fn p_pattern<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Pattern> {
    (
        // struct 模式糖（与 L11/L12/L13 同款）：`Wrap { p1, p2 }` 脱糖成单构造子
        // enum 的 `Wrap.mk(p1, p2)` 模式。struct 在解析期就展开成单 case enum
        // （case 名即 `Name.mk`），所以这里只需在名字上补 `.mk` 后缀。
        smolstr(Ident),
        brace(p_pattern.many1_sep(kw(T![,]))),
    )
        .map(|(x, t)| Pattern::Con(x.map(|t| SmolStr::new(format!("{t}.mk"))), t, Icit::Expl))
        .or((
            smolstr(Ident),
            paren(p_pattern.many0_sep(kw(T![,])))
                .or(square(
                    (smolstr(Ident), kw(T![=]), p_pattern)
                        .map(|(n, _, p)| Pattern::Named(n, Box::new(p)))
                        .or(p_pattern.map(|x| x.to_impl()))
                        .many0_sep(kw(T![,])),
                ))
                .many0()
                .map(|x| x.concat()),
        )
            .map(|(x, t)| Pattern::Con(x, t, Icit::Expl)))
        .or(kw(T![_]).map(|x| Pattern::Any(x, Icit::Expl)))
        // **元组模式** `(p1, p2, …)` → `TupleN.mk(p1, …)`（L13 表面）：
        // 真实示例 `adder_proof` 的 `case (nil, nil)` / `case (cons(…), cons(…))` 依赖它。
        .or_far(|input: &'b [TokenNode<'a>], state: &mut MacroState| {
            let (input2, _) = kw(LParen).parse(input, state)?;
            let (input3, pats) = p_pattern
                .many1_sep((kw(T![,]), kw(EndLine).many0()))
                .parse(input2, state)?;
            let (rest, _) = kw(RParen).parse(input3, state)?;
            if pats.len() >= 2 {
                let n = pats.len();
                let first_span = input.first().map(|t| t.to_span()).unwrap_or_else(|| empty_span(()));
                let last_idx = input.len() - rest.len() - 1;
                let last_span = input.get(last_idx).map(|t| t.to_span()).unwrap_or_else(|| empty_span(()));
                let span = (first_span + last_span)
                    .map(|_| SmolStr::new(format!("Tuple{n}.mk")));
                Ok((rest, Pattern::Con(span, pats, Icit::Expl)))
            } else {
                Ok((rest, pats.into_iter().next().unwrap()))
            }
        })
        .parse(input, state)
}

fn p_match<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Raw> {
    (
        kw(MatchKeyword),
        p_raw,
        brace(
            (kw(CaseKeyword), p_pattern, kw(T![=>]), ops::p_def_body)
                .map(|(_, pattern, _, body)| (pattern, body))
                // 臂间允许连续空行：注释行经 preprocess 剥成空白后仍产生
                // EndLine，单 EndLine 分隔会把「臂间注释」打成语法错误
                .many0_sep(kw(EndLine).many1()),
        ),
    )
        .map(|(_, scrutinee, body)| Raw::Match(Box::new(scrutinee), body))
        .parse(input, state)
}

/// `new Name(a, b, ...)` —— L08 积类型构造语法糖：脱糖成限定构造子
/// `Name.mk` 的显式应用（`struct` 注册的构造子名就是 `{Name}.mk`）。
/// 结果可直接接 `.field` 投影后缀链（与原子同等待遇）；裸 spine 实参位
/// 仍不接 `new`（p_arg 不动）。
fn p_new<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Raw> {
    (
        kw(NewKeyword),
        smolstr(Ident),
        paren(p_raw.many0_sep(kw(T![,]))),
        (kw(T![.]), smolstr(Ident)).many0(),
    )
        .map(|(_, name, args, suffixes)| {
            let head = args.into_iter().fold(
                Raw::Var(name.map(|x| SmolStr::new(format!("{x}.mk")))),
                |acc, x| Raw::App(Box::new(acc), Box::new(x), Either::Icit(Icit::Expl)),
            );
            suffixes
                .into_iter()
                .fold(head, |acc, (_, f)| Raw::Obj(Box::new(acc), f))
        })
        .parse(input, state)
}

fn p_raw<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Raw> {
    if let Some(macro_decl) = input.first().and_then(|x| state.1.get(x.data.0).cloned()) {
        for m in macro_decl.iter() {
            if let Ok((i, t)) = m.matcher.to_parser().parse(input.get(1..).unwrap(), state) {
                let invocation_start = input[0].start_offset;
                let invocation_end = if input.len() > i.len() { input[input.len() - i.len() - 1].end_offset } else { input[0].end_offset };
                let call_site_path = input[0].path_id;
                // 直接拼接展开 token（不再「序列化成串 → 整串重词法 →
                // span_map 回查」）：元变量捕获在匹配期就带调用点 span，按
                // 借用原样拼入；模板字面量的 span 改写为整个宏调用区间。
                // 过去直接拼接失败的根因是定义点 span 泄漏进报错文案——
                // span 按调用点改写即按构造消除；下游消费 TokenNode 切片
                // 而非文本。
                let captures: Vec<(&str, &[OwnedToken])> =
                    t.iter().map(|(name, toks)| (name.as_str(), toks.as_slice())).collect();
                let mut t_borrowed: Vec<TokenNode> = Vec::new();
                splice_transcriber(&m.transcriber, &captures, invocation_start, invocation_end, call_site_path, &mut t_borrowed)?;
                // Record macro expansion info（expanded_text 只服务 LSP
                // 记录，从拼接好的 token 借用序列化，单次分配、零深拷贝）。
                {
                    let consumed = input.len() - i.len();
                    let start = input[0].start_offset;
                    let end = if consumed > 0 { input[consumed - 1].end_offset } else { input[0].end_offset };
                    state.2.push(MacroExpansionInfo {
                        name: input[0].data.0.to_string(),
                        start_offset: start,
                        end_offset: end,
                        expanded_text: borrowed_tokens_to_string(&t_borrowed),
                        name_token_is_macro: true,
                        def_start_offset: m.def_start_offset,
                        def_end_offset: m.def_end_offset,
                        def_path_id: m.def_path_id,
                    });
                }
                let _guard = match MacroDepthGuard::enter() {
                    Some(g) => g,
                    // 展开深度超限：停止递归，返回错误（由上层 recover 记录）。
                    None => return Err(macro_depth_error(input)),
                };
                let mut temp_state = (vec![], state.1.clone(), vec![]);
                let ret = p_raw(&t_borrowed, &mut temp_state)?;
                state.0.extend(temp_state.0);
                state.2.extend(temp_state.2);
                if !ret.0.is_empty() {
                    state.0.push(IError { msg: ret.0.first().unwrap().map(|_| ErrMsg::Base(BaseMsg::Expect(TokenKind::EndLine))) });
                } else {
                    // The literal-Token matcher eats one EndLine after each
                    // matched token (see MacroMatcher::Token), so a rule
                    // ending in `}` consumes the newline that separates this
                    // invocation from the NEXT statement/declaration/match
                    // arm. Callers use that newline as a separator (p_let
                    // chains, the decl list, match-arm lists), and losing it
                    // surfaced as "expected newline"/"expected `}`" leftover
                    // errors — e.g. `def f(...): Unit = when c { ... }` as
                    // the second-to-last declaration. Give exactly one eaten
                    // trailing EndLine back (mirrors the decl-level macro
                    // dispatch's backoff in p_decl); a real last statement
                    // token (e.g. the `3` in `twice 3`) stays consumed.
                    let consumed = input.len() - i.len();
                    let i = if consumed > 0
                        && input[consumed - 1].data.1 == TokenKind::EndLine
                        && !matches!(i.first().map(|t| t.data.1), Some(TokenKind::EndLine))
                    {
                        input.get(consumed - 1..).unwrap()
                    } else {
                        i
                    };
                    return Ok((i, ret.1))
                }
            }
        }
    }
    p_raw_plain(input, state)
}

fn p_raw_plain<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Raw> {
    p_lam
        .or(p_let)
        .or(p_pi)
        // 表达式层（缺口特性 #1）：运算符在 fun_or_spine 之上按绑定力解析
        .or(ops::p_expr)
        .or(p_match)
        .or(p_new)
        .parse(input, state)
        .map_err(|_e| IError {
            msg: input
                .first()
                .map(|x| x.map(|_| ErrMsg::Base(BaseMsg::ExpectRaw)))
                .unwrap_or(empty_span(ErrMsg::Base(BaseMsg::ExpectRaw)))
        })
}

/// where 子句 → 尾部隐式参数（缺口特性 #7 的脱糖核心）。
///
/// `where T: C1` 对每个 (类型名, bound) 造一个隐式参数 `_<trait>_<Type>`，类型是
/// trait 记录的应用（`Trait Type arg…`）。def 与 **trait 方法签名**共用这同一实现：
/// hdl-types 的 `trait Data { def :=[T](that: T): Unit where T: Into[Self] }` 依赖它。
fn where_to_params(
    params: &mut Vec<(crate::parser_lib::Span<SmolStr>, Raw, Icit)>,
    items: Vec<(crate::parser_lib::Span<SmolStr>, Vec<Raw>)>,
) {
    for (type_name, bounds) in items {
        for bound in bounds {
            // 约束项写成 trait 记录类型： Trait Type arg1 arg2 …
            let trait_name = match &bound {
                Raw::Var(n) => n.data.clone(),
                Raw::App(head, _, _) => match head.as_ref() {
                    Raw::Var(n) => n.data.clone(),
                    _ => SmolStr::new(""),
                },
                _ => SmolStr::new(""),
            };
            let inst_name = SmolStr::new(format!(
                "_{}_{}",
                trait_name.to_lowercase(),
                type_name.data
            ));
            let mut app = Raw::App(
                Box::new(Raw::Var(type_name.clone().map(|_| trait_name.clone()))),
                Box::new(Raw::Var(type_name.clone())),
                Either::Icit(Icit::Impl),
            );
            // bound 自己的显式实参按应用序追加成隐式实参
            let mut args: Vec<&Raw> = Vec::new();
            let mut cur = &bound;
            while let Raw::App(head, arg, _) = cur {
                args.push(arg.as_ref());
                cur = head.as_ref();
            }
            for arg in args.into_iter().rev() {
                app = Raw::App(
                    Box::new(app),
                    Box::new(arg.clone()),
                    Either::Icit(Icit::Impl),
                );
            }
            let name_span = crate::parser_lib::Span {
                data: inst_name,
                start_offset: type_name.start_offset,
                end_offset: type_name.end_offset,
                path_id: type_name.path_id,
            };
            params.push((name_span, app, Icit::Impl));
        }
    }
}
fn p_def<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Decl> {
    // 终止性信任属性（L13a 预处理指令 `//#[trusted]` 转成的 `#[trusted]`；
    // p_def 自身消费，使 impl/class/trait 方法体里的标注同样可用）。
    let (input, trusted) = if let Ok((rest, ())) = p_trusted_attr(input) {
        let mut rest = rest;
        while rest.first().map(|t| t.data.1) == Some(EndLine) {
            rest = &rest[1..];
        }
        (rest, true)
    } else {
        (input, false)
    };
    (
        kw(DefKeyword),
        // 方法/定义名允许运算符（`def +(v: A): A`）：运算符表达式的脱糖就是
        // 方法调用 `Obj(lhs, op)`，没有这个就声明不出被分发的那个方法。
        // `:=` 是**专属 token**（`AssignEq`，L12 的赋值语法），不在 `Op` 里；
        // hdl-types 的 `trait Data { def :=[T](that: T): Unit … }` 要声明它。
        smolstr(Ident)
            .or(smolstr(Op))
            .or(kw(AssignEq).map(|s| s.map(|_| SmolStr::new(":=")))),
        p_pi_binder
            .many0()
            .map(|x| x.into_iter().flatten().collect::<Vec<_>>()),
        // 返回类型可写在 `:` 的下一行（真实示例 `adder_proof` 的 `double_step` 即此）
        (kw(T![:]), kw(EndLine).many0(), p_raw).map(|(_, _, x)| x).option(),
        // where 子句（缺口特性 #7）：解析期脱糖成尾部隐式参数，见 ops::p_where_clause
        ops::p_where_clause.option(),
        kw(T![=]),
        // 体：`{ stmt… last }` 语句块（缺口特性 #3）或普通表达式
        ops::p_def_body,
    )
        .map(move |(_, name, params, ret, where_clause, _, body)| {
            let mut params = params;
            if let Some(items) = where_clause {
                where_to_params(&mut params, items);
            }
            Decl::Def {
                name,
                params,
                ret_type: ret.unwrap_or(Raw::Hole(empty_span(()))),
                body,
                trusted,
            }
        })
        .parse(input, state)
}

fn p_print<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Decl> {
    (kw(PrintlnKeyword), p_raw)
        .map(|(_, x)| Decl::Println(x))
        .parse(input, state)
}

fn p_enum<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Decl> {
    (
        kw(EnumKeyword),
        smolstr(Ident),
        p_pi_binder
            .many0()
            .map(|x| x.into_iter().flatten().collect::<Vec<_>>()),
        brace((
            // 前导空行（注释剥离后产生）容忍
            kw(EndLine).many0(),
            (
                smolstr(Ident),
                p_pi_binder
                    .many0()
                    .map(|x| x.into_iter().flatten().collect::<Vec<_>>()),
                (kw(T![->]), p_raw).option().map(|x| x.map(|y| y.1)),
            )
                // case 间允许连续空行：注释行经 preprocess 剥成空白后仍产生
                // EndLine，单 EndLine 分隔会把「case 间注释」打成语法错误
                // （同 match 臂；L08 p_enum 同款，回合对齐）
                // **零构造子**合法（`enum Void {}` 是不可居留类型，真实 prelude 就有）
                .many1_sep(kw(EndLine).many1())
                .option(),
        )
            .map(|(_, v)| v.unwrap_or_default())),
    )
        .map(|(_, name, params, fields)| Decl::Enum {
            name,
            params,
            cases: fields,
        })
        .parse(input, state)
}

/// `struct Name[A: U, ...] { field: Type ... }` —— L08 积类型语法糖：脱糖成
/// **单构造子 enum**，构造子名为 `{Name}.mk`，字段全部显式（Expl），参数走
/// 隐式方括号组（`[A]` / `[A: U]`）。字段可依赖参数与在前字段（依赖积 /
/// Sigma）。构造用 `new Name(e1, e2)` 或限定名 `Name.mk`；字段访问 `p.field`
/// 走 enum 投影（值级）与 `.mk` 构造子类型链剥层（类型级，见 elaboration）。
fn p_struct<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Decl> {
    (
        kw(StructKeyword),
        smolstr(Ident),
        p_pi_impl_binder.option().map(|x| x.unwrap_or_default()),
        brace((
            // 前导空行（注释剥离后产生的 EndLine）也要容忍
            kw(EndLine).many0(),
            (smolstr(Ident), kw(T![:]), p_raw)
                .map(|(name, _, ty)| (name, ty))
                // 字段按行分隔、无逗号；连续空行也容忍（注释行经 preprocess
                // 剥成空白后仍产生 EndLine，单 EndLine 分隔会把「字段间注释」
                // 打成语法错误）。
                .many0_sep(kw(EndLine).many1()),
        )
            .map(|(_, v)| v)),
    )
        .map(|(_, name, params, fields)| Decl::Enum {
            name: name.clone(),
            params,
            cases: vec![(
                name.map(|x| SmolStr::new(format!("{x}.mk"))),
                fields.into_iter().map(|(n, ty)| (n, ty, Icit::Expl)).collect(),
                None,
            )],
        })
        .parse(input, state)
}

/// `[p]` 隐式 binder 组（可缺省）：trait/impl 头部参数用。
fn p_pi_impl_binder_option<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState,
) -> IResult<'a, 'b, Vec<(Span<SmolStr>, Raw, Icit)>> {
    p_pi_impl_binder
        .option()
        .map(|x| x.unwrap_or_default())
        .parse(input, state)
}

/// impl 体里的一项：方法定义、关联类型赋值（特性 #12 `type Elem = X`）
/// 或静态方法（特性 #14 `static def …`）。
enum ImplItem {
    Method(Decl),
    Assoc(Span<SmolStr>, Option<Raw>),
    Static(Decl),
}

/// trait 体里的一项：方法（签名 + 可选默认体，特性 #11）或关联类型声明（特性 #12）。
enum TraitItem {
    Method(Span<SmolStr>, Vec<(Span<SmolStr>, Raw, Icit)>, Raw, Option<Raw>),
    Assoc(Span<SmolStr>, Option<Raw>),
}

/// trait 声明：`trait Name[params] { def m(x: A): B  ... }`（方法只有签名）。
fn p_trait_def<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Decl> {
    // 方法签名 + 可选默认体（`def m(x: A): B = body`；特性 #11）
    let p_def_declare = (
        kw(DefKeyword),
        // 方法名允许运算符（prelude 的 `trait Add { def +(that: T): O }` 依赖这条）；
        // `:=` 是专属 token（`AssignEq`），见 hdl-types 的 `trait Data`。
        smolstr(Ident)
            .or(smolstr(Op))
            .or(kw(AssignEq).map(|s| s.map(|_| SmolStr::new(":=")))),
        p_pi_binder
            .many0()
            .map(|x| x.into_iter().flatten().collect::<Vec<_>>()),
        (kw(T![:]), p_raw).map(|(_, x)| x),
        // **trait 方法签名也允许 where 子句**（与 def 同款脱糖）：
        // `def :=[T](that: T): Unit where T: Into[Self]`（hdl-types 的 `trait Data`）。
        ops::p_where_clause.option(),
        // **默认体**：与 def 体同款（`p_def_body`）——容许 `=` 后换行、`let…;` 语句链、
        // `{ … }` 块。`p_raw` 只认单表达式，hdl-types 的 `def <>（that） = <换行> let…`
        // 因此会失败。
        (kw(T![=]), kw(EndLine).many0(), ops::p_def_body)
            .map(|(_, _, x)| x)
            .option(),
    )
        .map(|(_, name, mut params, ret, where_clause, body)| {
            if let Some(items) = where_clause {
                where_to_params(&mut params, items);
            }
            TraitItem::Method(name, params, ret, body)
        });
    // 关联类型声明（特性 #12）：`type Elem` / `type Elem = 默认`。
    // L12 没有 type 关键字（它是 Ident 文本），按文本识别。
    let p_assoc_declare = (
        smolstr(Ident),
        smolstr(Ident),
        (kw(T![=]), p_raw).map(|(_, x)| x).option(),
    )
        .map(|(kw, name, default)| {
            let _ = kw;
            TraitItem::Assoc(name, default)
        });
    let p_item = p_def_declare.or(p_assoc_declare);
    (
        kw(TraitKeyword),
        smolstr(Ident),
        // supertrait（特性 #13）：`trait Sub: Base + Other [params] { … }`
        (kw(T![:]), smolstr(Ident).many0_sep(ops::op_kw("+")))
            .option()
            .map(|x| x.map(|(_, v)| v).unwrap_or_default()),
        p_pi_impl_binder_option,
        brace((
        kw(EndLine).many0(),
        p_item.many0_sep((kw(Semi).or(kw(EndLine)).many1())),
    )
        .map(|(_, v)| v)),
    )
        .map(|(_, name, supertraits, mut params, items)| {
            let mut methods = Vec::new();
            let mut assoc_defaults = Vec::new();
            for item in items {
                match item {
                    TraitItem::Method(n, p, r, b) => methods.push((n, p, r, b)),
                    TraitItem::Assoc(span, default) => {
                        // 脱糖成尾部隐式参数 [Elem : outParam (Type 0)]（特性 #12）
                        let out_param = Raw::App(
                            Box::new(Raw::Var(span.clone().map(|_| SmolStr::new("outParam")))),
                            Box::new(Raw::U(0)),
                            Either::Icit(Icit::Expl),
                        );
                        params.push((span.clone(), out_param, Icit::Impl));
                        assoc_defaults.push((span.data.clone(), default));
                    }
                }
            }
            Decl::TraitDecl {
                name,
                supertraits,
                assoc_defaults,
                params,
                methods,
            }
        })
        .parse(input, state)
}

/// impl 声明：`impl Trait for T { ... }`（need_create=false）或
/// inherent `impl T { ... }`（need_create=true，先补建同名合成 trait）。
/// class 体里的一项（缺口特性 #5）。
fn p_class_item<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, ClassItem> {
    // 字段：`let x [: T] = v`
    let field = (
        kw(LetKeyword),
        // 字段 binder 允许 `_`（丢弃结果的语句字段）：HDL 的 `module` 宏展开成
        // `class … { let _ = change_mutable_default(…); let a : UInt[w] = …; … }`。
        // 把 `_` 留给 stmt 分支的话，`p_raw` 会把它当 **let 表达式**、把后面所有项
        // 都吞进 let 的 body，class 体随之报废（`examples/hdl/*` 全部卡在这里）。
        smolstr(Ident).or_far(kw(Hole).map(|s| s.map(|_| SmolStr::new("_")))),
        (kw(T![:]), p_raw).map(|(_, x)| x).option(),
        kw(T![=]),
        p_raw,
    )
        .map(|(_, name, ty, _, value)| ClassItem::Field(name, ty, value));
    // 类体语句（缺口特性 #5c）：**走 `p_raw`**（含宏分支）——HDL 的 `module` 宏展开成
    // `class … { input a = UInt[w] … }`，其中 `input`/`output` 是**类体级宏**：
    // 用 `ops::p_expr`（无宏分支）只能吃下 `input a`，剩下的 `= UInt[w]` 会让项分隔符失败，
    // 整个 class（进而整个 module 展开）报废。`:=` 已由 `p_raw` 的中缀分支处理。
    let stmt = p_raw.map(ClassItem::Stmt);
    // `static def …`（不挂 this）或普通方法
    let stat = (smolstr(Ident), p_def).map(|(kw, d)| {
        let _ = kw;
        ClassItem::Method(d, true)
    });
    let method = p_def.map(|d| ClassItem::Method(d, false));
    field.or(method).or(stat).or(stmt).parse(input, state)
}

/// `class Name[params] { 字段/方法 … }`（缺口特性 #5；不带 trait 头）。
fn p_class<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Decl> {
    (
        kw(ClassKeyword),
        smolstr(Ident),
        p_pi_impl_binder_option,
        // 头部 `impl Trait[T], Trait2`（缺口特性 #5b）
        (kw(ImplKeyword),
            (smolstr(Ident), square(p_raw.many0_sep(kw(T![,]))).option().map(|x| x.unwrap_or_default()))
                .many0_sep(kw(T![,])))
            .option()
            .map(|x| x.map(|(_, v)| v).unwrap_or_default()),
        // 项之间允许连续空行（注释行被剥离后仍产生 EndLine）
        brace((
        kw(EndLine).many0(),
        p_class_item.many0_sep((kw(Semi).or(kw(EndLine)).many1())),
    )
        .map(|(_, v)| v)),
    )
        .map(|(_, name, params, traits, items)| Decl::Class {
            name,
            params,
            traits,
            items,
        })
        .parse(input, state)
}
fn p_impl_item<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, ImplItem> {
    // `type Elem = X`：L12 没有 type 关键字（Ident 文本），按文本识别
    let assoc = (
        smolstr(Ident),
        smolstr(Ident),
        (kw(T![=]), p_raw).map(|(_, x)| x).option(),
    )
        .map(|(kw, name, value)| {
            let _ = kw;
            ImplItem::Assoc(name, value)
        });
    // `static def …`（特性 #14）：L12 没有 static 关键字（Ident 文本），按文本识别
    let stat = (
        smolstr(Ident),
        p_def,
    )
        .map(|(kw, d)| {
            let _ = kw;
            ImplItem::Static(d)
        });
    p_def.map(ImplItem::Method).or(assoc).or(stat).parse(input, state)
}
fn p_impl<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Decl> {
    let for_form = (
        kw(ImplKeyword),
        p_pi_impl_binder_option,
        smolstr(Ident),
        square_cut(p_raw.many0_sep(kw(T![,])))
            .option()
            .map(|x| x.and_then(|r| r.ok()).unwrap_or_default()),
        kw(ForKeyword),
        p_raw,
        brace((
        kw(EndLine).many0(),
        p_impl_item.many0_sep((kw(Semi).or(kw(EndLine)).many1())),
    )
        .map(|(_, v)| v)),
    )
        .map(|(_, params, trait_name, trait_params, _, name, items)| {
            let mut methods = Vec::new();
            let mut assoc = Vec::new();
            let mut statics = Vec::new();
            for item in items {
                match item {
                    ImplItem::Method(d) => methods.push(d),
                    ImplItem::Assoc(n, v) => assoc.push((n, v)),
                    ImplItem::Static(d) => statics.push(d),
                }
            }
            Decl::ImplDecl {
                name,
                params,
                trait_name,
                trait_params,
                methods,
                assoc,
                statics,
                from_class: false,
                need_create: false,
            }
        });
    let inherent = (
        kw(ImplKeyword),
        p_pi_impl_binder_option,
        p_raw,
        brace((
        kw(EndLine).many0(),
        p_impl_item.many0_sep((kw(Semi).or(kw(EndLine)).many1())),
    )
        .map(|(_, v)| v)),
    )
        .map(|(kw, params, name, items)| {
            let mut methods = Vec::new();
            let mut assoc = Vec::new();
            let mut statics = Vec::new();
            for item in items {
                match item {
                    ImplItem::Method(d) => methods.push(d),
                    ImplItem::Assoc(n, v) => assoc.push((n, v)),
                    ImplItem::Static(d) => statics.push(d),
                }
            }
            let synth = match &name {
                Raw::Var(n) => format!("$inherent${}", n.data),
                _ => "$inherent".to_string(),
            };
            Decl::ImplDecl {
                name,
                trait_params: params
                    .iter()
                    .map(|x| Raw::Var(x.0.clone()))
                    .collect(),
                params,
                trait_name: kw.map(|_| SmolStr::new(&synth)),
                methods,
                assoc,
                statics,
                from_class: false,
                need_create: true,
            }
        });
    for_form.or(inherent).parse(input, state)
}

// 在 mod.rs 中添加这些函数
/// Token index where the paren depth first returns to zero, counting from the
/// start of `input`. For `input[0] == '('` this is the matching `)`. The
/// macro-definition parser needs this to find where a matcher pattern (or a
/// `$(...)* ` group body) ends when the pattern itself contains literal
/// `(` `)` tokens — the Verilog-compat arms (`always @ ( posedge $clk )`,
/// `module top ( input a )`) are the first users.
fn paren_close_index(input: &[TokenNode]) -> Option<usize> {
    let mut depth = 0usize;
    for (i, t) in input.iter().enumerate() {
        match t.data.1 {
            TokenKind::LParen => depth += 1,
            TokenKind::RParen => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn err_expect(input: &[TokenNode], kind: TokenKind) -> IError {
    IError {
        msg: input
            .first()
            .map(|x| x.map(|_| ErrMsg::Base(BaseMsg::Expect(kind))))
            .unwrap_or_else(|| empty_span(ErrMsg::Base(BaseMsg::Expect(kind)))),
    }
}

/// `$( matcher-sequence ) op` — balanced-paren aware: the sequence ends at
/// the RParen matching the group's LParen, so the sequence may itself contain
/// literal `(` `)` tokens.
fn p_macro_group_matcher<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, MacroMatcher> {
    (kw_is(Op, "$"), kw(LParen)).parse(input, state)?;
    let close = paren_close_index(input).ok_or_else(|| err_expect(input, TokenKind::RParen))?;
    // input[0] is `$`, input[1] is the group's `(` — content starts at 2.
    let inner = &input[2..close];
    // Trim surrounding EndLine tokens (a pattern may wrap lines).
    let start = inner.iter().position(|t| t.data.1 != TokenKind::EndLine).unwrap_or(inner.len());
    let end = inner[start..].iter().rposition(|t| t.data.1 != TokenKind::EndLine).map(|p| start + p + 1).unwrap_or(start);
    let (rest, matchers) = p_macro_matcher_sequence.parse(&inner[start..end], state)?;
    if !rest.is_empty() {
        return Err(err_expect(rest, TokenKind::RParen));
    }
    let (after, (_, s)) = (kw(RParen), string_is(Op, "*").or(string_is(Op, "+")).or(string_is(Op, "?")))
        .parse(&input[close..], state)?;
    let seq: Box<MacroMatcher> = MacroMatcher::Sequence(matchers).into();
    let m = if s.data == "*" {
        MacroMatcher::Many0(seq)
    } else if s.data == "+" {
        MacroMatcher::Many1(seq)
    } else {
        MacroMatcher::Optional(seq)
    };
    Ok((after, m))
}

fn parse_fragment_kind<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState
) -> IResult<'a, 'b, MacroFragment> {
    smolstr(Ident).parse(input, state).map(|(input, span)| {
        let fragment = match span.data.as_str() {
            "ident" => MacroFragment::Ident,
            "raw" => MacroFragment::Raw,
            "params" => MacroFragment::Param,
            "stmt" => MacroFragment::Stmt,
            "tt" => MacroFragment::Tt,
            _ => {
                MacroFragment::Name(span)
            }
        };
        (input, fragment)
    })
}

fn p_macro_matcher_single<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState
) -> IResult<'a, 'b, MacroMatcher> {
    // 尝试解析 $name:fragment
    let metavar_parser = (
        smolstr(MacroIdent),
        kw(Colon),
        parse_fragment_kind
    ).map(|(name, _, fragment)| {
        MacroMatcher::Metavar { name, fragment }
    });
    
    // 尝试解析分组 $(...)* / $(...)+ / $(...)? — balanced-paren aware
    // (p_macro_group_matcher)，序列内可含字面 ( ) token。

    // 尝试解析普通 token
    let token_parser = smolstr(Ident)
        .map(|span| {
            MacroMatcher::Token(Ident, span)
        })
        .or(smolstr(Op).map(|span| {
            MacroMatcher::Token(Op, span)
        }))
        .or(smolstr(Num).map(|span| {
            MacroMatcher::Token(Num, span)
        }))
        .or(smolstr(LSquare).map(|span| {
            MacroMatcher::Token(LSquare, span)
        }))
        .or(smolstr(RSquare).map(|span| {
            MacroMatcher::Token(RSquare, span)
        }))
        .or(smolstr(LCurly).map(|span| {
            MacroMatcher::Token(LCurly, span)
        }))
        .or(smolstr(RCurly).map(|span| {
            MacroMatcher::Token(RCurly, span)
        }))
        .or(smolstr(LetKeyword).map(|span| MacroMatcher::Token(LetKeyword, span)))
        .or(smolstr(ForKeyword).map(|span| MacroMatcher::Token(ForKeyword, span)))
        .or(smolstr(Eq).map(|span| MacroMatcher::Token(Eq, span)))
        .or(smolstr(Dot).map(|span| MacroMatcher::Token(Dot, span)))
        .or(smolstr(Hole).map(|span| MacroMatcher::Token(Hole, span)))
        .or(smolstr(Colon).map(|span| MacroMatcher::Token(Colon, span)))
        // Verilog-compat layer: patterns for `module (...)`, `always @(...)`,
        // `q <= d ;`, `.a(x), .b(y)` need these as literal tokens. The
        // matcher itself (MacroMatcher::Token) has always been generic over
        // (kind, text); only the pattern-side parser was limited. Additive —
        // existing macro patterns never contain these tokens.
        .or(smolstr(LParen).map(|span| MacroMatcher::Token(LParen, span)))
        .or(smolstr(RParen).map(|span| MacroMatcher::Token(RParen, span)))
        .or(smolstr(Semi).map(|span| MacroMatcher::Token(Semi, span)))
        .or(smolstr(Comma).map(|span| MacroMatcher::Token(Comma, span)))
        .or(smolstr(CaseKeyword).map(|span| MacroMatcher::Token(CaseKeyword, span)))
        // `by`（calc 链的步骤分隔符）也必须是可匹配的字面 token
        .or(smolstr(ByKeyword).map(|span| MacroMatcher::Token(ByKeyword, span)))
        .or(smolstr(MatchKeyword).map(|span| MacroMatcher::Token(MatchKeyword, span)));
    
    metavar_parser
        .or(p_macro_group_matcher)
        .or(token_parser)
        .parse(input, state)
}

fn p_macro_matcher_sequence<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState
) -> IResult<'a, 'b, Vec<MacroMatcher>> {
    p_macro_matcher_single.many0().parse(input, state)
}

fn p_macro_matcher<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState
) -> IResult<'a, 'b, MacroMatcher> {
    p_macro_matcher_sequence.map(|matchers| {
        if matchers.len() == 1 {
            matchers.into_iter().next().unwrap()
        } else {
            MacroMatcher::Sequence(matchers)
        }
    })
    .parse(input, state)
}

/// `( matcher-sequence )` for one macro arm — balanced-paren aware so the
/// sequence may contain literal `(` `)` tokens (Verilog-compat patterns).
fn p_macro_matcher_paren<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, MacroMatcher> {
    kw(LParen).parse(input, state)?;
    let close = paren_close_index(input).ok_or_else(|| err_expect(input, TokenKind::RParen))?;
    let inner = &input[1..close];
    // Trim surrounding EndLine tokens (the old `paren` wrapper allowed one
    // optional EndLine on each side; trimming all is a superset).
    let start = inner.iter().position(|t| t.data.1 != TokenKind::EndLine).unwrap_or(inner.len());
    let end = inner[start..].iter().rposition(|t| t.data.1 != TokenKind::EndLine).map(|p| start + p + 1).unwrap_or(start);
    let (rest, m) = p_macro_matcher.parse(&inner[start..end], state)?;
    if !rest.is_empty() {
        return Err(err_expect(rest, TokenKind::RParen));
    }
    Ok((&input[close + 1..], m))
}

fn p_macro_transcriber_single<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState
) -> IResult<'a, 'b, MacroTranscriber> {
    match (kw(LCurly), kw(EndLine).option()).parse(input, state) {
        Ok((input, _)) => {
            let mut lvl = 1;
            let mut input = input;
            let mut i_back = input;
            let mut ret = vec![];
            let mut need_remove_endline = 0;
            loop {
                if let Ok((i, (endline, _))) = (kw(EndLine).option(), kw(RCurly)).parse(input, state) {
                    lvl -= 1;
                    input = i;
                    if lvl == 0 {
                        if endline.is_some() {
                            need_remove_endline = 1;
                        }
                        break;
                    }
                } else if let Ok((i, _)) = kw(LCurly).parse(input, state) {
                    lvl += 1;
                    input = i;
                } else if input.is_empty() || (kw(RParen), kw_is(Op, "*")).parse(input, state).is_ok() || (kw(RParen), kw_is(Op, "+")).parse(input, state).is_ok() || (kw(RParen), kw_is(Op, "?")).parse(input, state).is_ok() {
                    break;
                } else if let Ok((i, _)) = (kw_is(Op, "$"), kw(LParen)).parse(input, state) {
                    let len = i_back.len() - input.len();
                    let owned: Vec<OwnedToken> = i_back[..len].iter().map(|tok| Span {
                        data: (tok.data.0.to_owned(), tok.data.1),
                        start_offset: tok.start_offset,
                        end_offset: tok.end_offset,
                        path_id: tok.path_id,
                    }).collect();
                    ret.push(MacroTranscriber::Basic(owned));
                    let (i, o) = p_macro_transcriber_single.parse(i, state)?;
                    ret.push(MacroTranscriber::Group(o.into()));
                    let (i, _) = (kw(RParen), kw_is(Op, "*")).or((kw(RParen), kw_is(Op, "+"))).or((kw(RParen), kw_is(Op, "?"))).parse(i, state)?;// op: * + ?
                    i_back = i;
                    input = i;
                } else {
                    input = input.get(1..).unwrap();
                }
            }
            let len = i_back.len() - input.len() - 1 - need_remove_endline;
            let owned: Vec<OwnedToken> = i_back[..len].iter().map(|tok| Span {
                data: (tok.data.0.to_owned(), tok.data.1),
                start_offset: tok.start_offset,
                end_offset: tok.end_offset,
                path_id: tok.path_id,
            }).collect();
            ret.push(MacroTranscriber::Basic(owned));
            Ok((input, MacroTranscriber::Sequence(ret)))
        },
        Err(_) => {
            // No leading '{' - parse as flat token sequence with possible $(...) groups
            let mut input = input;
            let mut i_back = input;
            let mut ret = vec![];
            while !input.is_empty()
                && (kw(RParen), kw_is(Op, "*")).parse(input, state).is_err()
                && (kw(RParen), kw_is(Op, "+")).parse(input, state).is_err()
                && (kw(RParen), kw_is(Op, "?")).parse(input, state).is_err()
                && (kw(EndLine).option(), kw(RCurly)).parse(input, state).is_err()
            {
                if let Ok((i, _)) = (kw_is(Op, "$"), kw(LParen)).parse(input, state) {
                    let len = i_back.len() - input.len();
                    let owned: Vec<OwnedToken> = i_back[..len].iter().map(|tok| Span {
                        data: (tok.data.0.to_owned(), tok.data.1),
                        start_offset: tok.start_offset,
                        end_offset: tok.end_offset,
                        path_id: tok.path_id,
                    }).collect();
                    ret.push(MacroTranscriber::Basic(owned));
                    let (i, o) = p_macro_transcriber_single.parse(i, state)?;
                    ret.push(MacroTranscriber::Group(o.into()));
                    let (i, _) = (kw(RParen), kw_is(Op, "*")).or((kw(RParen), kw_is(Op, "+"))).or((kw(RParen), kw_is(Op, "?"))).parse(i, state)?;
                    i_back = i;
                    input = i;
                } else {
                    input = input.get(1..).unwrap();
                }
            }
            let len = i_back.len() - input.len();
            let owned: Vec<OwnedToken> = i_back[..len].iter().map(|tok| Span {
                data: (tok.data.0.to_owned(), tok.data.1),
                start_offset: tok.start_offset,
                end_offset: tok.end_offset,
                path_id: tok.path_id,
            }).collect();
            ret.push(MacroTranscriber::Basic(owned));
            Ok((input, MacroTranscriber::Sequence(ret)))
        },
    }
}

/// Parse optional #[macro_export] attribute before macro_rules.
/// Returns true if the attribute was present.
fn p_macro_export_attr<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, bool> {
    let attr = (kw_is(Op, "#"), kw(LSquare), string_is(Ident, "macro_export"), kw(RSquare), kw(EndLine).many0())
        .map(|_| true)
        .option()
        .map(|x| x.unwrap_or(false));
    attr.parse(input, state)
}

// macro_rule <ident>($<ident>: raw|ident|..) {..}
fn p_macro_def<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, ()> {
    let (input, is_exported) = p_macro_export_attr(input, state)?;
    match Cut((
        kw(MacroKeyword),
        smolstr(Ident),  // 宏名称
        brace(
            // 解析多条规则: (matcher => transcriber);
            Cut((
                p_macro_matcher_paren,  // 匹配器在平衡括号 (...) 中
                kw(T![=>]),
                p_macro_transcriber_single,  // 转写器在 (...) 中
            )).map(|(matcher, _, transcriber)| MacroRule {
                matcher,
                transcriber: transcriber.unwrap_or(MacroTranscriber::Sequence(vec![])),
                def_start_offset: None,
                def_end_offset: None,
                def_path_id: None,
            })
            .many1_sep((kw(T![;]), kw(EndLine).many0()))  // 规则用 ; 分隔（后随空行/注释行也容忍）
        ),
    ))
    .parse(input, state) {
        Ok((input, (_, name, rules))) => {
            if let Some(name) = name {
                // Store exported status in the macro name's span metadata.
                // We use a sentinel prefix to mark exported macros.
                if is_exported {
                    Rc::make_mut(&mut state.1).insert(format!("__exported__{}", name.data), Rc::new(Vec::new()));
                }
                // Stamp the definition span (the `macro_rules <name>` name
                // token) onto every rule so use sites can resolve
                // goto-definition back to this declaration.
                let rules: Vec<MacroRule> = rules
                    .unwrap_or_default()
                    .into_iter()
                    .map(|rule| MacroRule {
                        def_start_offset: Some(name.start_offset),
                        def_end_offset: Some(name.end_offset),
                        def_path_id: Some(name.path_id),
                        ..rule
                    })
                    .collect();
                Rc::make_mut(&mut state.1).insert(name.data.to_string(), Rc::new(rules));
            }
            Ok((input, ()))
        },
        Err(e) => Err(e),
    }
}

fn p_decl<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Decl> {
    if let Some(macro_decl) = input.first().and_then(|x| state.1.get(x.data.0).cloned()) {
        let is_cut = macro_decl.len() == 1;
        for m in macro_decl.iter() {
            let (i, t) = if is_cut {
                match m.matcher.to_parser().parse(input.get(1..).unwrap(), state) {
                    Ok(x) => x,
                    Err(e) => {
                        state.0.push(e);
                        return Ok((input.get(1..).unwrap_or(&[]), Decl::Println(Raw::Hole(empty_span(())))))
                    }
                }
            } else {
                match m.matcher.to_parser().parse(input.get(1..).unwrap(), state) {
                    Ok(x) => x,
                    Err(_) => continue,
                }
            };
            let i = if matches!(i.first().map(|x| x.data.1), Some(EndLine)) || i.is_empty() {
                i
            } else if input.len() != i.len() {
                input.get(input.len() - i.len() - 1 ..).unwrap()
            } else {
                i
            };
            let t_owned = m.transcriber.replace(t)?;
            // Record macro expansion info
            {
                let consumed = input.len() - i.len();
                let start = input[0].start_offset;
                let end = if consumed > 0 { input[consumed - 1].end_offset } else { input[0].end_offset };
                state.2.push(MacroExpansionInfo {
                    name: input[0].data.0.to_string(),
                    start_offset: start,
                    end_offset: end,
                    expanded_text: owned_tokens_to_string(&t_owned),
                    name_token_is_macro: true,
                    def_start_offset: m.def_start_offset,
                    def_end_offset: m.def_end_offset,
                    def_path_id: m.def_path_id,
                });
            }
            let t_borrowed: Vec<_> = t_owned.iter().map(|tok| Span {
                data: (tok.data.0.as_str(), tok.data.1),
                start_offset: tok.start_offset,
                end_offset: tok.end_offset,
                path_id: tok.path_id,
            }).collect();
            let _guard = match MacroDepthGuard::enter() {
                Some(g) => g,
                // 展开深度超限：停止递归，推 IError 后退化（is_cut → Hole，
                // 否则试下一条规则），与本函数现有 Err 分支同款。
                None => {
                    state.0.push(macro_depth_error(input));
                    if is_cut {
                        return Ok((i, Decl::Println(Raw::Hole(empty_span(())))))
                    } else {
                        continue;
                    }
                }
            };
            let mut temp_state = (vec![], state.1.clone(), vec![]);
            let ret = match p_decl(&t_borrowed, &mut temp_state) {
                Ok(r) => r,
                Err(e) => {
                    state.0.extend(temp_state.0);
                    state.2.extend(temp_state.2);
                    state.0.push(e);
                    if is_cut {
                        return Ok((i, Decl::Println(Raw::Hole(empty_span(())))))
                    } else {
                        continue;
                    }
                }
            };
            state.0.extend(temp_state.0);
            state.2.extend(temp_state.2);
            if !ret.0.is_empty() {
                let only_endlines = ret.0.iter().all(|t| t.data.1 == TokenKind::EndLine);
                if only_endlines {
                    return Ok((i, ret.1))
                }
                state.0.push(IError { msg: ret.0.first().unwrap().map(|_| ErrMsg::Base(BaseMsg::Expect(TokenKind::EndLine))) })
            } else {
                return Ok((i, ret.1))
            }
        }
    }
    p_decl_plain(input, state)
}

/// 顶层：macro_rules 声明在解析期登记（不产出 Decl），其余走 p_decl。
fn p_top<'a: 'b, 'b>(
    input: &'b [TokenNode<'a>],
    state: &mut MacroState,
) -> IResult<'a, 'b, Option<Decl>> {
    // **声明级宏调用**（L13 `p_decl` 的同款分支）：当首个 token 是已注册宏名时，
    // 用规则表匹配、拼接展开，再把展开后的 token 流**按声明重解析**。
    //
    // 必要性：HDL 的 `module foo[w: Nat] { … }`（以及 `class`/`when` 等）是
    // **声明级**宏——它们的展开结果是一串声明（module 块 → enum + def…）。
    // 本层原来只在 `p_raw`（表达式级）里展开宏，声明位置遇到 `module` 就直接
    // leftover（`examples/hdl/*` 全部卡在这里）。
    if let Some(rules) = input.first().and_then(|x| state.1.get(x.data.0).cloned()) {
        let is_cut = rules.len() == 1;
        for rule in rules.iter() {
            let after = input.get(1..).unwrap_or(&[]);
            // 匹配器消耗的位置 = 一次「宏调用」的结束点；返回它而不是 `after`，
            // 否则调用体（`basicDecls[w: Nat] { … }`）会被当成 leftover 再解析一遍。
            let mr = rule.matcher.to_parser().parse(after, state);
            if let Err(e) = &mr {
                if *DECL_MACRO_DBG_ON {
                    eprintln!("[decl-macro] {} rule err {:?}", input[0].data.0, e.msg);
                }
            }
            let (matcher_rest, caps) = match mr {
                Ok((r, c)) => {
                    // 回退一个 token 以保留分隔符（L13 `p_decl` 的同款处理）：
                    // 宏调用常常正好吃掉尾随换行，导致声明列表的 `EndLine.many1()`
                    // 分隔符匹配不到，下一条声明变成 leftover（`println` 即此）。
                    let rest_pos = if matches!(r.first().map(|x| x.data.1), Some(EndLine)) || r.is_empty() {
                        r
                    } else if input.len() != r.len() {
                        input.get(input.len() - r.len() - 1..).unwrap_or(r)
                    } else {
                        r
                    };
                    (rest_pos, c)
                }
                Err(e) => {
                    if is_cut {
                        state.0.push(e);
                        return Ok((after, None));
                    }
                    continue;
                }
            };
            // 拼接展开（与 L13 `p_decl` 同款：先产出 owned token，再在同一作用域里借出）
            let t_owned = match rule.transcriber.replace(
                caps.into_iter()
                    .map(|(n, v)| (n.to_string(), v))
                    .collect::<Vec<_>>(),
            ) {
                Ok(t) => t,
                Err(e) => {
                    if is_cut {
                        state.0.push(e);
                        return Ok((after, None));
                    }
                    continue;
                }
            };
            if let Some(dir) = DUMP_DECL_MACROS_DIR.as_deref() {
                let path = format!(
                    "{}/expansion_{}.txt",
                    dir.to_string_lossy(),
                    owned_tokens_to_string(&t_owned).len()
                );
                let _ = std::fs::write(&path, owned_tokens_to_string(&t_owned));
                eprintln!("[decl-macro] {} 展开写入 {path}", input[0].data.0);
            }
            let t_borrowed: Vec<TokenNode> = t_owned
                .iter()
                .map(|tok| Span {
                    data: (tok.data.0.as_str(), tok.data.1),
                    start_offset: tok.start_offset,
                    end_offset: tok.end_offset,
                    path_id: tok.path_id,
                })
                .collect();
            let _guard = match MacroDepthGuard::enter() {
                Some(g) => g,
                None => {
                    state.0.push(macro_depth_error(input));
                    if is_cut {
                        return Ok((matcher_rest, None));
                    }
                    continue;
                }
            };
            let mut temp_state: MacroState = (vec![], std::rc::Rc::clone(&state.1), vec![]);
            let ret = match p_top(&t_borrowed, &mut temp_state) {
                Ok(r) => r,
                Err(e) => {
                    state.0.extend(temp_state.0);
                    if is_cut {
                        state.0.push(e);
                        return Ok((matcher_rest, None));
                    }
                    continue;
                }
            };
            state.0.extend(temp_state.0);
            return Ok((matcher_rest, ret.1));
        }
    }
    p_macro_def
        .map(|_| None::<Decl>)
        .or(p_decl.map(Some))
        .parse(input, state)
}

/// 声明级属性 `#[derive(A, B)]`（缺口特性 #10）。
///
/// 语法：`#` `[` Ident(`derive`) `(` Ident ( `,` Ident )* `)` `]`，后接一条声明。
/// L12 的 lexer 里 `#` 是 `Op("#")`、`[`/`]` 是独立 token，`derive` 是 Ident 文本。
fn p_derive_attr<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Vec<Span<SmolStr>>> {
    let Some(t) = input.first() else {
        return Err(IError { msg: empty_span(ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) });
    };
    if t.data.1 != Op || t.data.0 != "#" {
        return Err(IError { msg: t.clone().map(|_| ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) });
    }
    let rest = &input[1..];
    let Some(b) = rest.first() else {
        return Err(IError { msg: empty_span(ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) });
    };
    if b.data.1 != LSquare {
        return Err(IError { msg: b.clone().map(|_| ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) });
    }
    let rest = &rest[1..];
    let Some(name) = rest.first() else {
        return Err(IError { msg: empty_span(ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) });
    };
    if name.data.1 != Ident || name.data.0 != "derive" {
        return Err(IError { msg: name.clone().map(|_| ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) });
    }
    let rest = &rest[1..];
    let Some(p) = rest.first() else {
        return Err(IError { msg: empty_span(ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) });
    };
    if p.data.1 != LParen {
        return Err(IError { msg: p.clone().map(|_| ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) });
    }
    let mut input = &rest[1..];
    let mut traits: Vec<Span<SmolStr>> = Vec::new();
    loop {
        let Some(t) = input.first() else {
            return Err(IError { msg: empty_span(ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) });
        };
        if t.data.1 == RParen {
            input = &input[1..];
            break;
        }
        if t.data.1 != Ident {
            return Err(IError { msg: t.clone().map(|_| ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) });
        }
        traits.push(t.clone().map(|(x, _)| SmolStr::new(x)));
        input = &input[1..];
        match input.first().map(|t| t.data.1) {
            Some(Comma) => input = &input[1..],
            Some(RParen) => continue,
            _ => return Err(IError { msg: empty_span(ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) }),
        }
    }
    let Some(rs) = input.first() else {
        return Err(IError { msg: empty_span(ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) });
    };
    if rs.data.1 != RSquare {
        return Err(IError { msg: rs.clone().map(|_| ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))) });
    }
    Ok((&input[1..], traits))
}
fn p_decl_plain<'a: 'b, 'b>(input: &'b [TokenNode<'a>], state: &mut MacroState) -> IResult<'a, 'b, Decl> {
    // 错误原样透传：外层按契约折叠为整体 `parse error`（Custom 文案不外泄）。
    // `or_far`（而非 `or`）保留最远失败分支的错误位置——否则 `p_enum` 在
    // `def` 首 token 的期望错误会覆盖 `p_def` 在真正失败 token（如 `)`）处
    // 的错误（review R6）。
    // 属性前缀（缺口特性 #10）：`#[derive(...)] <decl>`
    if let Ok((rest, traits)) = p_derive_attr(input, state) {
        // 属性自成一行：吃掉它与声明之间的换行再递归解析被标注的声明
        let mut rest = rest;
        while rest.first().map(|t| t.data.1) == Some(EndLine) {
            rest = &rest[1..];
        }
        let (rest, inner) = p_decl_plain(rest, state)?;
        return Ok((rest, Decl::Derive {
            traits,
            decl: Box::new(inner),
        }));
    }
    p_def
        .or_far(p_print)
        .or_far(p_enum)
        .or_far(p_struct)
        .or_far(p_trait_def)
        .or_far(p_class)
        .or_far(p_impl)
        .parse(input, state)
}

/// `#[trusted]` 属性（四个 token：`#` `[` `trusted` `]`）；只由 L13a 的
/// `preprocess` 从行首 `//#[trusted]` 注释转换成此 token 序列（保持字节偏移），
/// L13 参考版把原行当注释忽略。
fn p_trusted_attr<'a: 'b, 'b>(input: &'b [TokenNode<'a>]) -> IResult<'a, 'b, ()> {
    let fail = |t: Option<&TokenNode<'a>>| IError {
        msg: t
            .map(|t| t.clone().map(|_| ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident))))
            .unwrap_or_else(|| empty_span(ErrMsg::Base(BaseMsg::Expect(TokenKind::Ident)))),
    };
    let t0 = input.first().ok_or_else(|| fail(None))?;
    if t0.data.1 != Op || t0.data.0 != "#" {
        return Err(fail(Some(t0)));
    }
    let t1 = input.get(1).ok_or_else(|| fail(None))?;
    if t1.data.1 != LSquare {
        return Err(fail(Some(t1)));
    }
    let t2 = input.get(2).ok_or_else(|| fail(None))?;
    if t2.data.1 != Ident || t2.data.0 != "trusted" {
        return Err(fail(Some(t2)));
    }
    let t3 = input.get(3).ok_or_else(|| fail(None))?;
    if t3.data.1 != RSquare {
        return Err(fail(Some(t3)));
    }
    Ok((&input[4..], ()))
}

#[test]
fn test_ok() {
    let input = r#"
enum Nat {
    zero
    succ(x: Nat)
}

def two = succ succ zero

def add(x: Nat, y: Nat): Nat =
    match x {
        case zero => y
        case succ(n) => succ add n y
    }

println add two two
"#;
    let decls = parser(input, 0).unwrap();
    assert!(!decls.is_empty());
}

#[test]
fn test_leftover_located() {
    // `;` 结尾 / 垃圾 token 报错带定位（同 l12 blackbox 契约）。
    let input = "enum Nat {\n    zero\n}\nprintln zero;\n";
    let err = parser(input, 0).unwrap_err();
    assert!(err.contains("parse error"), "err: {err}");
    assert!(err.contains("`;`"), "err should locate the token: {err}");
}

#[test]
fn test_whole_file_fail() {
    // 坏 decl 折叠为整体 `parse error`（契约被 blackbox 钉死）。
    //
    // 输入不能再用 `enum Void {\n}`：**零构造子枚举是合法语法**（真实 prelude 的
    // `enum Void {}` 就是不可居留类型）。这里换成真正非法的输入——缺右花括号。
    let input = "enum Void {\n    zero\n";
    assert_eq!(parser(input, 0).unwrap_err(), "parse error");
}
