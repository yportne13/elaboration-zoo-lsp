//! L12 自带的 **core prelude 装载器**（不依赖 L13：直接喂给 L12 自己的 parser/elaborator）。
//!
//! 为什么需要它：L12 的 parser 每次解析都从空宏表开始，前一个文件定义的宏对后一个
//! 文件不可见——而 core prelude 的 `calc` 等宏正是后续文件依赖的东西。`parser_with_macros`
//! 补上了这条（见其文档）。
//!
//! 装载语义：逐文件 parse（宏表跨文件累积）→ 逐 decl `infer_owned`。
//! **第一个失败的 decl 直接返回错误**：prelude 装载失败是结构性问题，继续装载只会让
//! 后续每个依赖它的 decl 各自报 `name not in scope`，掩盖真正的首错。

use rustc_hash::FxHashMap as HashMap;
use std::rc::Rc;

use super::{Cxt, Error, Infer};
use super::parser::MacroRule;

/// 装载期调试开关一次读取：`env::var_os` 每次都要锁进程环境（Windows 上 µs 级），
/// 而这条判断在每条声明上都会走到。与 mod.rs 的 `L12_DEBUG_ON` 同口径；
/// 只影响调试打印，默认全关。
static LVL_DBG_ON: std::sync::LazyLock<bool> =
    std::sync::LazyLock::new(|| std::env::var_os("L13A_LVL_DBG").is_some());

/// core prelude 文件清单（顺序即依赖序；与分子目录下的真实文件一一对应）。
pub const PRELUDE_CORE: &[(&str, &str)] = &[
    ("op", include_str!("../prelude/core/op.typort")),
    ("eq", include_str!("../prelude/core/eq.typort")),
    ("nat", include_str!("../prelude/core/nat.typort")),
    ("calc", include_str!("../prelude/core/calc.typort")),
    ("bool", include_str!("../prelude/core/bool.typort")),
    ("option", include_str!("../prelude/data/option.typort")),
    ("result", include_str!("../prelude/data/result.typort")),
    ("order", include_str!("../prelude/data/order.typort")),
    ("void", include_str!("../prelude/core/void.typort")),
    ("decidable", include_str!("../prelude/data/decidable.typort")),
    ("vec", include_str!("../prelude/data/vec.typort")),
    ("either", include_str!("../prelude/data/either.typort")),
    ("list", include_str!("../prelude/data/list.typort")),
    ("string", include_str!("../prelude/data/string.typort")),
    ("nonempty", include_str!("../prelude/data/nonempty.typort")),
];

/// 装载 core prelude，返回 (上下文, 导出宏表)。
pub fn load_core(
    infer: &mut Infer,
) -> Result<(Cxt, HashMap<String, Rc<Vec<MacroRule>>>), Error> {
    load_list(infer, PRELUDE_CORE)
}

/// 丢弃装载期的临时状态。声明边界上**不存在**存活的 `MetaSnapshot`
/// （它只是各合一入口的局部值，必在返回前 restore），所以 `meta_undo`
/// 里的条目已无消费者——它只是已完成回滚的历史；留下只会随常驻 prelude
/// 状态占内存，并被每个 LSP 文件轮的 `Infer::clone` 深拷。
/// `simpl_cache` 是纯记忆化（键为 `Decls::ver`，值是 `simpl_decl` 的纯函数
/// 结果）：清掉后按需重建同一张表，语义不变，只是不再把历史快照表
/// （实测 70 张 / 约 7.8 万条 `Rc<DeclEntry>`）留到装载结束。
fn release_load_transients(infer: &mut Infer) {
    infer.meta_undo = Vec::new();
    infer.simpl_cache.borrow_mut().clear();
}

/// 装载指定的 prelude 子集（顺序即依赖序）。测试用它把"已能装载的部分"与
/// "尚未支持的宏"分开断言。
pub fn load_list(
    infer: &mut Infer,
    files: &[(&'static str, &'static str)],
) -> Result<(Cxt, HashMap<String, Rc<Vec<MacroRule>>>), Error> {
    let mut cxt = Cxt::new(infer);
    let mut macros: HashMap<String, Rc<Vec<MacroRule>>> = Default::default();
    let mut file_id = 0u32;
    for (name, src) in files {
        // 先把注释剥掉（与 `run` 同口径）；否则 `//!`/`///` 文档注释会直接解析失败。
        let src = &super::preprocess(src);
        let (decls, exports) = super::parser::parser_with_macros(src, file_id, &macros)
            .map_err(|(m, _)| Error::new(format!("prelude {name}: {m}")))?;
        file_id += 1;
        macros.extend(exports);
        for d in decls {
            let dname = d.name();
            let before = cxt.lvl;
            let (_, _, nc) = infer
                .infer_owned(cxt, d)
                .map_err(|e| Error::new(format!("prelude {name}: `{dname}`: {}", e.0)))?;
            cxt = nc;
            if *LVL_DBG_ON {
                eprintln!("[lvl] {name}: `{dname}` lvl {} -> {}", before.0, cxt.lvl.0);
            }
        }
        // `nat.typort` 之后注册 Nat 基元（L13 的 `register_nat_builtins` 同位）。
        if *name == "nat" {
            cxt = super::cxt::Cxt::register_nat_builtins(infer, cxt);
        }
        // `bool.typort` 之后把 `str_eq` 重注册成 Boolean 契约（L13 同款；HDL prelude 依赖）。
        if *name == "bool" {
            cxt = super::cxt::Cxt::register_str_eq_bool(infer, cxt);
        }
        release_load_transients(infer);
    }
    // HDL prelude 之后注册 `vconnT`（签名提到 ModuleTree/Expr——L13 同位置）。
    if cxt.decl_get("ModuleTree").is_some() && cxt.decl_get("Expr").is_some() {
        cxt = super::cxt::Cxt::register_vconn_builtin(infer, cxt);
    }
    release_load_transients(infer);
    Ok((cxt, macros))
}

/// 读取 CheckIssues 全局中上次 cursor 之后的新行（只读，不清空全局；
/// 与 L13 reference 的 take_fresh_check_issues 同口径：按已排水字节游标推进）。
fn fresh_issue_lines(infer: &Infer, cursor: &mut usize) -> Vec<String> {
    let text = {
        let map = infer.mutable_map.borrow();
        match map.get("CheckIssues") {
            Some(super::Val::LiteralIntro(s)) => s.data.clone(),
            _ => String::new(),
        }
    };
    if text.len() < *cursor {
        *cursor = 0;
    }
    if text.len() == *cursor {
        return Vec::new();
    }
    let fresh: Vec<String> = super::surface::split_issue_lines(&text[*cursor..])
        .map(|l| l.to_owned())
        .collect();
    *cursor = text.len();
    fresh
}

/// 一个已精化 decl 的 **println 渲染 → 自检告警排水 → 追加输出** 序列
/// （`run_with_list` 与 `run_with_list_surface` 共用，顺序是输出契约）。
///
/// 先把 println 的参数归一化：`moduleTreeVL(...)` 等调用在 nf 期才会跑
/// create/tree，进而触发 HDL042/HDL004 等自检告警。L13 reference 在 infer
/// 阶段已归一化 println，所以它的告警出现在该 println 输出**之前**；若先
/// 排水再 nf，告警会落到下一 decl（08d 的 HDL042 错位一行）。
/// 返回渲染好的 println 文本（观察面要另存 `println_spans` 时用）。
fn finish_decl_output(
    infer: &mut Infer,
    cxt: &Cxt,
    decl: super::DeclTm,
    out: &mut String,
    issue_cursor: &mut usize,
) -> Option<String> {
    let rendered = match decl {
        super::DeclTm::Println(x) => {
            Some(super::pretty_tm(0, cxt.names(), &infer.nf(cxt.decl(), &cxt.env, x)))
        }
        _ => None,
    };
    // HDL/typort 自检告警：与 L13 reference run_with_prelude 同点位、
    // 同 [hdl][warning] 格式追加到返回文本。
    for line in fresh_issue_lines(infer, issue_cursor) {
        out.push_str(&super::surface::format_check_warning(&line));
        out.push('\n');
    }
    if let Some(rendered) = rendered {
        out.push_str(&rendered);
        out.push('\n');
        return Some(rendered);
    }
    None
}

/// 用**指定** prelude 子集装载后的上下文跑用户源；返回 println 输出（与 `run` 同口径）。
///
/// 与 [`run_with_core_prelude`] 的差别只有 prelude 文件集：测试用它把「已能装载的范围」
/// 变成**端到端可跑**的证据，而不是停在「装载成功」。
pub fn run_with_list(
    files: &[(&'static str, &'static str)],
    src: &str,
    path_id: u32,
) -> Result<String, Error> {
    let mut infer = Infer::new();
    let (mut cxt, macros) = load_list(&mut infer, files)?;
    infer.source_path_id = Some(path_id);
    let src = &super::preprocess(src);
    let (decls, _exports) = super::parser::parser_with_macros(src, path_id, &macros)
        .map_err(|(m, _)| Error::new(m))?;
    let mut issue_cursor = {
        let map = infer.mutable_map.borrow();
        match map.get("CheckIssues") {
            Some(super::Val::LiteralIntro(s)) => s.data.len(),
            _ => 0,
        }
    };
    let mut out = String::new();
    for tm in decls {
        let (x, _, nc) = infer.infer_owned(cxt, tm)?;
        cxt = nc;
        let _ = finish_decl_output(&mut infer, &cxt, x, &mut out, &mut issue_cursor);
    }
    Ok(out)
}

/// 用 core prelude 装载后的上下文跑用户源（整核；见 `run_with_list`）。
pub fn run_with_core_prelude(src: &str, path_id: u32) -> Result<String, Error> {
    run_with_list(PRELUDE_CORE, src, path_id)
}


    /// 回归：宏转写的**重复体按出现次数展开**（`calc` 三步链）。
    /// 旧 `splice_transcriber` 只取第一组捕获 ⇒ 重复体只展开一次：
    /// 2 步链不显形、3 步起全错（`adder_proof` 的 `add_left_eq` 即此）。
    #[test]
    fn test_three_step_calc_chain() {
        let src = "def three(n: Nat): Eq(n + 0) (0 + n) =\n    calc {\n        n + 0 = n by add_zero_right(n)\n        n = n by rfl\n        n = 0 + n by symm(add_zero_left(n))\n    }\n";
        let out = crate::L13a_hybrid::prelude::run_with_core_prelude(src, 0).expect("三步 calc 链应通过");
        assert!(out.is_empty() || out.trim().is_empty(), "实际输出: {out}");
    }

/// HDL prelude 文件（21 个；按 L13 的 `PRELUDE_HDL` 顺序）。
/// 这里只声明清单：装载器 `load_list` 可接受任意文件列表，用于**可行性探测**。
/// 现网 `run_with_core_prelude` 仍只装 core——HDL 侧依赖 Rust prim/derive 展开器，
/// 尚未回移植（`docs/L13a-move-2026-12-13.md` 有清单）。
pub const PRELUDE_HDL: &[(&str, &str)] = &[
    ("hdl-core", include_str!("../prelude/hdl/hdl-core.typort")),
    ("hdl-check", include_str!("../prelude/hdl/hdl-check.typort")),
    ("hdl-check-graph", include_str!("../prelude/hdl/hdl-check-graph.typort")),
    ("hdl-types", include_str!("../prelude/hdl/hdl-types.typort")),
    ("hdl-ops", include_str!("../prelude/hdl/hdl-ops.typort")),
    ("hdl-clock", include_str!("../prelude/hdl/hdl-clock.typort")),
    ("hdl-bus", include_str!("../prelude/hdl/hdl-bus.typort")),
    ("hdl-signals", include_str!("../prelude/hdl/hdl-signals.typort")),
    ("hdl-enum", include_str!("../prelude/hdl/hdl-enum.typort")),
    ("hdl-utils", include_str!("../prelude/hdl/hdl-utils.typort")),
    ("hdl-stream", include_str!("../prelude/hdl/hdl-stream.typort")),
    ("hdl-fsm", include_str!("../prelude/hdl/hdl-fsm.typort")),
    ("hdl-crossclock", include_str!("../prelude/hdl/hdl-crossclock.typort")),
    ("hdl-bus-proto", include_str!("../prelude/hdl/hdl-bus-proto.typort")),
    ("hdl-misc-io", include_str!("../prelude/hdl/hdl-misc-io.typort")),
    ("hdl-misc", include_str!("../prelude/hdl/hdl-misc.typort")),
    ("hdl-macros", include_str!("../prelude/hdl/hdl-macros.typort")),
    ("hdl-verilog-compat", include_str!("../prelude/hdl/hdl-verilog-compat.typort")),
    ("hdl-verilog", include_str!("../prelude/hdl/hdl-verilog.typort")),
    ("hdl-core-sem", include_str!("../prelude/hdl/hdl-core-sem.typort")),
    // hdl-seq-core 在 hdl-core-sem 之后：它复用 CombCore/校验/coreVAnf（设计 §5.3）。
    ("hdl-seq-core", include_str!("../prelude/hdl/hdl-seq-core.typort")),
    // hdl-design-core 最后加载（designVLFromCoreBest 依赖 hdl-verilog + 两个 core
    // printer；typort 无前向引用）。与 L13 的 PRELUDE_HDL 保持逐项对齐。
    ("hdl-design-core", include_str!("../prelude/hdl/hdl-design-core.typort")),
];


/// `show.typort` 恒排在**最后**（依赖 `nat_to_dec` prim，`nat` 装载后才注册）。
pub const PRELUDE_SHOW: (&str, &str) = ("show", include_str!("../prelude/show.typort"));

/// prelude 文件清单（与 L13 的文件序对齐；`include_hdl=false` 时跳过 HDL 段）。
/// 文件下标即装载器分配的 path_id，LSP 注册 builtin 文档必须用同一序列。
pub fn prelude_files(include_hdl: bool) -> Vec<(&'static str, &'static str)> {
    let mut files: Vec<(&'static str, &'static str)> = Vec::new();
    files.extend(PRELUDE_CORE.iter().copied());
    if include_hdl {
        files.extend(PRELUDE_HDL.iter().copied());
    }
    files.push(PRELUDE_SHOW);
    files
}

/// 全量 prelude 文件清单（core → hdl → show；顺序与 L13 的
/// `PRELUDE_CORE/HDL/SHOW` 逐一对齐）。
fn full_prelude_files() -> Vec<(&'static str, &'static str)> {
    prelude_files(true)
}

/// 常驻 prelude 状态（LSP 引擎每文件克隆用）。
#[derive(Clone)]
pub struct L13aPreludeState {
    pub infer: Infer,
    pub cxt: Cxt,
    pub macros: HashMap<String, Rc<Vec<MacroRule>>>,
}

thread_local! {
    /// 两档缓存（skip_hdl=false/true）；`load_prelude_state` 返回克隆，每文件
    /// 的建模在克隆上跑，缓存本身不被用户轮污染。
    static LSP_PRELUDE_CACHE: std::cell::RefCell<Vec<(bool, L13aPreludeState)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// 装载（或取缓存的）L13a prelude 状态：lsp_collect 打开但 hover/inlay 查询
/// 设为永不命中（只收集 decl_spans/decl_pretty/shapes），收尾清空观察表并
/// 消费掉 prelude 段 println/check_issues，用户轮从干净观察面开始。
pub fn load_prelude_state(include_hdl: bool) -> Result<L13aPreludeState, Error> {
    let cached = LSP_PRELUDE_CACHE.with(|c| {
        c.borrow()
            .iter()
            .find(|(k, _)| *k == include_hdl)
            .map(|(_, s)| s.clone())
    });
    if let Some(s) = cached {
        return Ok(s);
    }
    let files = prelude_files(include_hdl);
    let mut infer = Infer::new();
    infer.lsp_collect = true;
    infer.set_surface_query(super::surface::SurfaceQuery {
        hover: Some(usize::MAX),
        inlay: Some((u32::MAX, 0)),
    });
    let (cxt, macros) = load_list(&mut infer, &files)?;
    // prelude 段只留定位/类型旁表，不带观察表与 println/check_issues 快照。
    infer.hover_table.clear();
    infer.completion_table.clear();
    infer.inlay_hint_table.clear();
    infer.ctor_pretty.clear();
    infer.println_spans.clear();
    infer.check_issue_lines.clear();
    infer.failed_decls.clear();
    infer.set_surface_query(Default::default());
    let issue_len = match infer.mutable_map.borrow().get("CheckIssues") {
        Some(super::Val::LiteralIntro(s)) => s.data.len(),
        _ => 0,
    };
    infer.issue_drained = issue_len;
    let state = L13aPreludeState { infer, cxt, macros };
    LSP_PRELUDE_CACHE.with(|c| c.borrow_mut().push((include_hdl, state.clone())));
    Ok(state)
}

/// 全量 prelude（core → hdl → show；顺序与 L13 的 `PRELUDE_CORE/HDL/SHOW` 逐一对齐）。
pub fn run_with_full_prelude(src: &str, path_id: u32) -> Result<String, Error> {
    run_with_list(&full_prelude_files(), src, path_id)
}

/// 观察面装载：prelude 段只收集定位旁表（decl_spans 等），不付 hover/inlay 渲染
/// 成本；装载收尾清空观察表（与 L13 loader 同口径），用户轮只看用户段条目。
fn load_for_surface(
    infer: &mut Infer,
    files: &[(&'static str, &'static str)],
) -> Result<(Cxt, HashMap<String, Rc<Vec<MacroRule>>>), Error> {
    infer.lsp_collect = true;
    infer.set_surface_query(super::surface::SurfaceQuery {
        hover: Some(usize::MAX),
        inlay: Some((u32::MAX, 0)),
    });
    let res = load_list(infer, files);
    infer.clear_observation_tables();
    infer.println_spans.clear();
    infer.check_issue_lines.clear();
    res
}

/// 带观察面的 prelude-run：Ok 输出与 `run_with_list` 逐字节一致，另返回 owned
/// 快照（prelude 条目不进快照；用户使用 prelude 定义仍可 hover，def_span 来自
/// prelude 装载期的 decl_spans）。
pub fn run_with_list_surface(
    files: &[(&'static str, &'static str)],
    src: &str,
    path_id: u32,
    q: super::surface::SurfaceQuery,
) -> Result<(String, super::surface::LspSurface), Error> {
    let mut infer = Infer::new();
    let (mut cxt, macros) = load_for_surface(&mut infer, files)?;
    infer.source_path_id = Some(path_id);
    infer.set_surface_query(q);
    let src = &super::preprocess(src);
    let (parsed, _exports, expansions) =
        super::parser::parser_with_macros_full(src, path_id, &macros);
    let decls = parsed.map_err(|(m, _)| Error::new(m))?;
    infer.macro_invocation_spans = expansions
        .iter()
        .map(|e| (e.start_offset, e.end_offset))
        .collect();
    let mut issue_cursor = {
        let map = infer.mutable_map.borrow();
        match map.get("CheckIssues") {
            Some(super::Val::LiteralIntro(s)) => s.data.len(),
            _ => 0,
        }
    };
    let mut out = String::new();
    for (idx, tm) in decls.into_iter().enumerate() {
        let println_span = match &tm {
            super::parser::syntax::Decl::Println(r) => Some(super::surface::raw_span(r)),
            _ => None,
        };
        let (x, _, nc) = infer.infer_owned(cxt, tm)?;
        cxt = nc;
        if let Some(rendered) =
            finish_decl_output(&mut infer, &cxt, x, &mut out, &mut issue_cursor)
        {
            if let Some(span) = println_span {
                infer.push_println_span(span, &rendered);
            }
        }
        infer.drain_check_issues(idx);
    }
    Ok((out, infer.lsp_surface()))
}

/// 带观察面的继续型 prelude 检查驱动（遇错记失败 decl 名后继续；错误文案与
/// `run_with_list` 一致）。
pub fn check_with_list_surface(
    files: &[(&'static str, &'static str)],
    src: &str,
    path_id: u32,
    q: super::surface::SurfaceQuery,
) -> (Option<Error>, super::surface::LspSurface) {
    let mut infer = Infer::new();
    let (mut cxt, macros) = match load_for_surface(&mut infer, files) {
        Ok(x) => x,
        Err(e) => return (Some(e), super::surface::LspSurface::default()),
    };
    infer.source_path_id = Some(path_id);
    infer.set_surface_query(q);
    let src = &super::preprocess(src);
    let (parsed, _exports, expansions) =
        super::parser::parser_with_macros_full(src, path_id, &macros);
    let decls = match parsed {
        Ok(d) => d,
        Err((m, _)) => return (Some(Error::new(m)), super::surface::LspSurface::default()),
    };
    infer.macro_invocation_spans = expansions
        .iter()
        .map(|e| (e.start_offset, e.end_offset))
        .collect();
    let mut first_err: Option<Error> = None;
    for (idx, d) in decls.into_iter().enumerate() {
        match infer.infer_owned(cxt.clone(), d.clone()) {
            Ok((x, _, nc)) => {
                cxt = nc;
                if let super::DeclTm::Println(x) = x {
                    let rendered =
                        super::pretty_tm(0, cxt.names(), &infer.nf(cxt.decl(), &cxt.env, x));
                    let span = match &d {
                        super::parser::syntax::Decl::Println(r) => super::surface::raw_span(r),
                        _ => super::empty_span(()),
                    };
                    infer.push_println_span(span, &rendered);
                }
            }
            Err(e) => {
                infer.note_failed_decl(&d);
                if first_err.is_none() {
                    first_err = Some(e);
                }
            }
        }
        infer.drain_check_issues(idx);
    }
    (first_err, infer.lsp_surface())
}

/// 带观察面的 core prelude run。
pub fn run_with_core_prelude_surface(
    src: &str,
    path_id: u32,
) -> Result<(String, super::surface::LspSurface), Error> {
    run_with_list_surface(PRELUDE_CORE, src, path_id, super::surface::SurfaceQuery::default())
}

/// 带观察面的 full prelude run（core + hdl + show）。
pub fn run_with_full_prelude_surface(
    src: &str,
    path_id: u32,
) -> Result<(String, super::surface::LspSurface), Error> {
    run_with_list_surface(&full_prelude_files(), src, path_id, super::surface::SurfaceQuery::default())
}

/// 带观察面的 core prelude 继续型检查驱动。
pub fn check_with_core_prelude_surface(
    src: &str,
    path_id: u32,
) -> (Option<Error>, super::surface::LspSurface) {
    check_with_list_surface(PRELUDE_CORE, src, path_id, super::surface::SurfaceQuery::default())
}

/// 带观察面的 full prelude 继续型检查驱动。
pub fn check_with_full_prelude_surface(
    src: &str,
    path_id: u32,
) -> (Option<Error>, super::surface::LspSurface) {
    check_with_list_surface(
        &full_prelude_files(),
        src,
        path_id,
        super::surface::SurfaceQuery::default(),
    )
}

#[cfg(test)]
mod prelude_load_tests {


    /// 回归：`adder_proof` 端到端（卡住 match 的按需 δ + 递归中性调用 +
    /// 模式特化不可逆约束）。此前因「简化表/真实表 δ 不一致」与 match 比较
    /// 预算耗尽长期失败；现在完整检查并输出 3 行证明结果。
    #[test]
    fn adder_proof_example_full_prelude() {
        let out = crate::L13a_hybrid::prelude::run_with_full_prelude(
            include_str!("../../examples/adder_proof.typort"),
            0,
        )
        .expect("adder_proof 应在全量 prelude 上通过");
        assert_eq!(out.lines().count(), 3, "adder_proof 输出行数不对: {out}");
        assert!(out.contains("Eq[Nat]::refl(1)"), "参数化构造子应带类型实参: {out}");
        assert!(out.contains("adder_proof.typort loaded"), "输出缺少声明标记: {out}");
    }

    /// 回归：位宽不匹配的诊断应指向赋值表达式本身，且类型以 pretty 的
    /// 数字形式出现（不得把 Nat 展开成 Nat::succ 长链或 Val Debug）。
    #[test]
    fn width_mismatch_reports_assignment_span() {
        let src = "module m {\n    input a = UInt[8]\n    output y = UInt[7]\n    y := a\n}\n";
        let err = crate::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
            .expect_err("UInt[8] 赋给 UInt[7] 应报错");
        assert!(err.0.contains("cannot convert"), "错误文案: {}", err.0);
        assert!(!err.0.contains("Sum("), "错误文案不应泄露 Val Debug: {}", err.0);
        assert!(!err.0.contains("Nat.succ"), "Nat 链不应泄漏: {}", err.0);
        let sp = err.span().expect("错误应带赋值位置 span");
        let got = &src[sp.start_offset as usize..sp.end_offset as usize];
        assert_eq!(got, "y := a", "错误 span 应覆盖赋值表达式");
    }

    /// 回归：`07-registers` 端到端。关注点是 meta 类型闭合不得重放局部
    /// `let` 定义：class Phase A 的字段上下文里有昂贵表达式，旧
    /// `close_ty` 在每次 `solve/lams` 时重算它们，烧光共享 fuel，报
    /// `Vec[ModuleDef] 0 == Vec[ModuleDef] 0 (fuel exhausted)`。
    #[test]
    fn registers_example_full_prelude() {
        let out = crate::L13a_hybrid::prelude::run_with_full_prelude(
            include_str!("../../examples/hdl/07-registers.typort"),
            0,
        )
        .expect("07-registers 应在全量 prelude 上通过");
        assert_eq!(out.lines().count(), 127, "07-registers 输出行数不对");
        assert!(out.contains("=== 07g: regInitExpr"), "缺少 07g 输出");
    }

    /// 回归：24-verilog-practice 的 `always @(*)` 组合块必须进入
    /// CombCtx（阻塞赋值 + `always @(*)` + HDV002），不能被当作时序块。
    #[test]
    fn verilog_practice_comb_example() {
        let out = crate::L13a_hybrid::prelude::run_with_full_prelude(
            include_str!("../../examples/hdl/24-verilog-practice.typort"),
            0,
        )
        .expect("24-verilog-practice 应在全量 prelude 上通过");
        assert!(out.contains("always @(*) begin"), "组合块应生成 always @(*): {out}");
        assert!(out.contains("      y = (a + b);"), "组合块内应为阻塞赋值: {out}");
        assert!(out.contains("HDV002 [vAlu]"), "组合 reg 应报 HDV002: {out}");
    }

    /// 回归：27-blackbox 的参数化黑盒必须把 generic 渲染进 stub 头与
    /// 实例 `#(.K(v))` 后缀（bbCtxTakeGround 显式 Unit 参数后被调用）。
    #[test]
    fn blackbox_generics_param_example() {
        let out = crate::L13a_hybrid::prelude::run_with_full_prelude(
            include_str!("../../examples/hdl/27-blackbox.typort"),
            0,
        )
        .expect("27-blackbox 应在全量 prelude 上通过");
        assert!(
            out.contains("module SyncRam #(parameter WIDTH = 8, parameter DEPTH = 64) ("),
            "黑盒 stub 头缺参数: {out}"
        );
        assert!(
            out.contains("SyncRam #(.WIDTH(8), .DEPTH(64)) ram"),
            "黑盒实例缺参数注入: {out}"
        );
    }

    /// 回归：08 的 forUnroll/forNested 重复模块签名告警必须出现在对应
    /// module 输出之前（nf 期触发的 check issue 也要先于 println 文本排水）。
    #[test]
    fn control_flow_for_unroll_warnings() {
        let out = crate::L13a_hybrid::prelude::run_with_full_prelude(
            include_str!("../../examples/hdl/08-control-flow.typort"),
            0,
        )
        .expect("08-control-flow 应在全量 prelude 上通过");
        let w = out.find("HDL042 [forUnroll]").expect("缺少 forUnroll HDL042 告警");
        let title = out.find("=== 08d: forUnroll").expect("缺少 forUnroll 标题");
        let m = out.find("module forUnroll (").expect("缺少 forUnroll 模块输出");
        assert!(w < title && title < m, "HDL042 告警应在 08d 标题/模块输出前: {out}");
        assert!(out.contains("HDL042 [forNested]"), "缺少 forNested HDL042 告警");
    }

    /// 全量 examples 判定矩阵（`#[ignore]`，A 组 = 32 个示例）：
    /// 每个示例在 core+hdl+show 全量 prelude 上端到端运行。用于验证
    /// 机制修复不只是在最小片段上成立。
    #[test]
    #[ignore]
    fn probe_all_examples_full_prelude() {
        let manifest = include_str!("../../tools/l13a_manifest.tsv");
        let mut ok = 0usize;
        let mut failed = Vec::new();
        let mut total = 0usize;
        for line in manifest.lines() {
            let line = line.trim_end_matches('\r');
            if !line.starts_with("A\t") {
                continue;
            }
            let parts: Vec<&str> = line.split('\t').collect();
            if parts.len() != 3 {
                continue;
            }
            let path = parts[2];
            total += 1;
            let src = match std::fs::read_to_string(path) {
                Ok(s) => s,
                Err(e) => {
                    failed.push(format!("{path}: read error {e}"));
                    continue;
                }
            };
            match crate::L13a_hybrid::prelude::run_with_full_prelude(&src, 0) {
                Ok(out) => {
                    ok += 1;
                    println!("[examples] ok {path} ({} lines)", out.lines().count());
                }
                Err(e) => {
                    let msg: String = e.0.chars().take(200).collect();
                    println!("[examples] ERR {path}: {msg}");
                    failed.push(format!("{path}: {msg}"));
                }
            }
        }
        println!("[examples] {ok}/{total} passed");
        assert!(failed.is_empty(), "失败示例: {}", failed.join("; "));
    }

    /// 全量 prelude 探针（`#[ignore]`）：core+hdl+show 装载后跑一个 HDL 示例。
    #[test]
    #[ignore]
    fn probe_full_prelude_load() {
        let mut files: Vec<(&'static str, &'static str)> = crate::L13a_hybrid::prelude::PRELUDE_CORE.to_vec();
        let _ = &mut files;
        files.extend(crate::L13a_hybrid::prelude::PRELUDE_HDL.iter().copied());
        files.push(crate::L13a_hybrid::prelude::PRELUDE_SHOW);
        let mut infer = crate::L13a_hybrid::Infer::new();
        match crate::L13a_hybrid::prelude::load_list(&mut infer, &files) {
            Ok(_) => println!("[full-probe] core+hdl+show 装载成功"),
            Err(e) => { println!("[full-probe] 装载失败：{e}"); return; }
        }
        // 运行时从文件读（`L13A_SNIPPET_FILE` 可指定）：改文件即可迭代，不必重建。
        let src_path = std::env::var("L13A_SNIPPET_FILE")
            .unwrap_or_else(|_| "examples/hdl/01-basics.typort".to_string());
        let src_owned = std::fs::read_to_string(&src_path).unwrap_or_else(|_| include_str!("../../examples/hdl/01-basics.typort").to_string());
        let src: &str = &src_owned;
        // 先手动 parse，失败时打印错误位置与上下文（比 run 的 "parse error" 有信息量）
        let mut infer2 = crate::L13a_hybrid::Infer::new();
        match crate::L13a_hybrid::prelude::load_list(&mut infer2, &files) {
            Ok((_c, macros)) => {
                let pre = crate::L13a_hybrid::preprocess(src);
                match crate::L13a_hybrid::parser::parser_with_macros(&pre, 0, &macros) {
                    Ok((ds, _)) => {
                        println!("[full-probe] 01-basics parse OK, {} decls", ds.len());
                        // 逐 decl 精化，打印**哪个** decl 失败（比整段错误有信息量）
                        let mut c = crate::L13a_hybrid::Infer::new();
                        if let Ok((mut cxt0, _m2)) = crate::L13a_hybrid::prelude::load_list(&mut c, &files) {
                            for d in ds {
                                let dname = d.name();
                                match c.infer_owned(cxt0, d) {
                                    Ok((_, _, nc)) => cxt0 = nc,
                                    Err(e) => { println!("[full-probe] decl `{dname}` 失败：{}", e.0); break; }
                                }
                            }
                        }
                    }
                    Err((m, sp)) => {
                        let mut ctx = String::new();
                        if let Some(s2) = sp { let o = s2.start_offset as usize; ctx = pre.get(o.saturating_sub(120)..(o + 120).min(pre.len())).unwrap_or("").to_string(); }
                        println!("[full-probe] 01-basics parse ERR {m} ctx={ctx:?}");
                    }
                }
            }
            Err(e) => println!("[full-probe] 二次装载失败：{e}"),
        }
        match crate::L13a_hybrid::prelude::run_with_full_prelude(src, 0) {
            Ok(out) => println!("[full-probe] 01-basics 运行通过，输出 {} 行", out.lines().count()),
            Err(e) => println!("[full-probe] 01-basics 运行失败：{}", e.0),
        }
    }

    /// snippet 探针（`#[ignore]`）：core + 前 14 个 HDL 文件装载后，精化给定源码片段。
    /// 用来在真实 HDL 环境里最小复现精化层缺口。
    #[test]
    #[ignore]
    fn probe_hdl_snippet() {
        let files: Vec<(&str, &str)> = crate::L13a_hybrid::prelude::PRELUDE_CORE
            .iter()
            .chain(crate::L13a_hybrid::prelude::PRELUDE_HDL[..14].iter())
            .copied()
            .collect();
        let src = r#"
def probeA: UInt[4] = UInt.mk(None, literal(1))

def probeB2(a: UInt[4]): UInt[4] = UInt.mk(None, a.zz_expr)

def probeB3(a: UInt[4], b: UInt[4]): UInt[5] = a +^ b

def probeB4(a: UInt[4], b: UInt[4]): UInt[5] =
    let s = a +^ b;
    s
"#;
        let mut infer = crate::L13a_hybrid::Infer::new();
        match crate::L13a_hybrid::prelude::load_list(&mut infer, &files) {
            Ok((cxt, macros)) => {
                let pre = crate::L13a_hybrid::preprocess(src);
                match crate::L13a_hybrid::parser::parser_with_macros(&pre, 0, &macros) {
                    Ok((decls, _)) => {
                        let mut c = cxt;
                        for d in decls {
                            let dname = d.name();
                            match infer.infer_owned(c, d) {
                                Ok((_, _, nc)) => c = nc,
                                Err(e) => { println!("[snippet] `{dname}`: {}", e.0); return; }
                            }
                        }
                        println!("[snippet] 全部通过");
                    }
                    Err((m, _)) => println!("[snippet] parse error: {m}"),
                }
            }
            Err(e) => println!("[snippet] prelude 装载失败：{e}"),
        }
    }

    /// 前缀二分探针（`#[ignore]`）：core + hdl-core/check/check-graph + **hdl-types 的前 k 个 decl**，
    /// 找到第一个装不进去的 k 并打印其 decl 头。用于精化层缺口的精确定位。
    #[test]
    #[ignore]
    fn probe_hdl_types_prefix() {
        let core: Vec<(&str, &str)> = crate::L13a_hybrid::prelude::PRELUDE_CORE.to_vec();
        let base: Vec<(&str, &str)> = crate::L13a_hybrid::prelude::PRELUDE_HDL[..3].to_vec(); // core/check/check-graph
        let types: &str = crate::L13a_hybrid::prelude::PRELUDE_HDL[3].1; // hdl-types
        let pre = crate::L13a_hybrid::preprocess(types);
        // 按行首 decl 关键字切块（`impl[` 也匹配）
        // 从第一个 decl 开始记录（前面的注释/空行前言随前缀一起带上是无害的）
        let mut cuts: Vec<usize> = Vec::new();
        let mut off = 0usize;
        for line in pre.split_inclusive('\n') {
            if off > 0
                && (line.starts_with("def ")
                    || line.starts_with("enum ")
                    || line.starts_with("struct ")
                    || line.starts_with("impl ")
                    || line.starts_with("impl[")
                    || line.starts_with("trait ")
                    || line.starts_with("macro_rules!")
                    || line.starts_with("class ")
                    || line.starts_with("println"))
            {
                cuts.push(off);
            }
            off += line.len();
        }
        println!("[prefix-probe] hdl-types 共 {} 个 decl 块（首块起于 {}）", cuts.len(), cuts.first().copied().unwrap_or(0));
        let mut last_ok = 0usize;
        for k in 1..=cuts.len() {
            let end = if k < cuts.len() { cuts[k] } else { pre.len() };
            let prefix: &'static str = Box::leak(pre[..end].to_string().into_boxed_str());
            let mut files: Vec<(&'static str, &'static str)> = Vec::new();
            files.extend(core.iter().copied());
            files.extend(base.iter().copied());
            files.push(("hdl-types", prefix));
            let mut infer = crate::L13a_hybrid::Infer::new();
            match crate::L13a_hybrid::prelude::load_list(&mut infer, &files) {
                Ok(_) => { last_ok = k; }
                Err(e) => {
                    let head = pre[cuts[k - 1]..end].trim_start().chars().take(110).collect::<String>();
                    println!("[prefix-probe] k={k} 失败（上一个成功 {last_ok}）：{e}");
                    println!("[prefix-probe] decl 头：{head}");
                    // 隔离 A：只装「第一个 decl … 到 k-1」+ **单独** k（不带 6..k-1 中间块）
                    let only_k: &'static str = Box::leak(pre[..end].to_string().into_boxed_str());
                    let _ = only_k;
                    // 隔离 B：只装第 k 个 decl 自身（core+3 个 hdl 后）
                    let last_start = *cuts.last().unwrap_or(&0);
                    let _ = last_start;
                    let single_start = cuts[k - 1];
                    let single: &'static str = Box::leak(pre[single_start..end].to_string().into_boxed_str());
                    let mut f2: Vec<(&'static str, &'static str)> = Vec::new();
                    f2.extend(core.iter().copied());
                    f2.extend(base.iter().copied());
                    f2.push(("hdl-types", single));
                    let mut i2 = crate::L13a_hybrid::Infer::new();
                    match crate::L13a_hybrid::prelude::load_list(&mut i2, &f2) {
                        Ok(_) => println!("[prefix-probe] 隔离B（仅该 decl）成功 ⇒ 与前面块有关"),
                        Err(e2) => println!("[prefix-probe] 隔离B（仅该 decl）也失败：{e2}"),
                    }
                    return;
                }
            }
        }
        println!("[prefix-probe] hdl-types 全部前缀装载成功");
    }

    /// 装载进度探针（`#[ignore]`）：core + 逐个 HDL 文件**真正装载**（parse + infer），
    /// 报出第一个装不进去的文件与错误。比批量 parse 探针更权威（后者切块会误报）。
    #[test]
    #[ignore]
    fn probe_hdl_prelude_load() {
        let mut files: Vec<(&str, &str)> = crate::L13a_hybrid::prelude::PRELUDE_CORE.to_vec();
        let mut last_ok = String::from("<core>");
        for (name, src) in crate::L13a_hybrid::prelude::PRELUDE_HDL.iter() {
            files.push((*name, *src));
            let mut infer = crate::L13a_hybrid::Infer::new();
            match crate::L13a_hybrid::prelude::load_list(&mut infer, &files) {
                Ok(_) => last_ok = name.to_string(),
                Err(e) => {
                    println!("[hdl-progress] 卡在 `{name}`（上一个成功: {last_ok}）：{e}");
                    return;
                }
            }
        }
        println!("[hdl-progress] 全部 19 个 HDL 文件装载成功");
    }

    /// 一次性**批量**探针：逐 decl 解析 HDL prelude，报出每个文件里解析失败的 decl 头，
    /// 并累积已成功文件的宏导出（后续文件依赖）。用于把「HDL 侧解析缺口」一次性列全，
    /// 避免每修一处都要重跑一次装载。
    #[ignore]
    #[test]
    fn probe_hdl_parse_per_decl() {
        // 与 `load_list` 同型的累积宏表（`parser_with_macros` 的导出表）
        let mut macros: HashMap<String, Rc<Vec<crate::L13a_hybrid::parser::MacroRule>>> = HashMap::default();
        let mut reported = 0usize;
        for (name, src) in crate::L13a_hybrid::prelude::PRELUDE_HDL.iter() {
            let pre = crate::L13a_hybrid::preprocess(src);
            // 按「行首 decl 关键字」切块（足够覆盖 prelude 的排版）
            let mut chunks: Vec<(usize, usize)> = Vec::new();
            let mut last = 0usize;
            let mut off = 0usize;
            for line in pre.split_inclusive('\n') {
                let is_decl = line.starts_with("def ")
                    || line.starts_with("enum ")
                    || line.starts_with("struct ")
                    || line.starts_with("impl ")
                    || line.starts_with("trait ")
                    || line.starts_with("macro_rules!")
                    || line.starts_with("println")
                    || line.starts_with("class ")
                    || line.starts_with("#[");
                if is_decl && off > last {
                    chunks.push((last, off));
                    last = off;
                }
                off += line.len();
            }
            if off > last { chunks.push((last, off)); }
            let mut fails = Vec::new();
            for (a, b) in chunks.iter() {
                let chunk = &pre[*a..*b];
                match crate::L13a_hybrid::parser::parser_with_macros(chunk, 0, &macros) {
                    Ok((_, exports)) => macros.extend(exports),
                    Err((m, _)) => {
                        let head: String = chunk.trim_start().lines().next().unwrap_or("").chars().take(120).collect();
                        fails.push(format!("{m} | {head}"));
                    }
                }
            }
            if !fails.is_empty() {
                println!("[{}] {} 个 decl 解析失败（共 {}）", name, fails.len(), chunks.len());
                for f in fails.iter().take(8) {
                    println!("   {f}");
                    reported += 1;
                }
            }
            if reported >= 40 { break; }
        }
        println!("[batch-probe] 共报告 {reported} 处 HDL 解析失败");
    }

    /// HDL prelude 装载**可行性探测**：凑齐 core + hdl 后逐文件推进，
    /// 报出第一个装不进去的文件名（上层据此排期回移植）。


    use super::*;

    /// **绿**：真实 core prelude 的前 **13** 个文件可装载：
    /// `op` / `eq` / `nat` / `calc` / `bool` / `option` / `result` / `order` /
    /// `void` / `decidable`。
    ///
    /// 这 10 个文件覆盖了本轮补的关键能力，任何一个退化都会让这条测试亮红灯：
    /// - Op 名方法（`trait Add { def +(that: T): O }`）、运算符重载；
    /// - 调用语法 `Eq(Self, U)`；`_1` 这类下划线开头字段名；
    /// - 体列表/宏体对**空行与注释行**的容忍（`brace` 的 `EndLine.many0()`）；
    /// - 跨文件宏累积（`calc` 的 `#[macro_export]` 对后续文件可见）；
    /// - 同一类型的**多个 inherent impl 块**（`bool.typort` 两处 `impl Boolean`）；
    /// - `Self` 返回类型的 trait 方法投影（`trait Not { def ! : Self }`）；
    /// - 零构造子枚举（`enum Void {}`）。
    #[test]
    fn prelude_core_prefix_13_loads() {
        let mut infer = Infer::new();
        let r = load_list(&mut infer, &PRELUDE_CORE[..13]);
        assert!(
            r.is_ok(),
            "core prelude 前 13 个文件应能装载，实际: {:?}",
            r.err().map(|e| e.0)
        );
    }

    /// **端到端**：前 10 个真实 prelude 文件 + 一段用户程序（不再是「装载成功」而已）。
    ///
    /// 用到：`+` 运算符重载（`op`/`nat` 的 trait Add + primop）、递归 def（nat_add）、
    /// 以及 `bool` 的 `nat_to_bool`。任何一环退化都会让输出变样。
    #[test]
    fn prelude_core_prefix_13_runs_user_program() {
        let out = run_with_list(
            &PRELUDE_CORE[..13],
            r#"
def two: Nat = succ (succ zero)
println(two + two)
println(nat_to_bool (succ zero))
println(nat_to_bool zero)
"#,
            0,
        )
        .expect("前 10 个 prelude 文件应能跑用户程序");
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(
            lines,
            vec![
                "4",
                "Boolean::true",
                "Boolean::false",
            ],
            "实际输出: {out}"
        );
    }
    /// **真实证明文件**（在完整 15 文件 core prelude 之上）：
    /// `rfl` 反射、prelude 归纳引理（`add_comm` / `add_assoc`）、`calc` 链式证明，
    /// 并以计算出的 `Nat` 输出作为可观测断言。
    ///
    /// 与上一条的区别：不只是「能装载/能跑一行」，而是**证明项真的通过检查**，
    /// 且证明用到的引理是 prelude 里**已经证过**的定理。
    #[test]
    fn prelude_core_full_proof_file() {
        let out = run_with_list(
            PRELUDE_CORE,
            r#"
def two: Nat = succ (succ zero)
def four: Nat = succ (succ two)

/// 具体计算：反射即可（`nat_add` 对具体值定义性地归约）
def p_refl: Eq (two + two) four = rfl

/// prelude 的交换律（归纳证明）直接用在具体值上
def p_comm: Eq (two + two) (two + two) = add_comm two two

/// 结合律
def p_assoc: Eq ((two + two) + two) (two + (two + two)) = add_assoc two two two

/// `calc` 链：一步走完，但走的是宏展开路径（let 链 + trans 组合）
def p_chain: Eq ((two + two) + two) (two + (two + two)) =
    calc {
        (two + two) + two = two + (two + two) by add_assoc two two two
    }

println(two * two)
"#,
            0,
        )
        .expect("真实证明文件应在完整 core prelude 上通过");
        assert_eq!(
            out.trim(),
            "4",
            "2 * 2 应为 4，实际: {out}"
        );
    }
    #[test]
    fn prelude_core_full_loads_and_runs_user_program() {
        let out = run_with_core_prelude("println(2 + 2)\n", 0).expect("prelude + 表达式应通过");
        assert_eq!(
            out.trim(),
            "4",
            "2 + 2 应为 4，实际: {out}"
        );
    }
}
