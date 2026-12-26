// 纯 stable 构建：原 `#![feature(pattern)]` 已由 parser_lib 自带的 stable
// `Pattern` trait 取代；`std::io::pipe`（lsp_stdio 的 chunked-roundtrip 测试）
// 自 Rust 1.87 起稳定，MSRV = 1.87。

use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::time::Duration;

mod parser_lib;
mod parser_lib_resilient;
use std::rc::Rc;
mod list;
mod bimap;
pub mod ls;
pub mod client;
pub mod emit;
pub mod sim;
pub mod config;
pub mod tutorial;
pub mod quick;
pub mod doc;
mod lsp_stdio;
// L02–L12 are the "elaboration zoo" reference layers: each is a copy-forward of
// the previous one, kept around as a parity oracle for the twin engine and for
// the per-layer unit tests.  The product build (L13 + LSP glue) uses only a
// sliver of their API, so compiling the lib outside `cfg(test)` reports the rest
// as dead code (~1800 sites).  Silence that surface where it is expected — the
// bin tools already carry a crate-level `#![allow(dead_code)]` for the same
// reason — while keeping the lint ON for L13 (the shipping layer, where a `never
// used` warning is a genuine signal) and for `cargo test` (where the oracle APIs
// are exercised).
//
// Each reference-layer module therefore carries `#[cfg_attr(not(test),
// allow(dead_code))]`.  The `LNN_*` module names are CamelCase by design (they
// mirror the doc/bench layer labels), so `non_snake_case` is allowed per module.
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
mod L02_tyck;
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
mod L03_holes;
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
mod L04_implicit;
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
mod L05_pruning;
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
mod L06_string;
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
pub mod L07_sum_type;
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
pub mod L08_product_type;
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
pub mod L09_mltt;
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
pub mod L10_typeclass;
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
pub mod L11_macro;
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
pub mod L12_canonical;
#[allow(non_snake_case)]
pub mod L13_namespace;

/// L13a：由「当前 L12 实现」整体搬入的编译器（parser + elaborator + core/full
/// prelude 装载器），不再走 bridge；旧的 L13 parser + L12 编译器混成版备份在
/// `L13b_hybrid`。
///
/// L13a 现在是 LSP 的默认引擎（`Engine::L13a`，2026-12-18 起；
/// `TYPORT_LSP_ENGINE` 仍可显式选 `reference` / `twin`），因此默认构建也会
/// 编译本模块；Cargo feature `l13a` 仍保留为实验 bin 的开关。
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
pub mod L13a_hybrid;
/// L13b：**L13a 的旧备份**（L13 parser + L12 编译器 + bridge 混成）。
/// 2026-12-13 把「当前 L12 实现」整体搬成 L13a 之后，旧混成版原样留在这里，
/// feature 门控（`l13b`），默认不编译。
#[allow(non_snake_case)]
#[cfg_attr(not(test), allow(dead_code))]
#[cfg(feature = "l13b")]
pub mod L13b_hybrid;

/// Whitespace-only document formatter (`textDocument/formatting`).
pub mod format;

#[cfg(feature = "sampler")]
pub mod sampler;

use std::collections::{HashMap, HashSet};
use std::error::Error;

use client::{Client, ClientLike};
use dashmap::DashMap;
use log::debug;
use ls::LanguageServer;
use lsp_server::{ExtractError, Message, ProtocolError, Request, RequestId, Response};
// 注：semanticTokens/full·range 刻意不在请求分派里出现——capabilities 从未
// 声明该能力，trait 默认实现返回 Err，`?` 会把 main_loop 整个带崩（服务端
// 假死）。未声明的方法落到下方未识别请求分支处理。
use lsp_types::request::{CodeActionRequest, Completion, ExecuteCommand, Formatting, GotoDefinition, HoverRequest, InlayHintRequest, RangeFormatting, References, Rename};
use ropey::Rope;
use serde::{Deserialize, Serialize};
use smol_str::SmolStr;
use serde_json::Value;
use lsp_types::notification::{DidChangeTextDocument, DidCloseTextDocument, DidOpenTextDocument, DidSaveTextDocument, Notification};
// main_loop 的 method-first 分派按 `<Ty>::METHOD` 匹配方法名：请求侧的
// METHOD 关联常量由 `request::Request` trait 提供，须在作用域内。
use lsp_types::request::Request as _;
use lsp_types::{CancelParams, NumberOrString, *};
use crate::ls::Result;

use L13_namespace::pretty::pretty_tm;
use L13_namespace::parser::{parser, parser_with_macros, macros::MacroRule, MacroExpansionInfo};
use L13_namespace::parser::syntax::Decl;
use L13_namespace::{DeclTm, Infer, preprocess};
use L13_namespace::cxt::Cxt;
use crate::parser_lib::{Span, ToSpan};
use L13a_hybrid::parser::syntax::Decl as L13aDecl;
use L13a_hybrid::parser::MacroExpansionInfo as L13aMacroExpansionInfo;
use L13a_hybrid::parser::MacroRule as L13aMacroRule;

use std::sync::{Arc, Mutex, Condvar, mpsc};
use std::io::{self, BufRead, Write, stdin, stdout};
use std::thread;

// ---------------------------------------------------------------------------
// Fine-grained stage timing probe (perf diagnostics).
//
// Enabled by setting the environment variable TYPORT_PROFILE (any value).
// When enabled, `on_change` prints per-stage timings and the top-N slowest
// declarations to stderr; the existing `change/parser/infer` LOG lines are
// unchanged. When disabled, each `mark` costs one `Instant::now()` check
// that returns immediately, so normal output and tests are unaffected.
// ---------------------------------------------------------------------------
pub struct Prof {
    enabled: bool,
    stages: Vec<(String, f64)>,
    last: std::time::Instant,
    decls: Vec<(String, f64, u64, u64, u64, u64, u64)>,
}

impl Prof {
    pub fn new() -> Self {
        let enabled = std::env::var_os("TYPORT_PROFILE").is_some();
        if enabled {
            L13_namespace::FUNC_PROF
                .enabled
                .store(true, std::sync::atomic::Ordering::Relaxed);
        }
        Prof {
            enabled,
            stages: Vec::new(),
            last: std::time::Instant::now(),
            decls: Vec::new(),
        }
    }

    #[inline]
    pub fn mark(&mut self, name: &str) {
        if !self.enabled {
            return;
        }
        let now = std::time::Instant::now();
        let d = now.duration_since(self.last).as_secs_f64();
        self.last = now;
        self.stages.push((name.to_string(), d));
    }

    /// Record the elapsed time of one declaration's elaboration, plus the
    /// number of `force` / `eval` / `quote` / `unify` / `v_app` calls it made
    /// (hot-loop evidence).
    #[inline]
    pub fn decl(&mut self, label: String, secs: f64, force_calls: u64, eval_calls: u64, quote_calls: u64, unify_calls: u64, vapp_calls: u64) {
        if !self.enabled {
            return;
        }
        self.decls.push((label, secs, force_calls, eval_calls, quote_calls, unify_calls, vapp_calls));
    }

    pub fn report(&self, uri: &str, top_n: usize) {
        if !self.enabled {
            return;
        }
        eprintln!("[PROF] == {} ==", uri);
        for (name, d) in &self.stages {
            eprintln!("[PROF]   {:<26} {:>9.4} s", name, d);
        }
        let total: f64 = self.decls.iter().map(|(_, d, _, _, _, _, _)| d).sum();
        let mut sorted = self.decls.clone();
        sorted.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));
        eprintln!("[PROF]   {} decls, infer_loop total {:.4} s, top-{} slowest:", self.decls.len(), total, top_n);
        for (label, d, fc, ec, qc, uc, vc) in sorted.iter().take(top_n) {
            let pct = if total > 0.0 { 100.0 * d / total } else { 0.0 };
            eprintln!("[PROF]     {:>8.4} s ({:>5.1}%)  force{:>11} eval{:>9} quote{:>8} unify{:>7} vapp{:>8}  {}",
                d, pct, fc, ec, qc, uc, vc, label);
        }
        // Function-level breakdown (accumulated incl. nesting; read-and-reset).
        let fp = &L13_namespace::FUNC_PROF;
        eprintln!("[PROF]   -- function-level (accumulated, nesting included) --");
        let mut rows: Vec<(String, u64, u64)> = vec![
            ("check".into(), fp.check.0.swap(0, Ordering::Relaxed), fp.check.1.swap(0, Ordering::Relaxed)),
            ("infer_expr".into(), fp.infer_expr.0.swap(0, Ordering::Relaxed), fp.infer_expr.1.swap(0, Ordering::Relaxed)),
            ("check_universe".into(), fp.check_universe.0.swap(0, Ordering::Relaxed), fp.check_universe.1.swap(0, Ordering::Relaxed)),
            ("eval".into(), fp.eval.0.swap(0, Ordering::Relaxed), fp.eval.1.swap(0, Ordering::Relaxed)),
            ("force".into(), fp.force.0.swap(0, Ordering::Relaxed), fp.force.1.swap(0, Ordering::Relaxed)),
            ("v_app".into(), fp.v_app.0.swap(0, Ordering::Relaxed), fp.v_app.1.swap(0, Ordering::Relaxed)),
            ("quote".into(), fp.quote.0.swap(0, Ordering::Relaxed), fp.quote.1.swap(0, Ordering::Relaxed)),
            ("nf".into(), fp.nf.0.swap(0, Ordering::Relaxed), fp.nf.1.swap(0, Ordering::Relaxed)),
            ("unify".into(), fp.unify.0.swap(0, Ordering::Relaxed), fp.unify.1.swap(0, Ordering::Relaxed)),
            ("solve_multi_trait".into(), fp.solve_trait.0.swap(0, Ordering::Relaxed), fp.solve_trait.1.swap(0, Ordering::Relaxed)),
        ];
        rows.sort_by(|a, b| b.1.cmp(&a.1));
        for (name, ns, n) in rows {
            eprintln!("[PROF]     {:>8.4} s  {:>12} calls  {}", ns as f64 / 1e9, n, name);
        }
        // force() entry-value shape histogram.
        let shapes = ["Flex", "Rigid", "Decl", "Obj", "Lam", "Pi", "U", "LiteralType", "LiteralIntro", "Sum", "SumCase", "Match", "Call"];
        eprintln!("[PROF]   -- force() entry shapes --");
        for (i, name) in shapes.iter().enumerate() {
            let c = fp.force_shape[i].swap(0, Ordering::Relaxed);
            if c > 0 {
                eprintln!("[PROF]     {:>14} {:>12}", name, c);
            }
        }
    }
}

/// Short human-readable label for a declaration (used by the per-decl timing).
fn decl_label(t: &Decl) -> String {
    match t {
        Decl::Package { path } => format!(
            "package {}",
            path.iter().map(|p| p.data.as_str()).collect::<Vec<_>>().join(".")
        ),
        Decl::Import { prefix, names, wildcard } => {
            let names = if *wildcard {
                "*".to_string()
            } else {
                names.join(",")
            };
            format!("import {}.{{{}}}", prefix.join("."), names)
        }
        Decl::Def { name, .. } => format!("def {}", name.data),
        Decl::Println(e) => {
            let s: String = format!("{:?}", e).chars().take(60).collect();
            format!("println {}", s)
        }
        Decl::Enum { name, is_trait, .. } => format!(
            "{} {}",
            if *is_trait { "trait" } else { "enum" },
            name.data
        ),
        Decl::TraitDecl { name, .. } => format!("trait {}", name.data),
        Decl::ImplDecl { name, trait_name, .. } => {
            let n: String = format!("{:?}", name).chars().take(40).collect();
            format!("impl {} for {}", trait_name.data, n)
        }
        Decl::Derive { traits, decl } => {
            let t = traits.iter().map(|s| s.data.as_str()).collect::<Vec<_>>().join("+");
            format!("derive({}) {:.40}", t, decl_label(decl))
        }
        Decl::Class { name, .. } => format!("class {}", name.data),
    }
}

// 2. 定义传递给工作线程的任务包
struct AnalysisJob {
    uri: Url,
    text: String,
    version: Option<i32>,
}

/// Which elaboration engine backs the LSP analysis path.
///
/// `Reference` is the original `Infer`/`Cxt` engine (the correctness
/// baseline).  `Twin` is the bump-arena elaborator in
/// `L13_namespace::bump_spine_iter`.
///
/// **Stage 4 status** (docs/lsp-twin-wiring-2026-09.md §4): a file with no
/// `import` and no `package` is fully owned by the twin — it produces the
/// diagnostics, the observation tables and the decl exports itself, and the
/// reference per-decl infer loop is skipped.  Measured on the HDL workload
/// (09-hierarchy, release, steady state): **359 ms → 102 ms per kick (~3.5x)**,
/// with the one-time twin prelude prime moved to `load_prelude` (~3.3 s,
/// comparable to the reference's own startup prelude load).  Files that
/// import a project namespace, or declare one, still fall back to the
/// reference engine (the twin's replay only sees the prelude + the file).
///
/// **Default (2026-12-18)**: the LSP runs on L13a.  [`Engine::lsp_default`]
/// (the only constructor the server uses) returns `L13a` when
/// `TYPORT_LSP_ENGINE` is unset or unrecognized; explicit `reference` and
/// `twin` remain supported escape hatches (the VS Code extension passes the
/// value its `typort-hdl.cli-server.engine` setting resolved to, and its host
/// defaults are also L13a).  L13a has the L12 lineage + L13 surface/prelude
/// but no `package`/`import` layer yet, so cross-file projects should select
/// `reference` or `twin`.  The twin was the default from 2026-09-14 until
/// 2026-12-18; after the 2026-09-10 arena compaction it cost ~429 MB steady /
/// ~730 MB peak vs ~200 MB for the reference's Rc cache.  Both engines stay
/// compiled and selectable; the twin keeps its automatic reference fallback
/// for files with imports or packages.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Engine {
    Reference,
    Twin,
    /// L13a（L12 血统 + L13 表面/prelude 回移植）参考实现，逐文件克隆 prelude
    /// 状态在 user 源上跑；观察面 / 诊断 / 宏展开由 `lib.rs` 的 L13a 路径发布。
    L13a,
}

impl Engine {
    /// The engine the LSP server starts on.  `reference` / `twin` explicitly
    /// select those engines; unset (or any other value) keeps the L13a
    /// default.  The CLI / emit / tutorial paths use the same policy through
    /// [`Engine::cli_default`] (they no longer default to the sealed Reference
    /// engine — see that method's note).
    pub fn lsp_default() -> Engine {
        Self::lsp_engine_for_env(std::env::var("TYPORT_LSP_ENGINE").ok().as_deref())
    }

    /// The engine the CLI / emit / tutorial paths start on: **L13a unless
    /// `TYPORT_LSP_ENGINE` explicitly selects `reference` or `twin`** —
    /// [`Engine::lsp_default`]'s policy, applied to the command-line tools.
    ///
    /// This is a deliberate policy change (2026-12-26): those paths used to
    /// construct `Backend::new` -> [`Engine::from_env`], whose unset default is
    /// the **sealed** Reference engine. Today's `ModuleDef.CoreCtl` payloads
    /// trip the reference `lvl2ix` guard (`eval_budget::DanglingLevel`) on
    /// designs L13a elaborates fine — measured on `examples/hdl/12-memory.typort`
    /// `memWriteRead` (8-bit / 64-word `memUInt` + `write` + `readSync`):
    /// default `typort build` panicked, `TYPORT_LSP_ENGINE=l13a` built it.
    /// The Reference engine stays reachable by explicitly setting
    /// `TYPORT_LSP_ENGINE=reference`; `twin` as before.
    pub fn cli_default() -> Engine {
        Self::lsp_engine_for_env(std::env::var("TYPORT_LSP_ENGINE").ok().as_deref())
    }

    /// Pure part of [`Engine::lsp_default`], split out so the env-string →
    /// engine mapping can be unit-tested without mutating the process env.
    fn lsp_engine_for_env(value: Option<&str>) -> Engine {
        match value {
            Some(v) if v.eq_ignore_ascii_case("reference") => Engine::Reference,
            Some(v) if v.eq_ignore_ascii_case("twin") => Engine::Twin,
            _ => Engine::L13a,
        }
    }

    /// Read an explicitly configured engine (`TYPORT_LSP_ENGINE`).  `twin` and
    /// `l13a` select those engines; anything else (including unset/empty)
    /// selects the reference engine, so a typo can never silently switch
    /// engines.  This remains the general-purpose constructor's default
    /// ([`Backend::new`]) — a bare `cargo test` stays on the reference engine.
    /// The **CLI / emit / tutorial** paths do NOT use this policy: they construct
    /// their backend with [`Engine::cli_default`] (L13a unless explicitly
    /// overridden), see [`Backend::new`]'s note.
    /// The twin guard suites do **not** come through here: they call
    /// [`Backend::new_with_engine`] with an explicit `Engine::Twin`
    /// (`tests/twin_engine_tests.rs`, `tests/twin_engine_bench.rs`; no suite
    /// sets the variable), so this constructor's `twin` / `l13a` branches stay
    /// without direct env coverage ([`Engine::lsp_default`]'s pure mapping is
    /// covered by `engine_default_tests`).
    ///
    /// **Still used by** [`Backend::new`] (`typort stats`, tutorial-less
    /// embedding and the `l13-ref` test surface) and by anything that needs the
    /// historical `TYPORT_LSP_ENGINE=twin|l13a`-else-reference mapping. The
    /// emit/build/test pipelines use [`Engine::cli_default`] instead.
    /// **Not used by** `typort check`: it runs [`Backend::on_change`], a
    /// reference-only pipeline with no `self.engine` dispatch, so it constructs
    /// its backend with `Engine::Reference` explicitly — setting the variable
    /// there would only pay the twin prelude prime (~1.8–2.0 s) for no effect.
    pub fn from_env() -> Engine {
        match std::env::var("TYPORT_LSP_ENGINE") {
            Ok(v) if v.eq_ignore_ascii_case("twin") => Engine::Twin,
            Ok(v) if v.eq_ignore_ascii_case("l13a") => Engine::L13a,
            _ => Engine::Reference,
        }
    }
}

/// Human-readable, **actionable** description of a caught panic payload.
///
/// The engine guard payloads are typed (`eval_budget::{DanglingLevel,
/// ElabTimeout, NatChainOverflow}`), so a bare "worker thread panicked" /
/// "unknown panic" at a process boundary is uninformative: it names neither the
/// guard that fired nor what to do.  This helper is shared by the CLI worker join
/// (`src/bin/cli.rs`) and the LSP main-loop boundary so both surfaces say the
/// same thing.
///
/// The `DanglingLevel` arm is the 2026-12-26 CLI regression: the **sealed
/// Reference** engine's `lvl2ix` guard fired while elaborating a design that
/// L13a builds fine (measured on `12-memory`'s `memWriteRead`).  The build/emit/
/// test commands now default to L13a ([Engine::cli_default]), so the hint points
/// at the engine selection.
pub fn describe_panic_payload(payload: &(dyn std::any::Any + Send)) -> String {
    use L13_namespace::eval_budget::{DanglingLevel, ElabTimeout, NatChainOverflow};
    if let Some(d) = payload.downcast_ref::<DanglingLevel>() {
        format!(
            "engine guard tripped: dangling elaboration-time level (eval_budget::DanglingLevel {{ ctx: {}, lvl: {} }}) — an elaboration-time variable from an outer scope leaked into a quote, which this engine refuses to print (guard `lvl2ix`, src/L13_namespace/mod.rs). The build/emit/test commands default to the L13a engine and do not hit this guard on designs it supports: unset TYPORT_LSP_ENGINE (default L13a) or set TYPORT_LSP_ENGINE=l13a and re-run. The sealed Reference engine stays selectable for comparison only (TYPORT_LSP_ENGINE=reference) and is known to hit this guard on today's ModuleDef.CoreCtl payloads. Root cause: docs/l13-typeclass-instance-nat-param-bug.md; policy + evidence: docs/emit-core-printer.md.",
            d.ctx, d.lvl
        )
    } else if payload.downcast_ref::<ElabTimeout>().is_some() {
        "engine guard tripped: evaluation time budget exhausted (eval_budget::ElabTimeout) — a non-terminating definition or a very large elaboration. Raise an explicit budget (`typort check --max-infer-ms <N>`) or narrow the file; the guard exists so a hang never freezes a resident LSP (src/L13_namespace/eval_budget.rs).".to_string()
    } else if let Some(o) = payload.downcast_ref::<NatChainOverflow>() {
        format!(
            "engine guard tripped: native Nat chain expansion exceeded the memory limit (eval_budget::NatChainOverflow {{ k: {}, limit: {} }}) — a `Nat` literal/arithmetic result is too large to expand safely; reduce the constant (limit: src/L13_namespace/eval_budget.rs).",
            o.k, o.limit
        )
    } else if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "non-string panic payload (no message)".to_string()
    }
}

/// One file's parse products: `(decls, parse_errs, macro exports, expansions)`.
///
/// Both engines run the *same* `parser_with_macros` call with the same macro
/// table and `path_id`, so this is parsed once per kick and handed to whichever
/// engine ends up owning the file — `parse_errs` are byte-identical by
/// construction and therefore never a reason to fall back.
type ParsedFile = (
    Vec<Decl>,
    Vec<L13_namespace::parser::IError>,
    std::collections::HashMap<String, Vec<MacroRule>>,
    Vec<MacroExpansionInfo>,
);

/// Owned, engine-independent observation snapshot for one file (stage-0
/// contract of the wiring doc): the three tables the hover / goto /
/// completion / inlay handlers read, stored as owned strings/spans so the
/// twin's bump arena may die before the request arrives.
#[derive(Clone, Default)]
pub struct ObserveSnapshot {
    pub hover: Vec<(Span<()>, Span<()>, String)>,
    pub completion: Vec<(Span<()>, SmolStr)>,
    pub inlay: Vec<(u32, String)>,
}

/// L13a 引擎每文件的 owned 观察面 + 定义名字旁表（结果不依赖 live Infer）。
#[derive(Clone, Default)]
pub struct L13aFileSnapshot {
    pub observe: ObserveSnapshot,
    /// 定义 span 三元组 → 最短展示名（hover 定义面板用；locals 不在表里）。
    pub defs: HashMap<(u32, u32, u32), String>,
}

impl L13aFileSnapshot {
    pub fn hover_entry_at(
        &self,
        path_id: u32,
        offset: usize,
    ) -> Option<&(Span<()>, Span<()>, String)> {
        self.observe.hover_entry_at(path_id, offset)
    }
}

/// Resident twin prelude checkpoint for the LSP observation path (stage 3b).
/// The twin elaborator's `Bump` is `!Sync` and the LSP drains analysis jobs
/// on a single thread, so the resident lives in a thread-local rather than a
/// `Backend` field.  The two engines' prelude shapes (HDL vs core-only) must
/// not share a checkpoint, hence the `include_hdl` key.
struct TwinResident {
    include_hdl: bool,
    tycker: L13_namespace::bump_spine_iter::Tycker,
}

thread_local! {
    static TWIN_RESIDENT: std::cell::RefCell<Option<TwinResident>> =
        const { std::cell::RefCell::new(None) };
}

// ── 求值预算默认值（docs/l13-quirks-analysis-2026-10.md §4 R2/R3）──
// observe_user 只吃用户文件（prelude 已 prime），合法文件毫秒级完成，
// 10s 是百倍余量；参考版整文件 20s 同理。Env 可覆盖：TWIN_OBSERVE_
// BUDGET_MS / LSP_INFER_BUDGET_MS。CLI --max-infer-ms 走 scope（外层），
// 优先级高于这里的 scope_default 默认。

fn env_budget_ms(key: &str, default: u64) -> u64 {
    std::env::var(key).ok().and_then(|s| s.parse().ok()).unwrap_or(default)
}

fn twin_observe_budget_ms() -> u64 {
    static V: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *V.get_or_init(|| env_budget_ms("TWIN_OBSERVE_BUDGET_MS", 10_000))
}

fn on_change_budget_ms() -> u64 {
    static V: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *V.get_or_init(|| env_budget_ms("LSP_INFER_BUDGET_MS", 20_000))
}


impl ObserveSnapshot {
    /// Same rule as `Infer::hover_entry_at` / `Machine::hover_entry_at`: the
    /// smallest span on `path_id` containing `offset` wins.
    pub fn hover_entry_at(
        &self,
        path_id: u32,
        offset: usize,
    ) -> Option<&(Span<()>, Span<()>, String)> {
        self.hover
            .iter()
            .filter(|x| x.0.path_id == path_id)
            .filter(|x| x.0.contains(offset))
            .min_by_key(|x| x.0.end_offset - x.0.start_offset)
    }
}

/// Explicit formatter settings (all optional), from the client's
/// `initializationOptions.format`. See [`Backend::apply_initialization_options`].
#[derive(Clone, Copy, Debug, Default, Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct FormatSettings {
    pub indent_width: Option<usize>,
    pub use_tabs: Option<bool>,
    pub max_blank_lines: Option<usize>,
    pub max_bytes: Option<usize>,
}

// 3. 修改 Backend 结构
pub struct Backend<C: ClientLike + Send + Sync + 'static> {
    pub client: C,
    pub ast_map: DashMap<String, Vec<Decl>>,
    pub type_map: DashMap<String, Vec<DeclTm>>,
    pub document_map: DashMap<String, Rope>,
    pub document_id: DashMap<String, u32>,
    /// 单调递增的 `path_id` 分配器（`0` 起，从不回收）。原先新 id 取
    /// `document_id.len()`；`did_close` 开始删条目后 `len()` 会与仍存活的
    /// id 撞车，必须换成独立计数器（见 [`Self::next_path_id`]）。
    next_path_id: AtomicU32,
    /// Full document text for incremental sync (maintained on the LSP server
    /// thread). 存 `Rope` 而非 `String`：增量编辑直接在 rope 上做
    /// （position→offset 转换本就要 rope），省掉旧实现每键击两次全卷
    /// 拷贝（String→Rope 重建 + 写回 Rope→String）。
    pub document_buffers: Mutex<HashMap<String, Rope>>,
    /// Explicit formatter settings from
    /// `InitializeParams.initialization_options` (`{"format": {...}}`).
    /// `None` fields fall back to the per-request `FormattingOptions`.
    pub format_settings: Mutex<FormatSettings>,
    pub hover_table: DashMap<String, Infer>,
    /// Twin-engine observation snapshots (per-file hover/completion/inlay),
    /// populated only when `engine == Engine::Twin`.  Kept separate from
    /// `hover_table` so the reference path stays byte-identical and the guard
    /// suites that read `Infer` internals keep compiling.
    pub twin_tables: DashMap<String, ObserveSnapshot>,
    /// uri -> why the twin declined to own the file on its last kick
    /// (`Engine::Twin` only).  Purely diagnostic: the LSP logs one line per
    /// decline (mirroring the per-kick `change:` lines) and tests / tools can
    /// ask via [`Self::twin_fallback_reason`].  Before this existed the
    /// fallback was silent — the output channel named the engine only at
    /// startup, so "which engine actually ran this file" could not be answered
    /// at runtime.
    pub twin_fallback: DashMap<String, String>,
    /// URIs whose HDL self-check gate has fired at least once.  For these the
    /// twin's diagnostics are discarded on every kick, so the twin pass is pure
    /// waste: later kicks go straight to the reference path (which always
    /// publishes — correctness is unaffected, only speed is).  Cleared when the
    /// file is closed, so re-opening re-probes.
    pub twin_gate_distrusted: DashMap<String, ()>,
    /// L13a 引擎的每文件观察快照 + 定义名旁表。
    pub l13a_tables: DashMap<String, L13aFileSnapshot>,
    /// L13a 常驻 prelude 状态（首次 load_prelude 时装载，之后每文件克隆）。
    l13a_prelude: Mutex<Option<L13a_hybrid::prelude::L13aPreludeState>>,
    /// prelude 定义的 (path_id, start, end) -> 最短名 共享旁表（装载一次，所有用户文件共用，
    /// 不再在每个文件每次按键的 defs 里重复拷贝几千条 prelude 条目）。
    l13a_prelude_defs: Mutex<Option<std::sync::Arc<HashMap<(u32, u32, u32), String>>>>,
    /// L13a 引擎的全局宏表（prelude 导出 + 打开文件导出；LSP 解析用同一张）。
    l13a_macros: Mutex<rustc_hash::FxHashMap<String, Rc<Vec<L13aMacroRule>>>>,
    /// Which elaborator backs the analysis path (see [`Engine`]).
    pub engine: Engine,
    /// Parsed prelude decls for the twin engine (shared, parse-once per
    /// process).  `None` until `load_prelude` runs in twin mode.
    twin_prelude: Mutex<Option<L13_namespace::PreludeParse>>,
    pub quickfix_map: DashMap<String, HashMap<String, Vec<Box<dyn Fn() -> Option<String>>>>>,
    /// Exported macros accumulated across all files (keyed by macro name)
    pub exported_macros: DashMap<String, Vec<MacroRule>>,
    /// uri -> macro names the file exports, so `exported_macros` can be
    /// cleaned up when a file closes or fails to parse (G5/G8).
    pub file_macros: DashMap<String, HashSet<String>>,
    /// Macro expansion data collected during parsing (keyed by URI)
    pub macro_expansion_map: DashMap<String, Vec<MacroExpansionInfo>>,
    /// uri -> decl keys the file wrote into the global cxt (for incremental rebuild)
    pub file_symbols: DashMap<String, HashSet<String>>,
    /// uri -> inherent-impl namespace entries (type Arc ptr, type name) the file
    /// merged into the global cxt.namespace, for removal on close/edit.
    pub file_namespace_regs: DashMap<String, Vec<(usize, SmolStr)>>,
    /// uri -> namespaces the file imports (its dependencies)
    pub file_deps: DashMap<String, HashSet<String>>,
    /// uri -> the package namespaces the file declares (ALL `package` decls;
    /// a file may declare several, G3)
    pub file_namespaces: DashMap<String, HashSet<String>>,
    /// namespace -> files that provide it (declare `package ns`)
    pub ns_providers: DashMap<String, HashSet<String>>,
    /// namespace -> files that depend on it (import it)
    pub ns_dependents: DashMap<String, HashSet<String>>,
    // 状态标记和条件变量
    processing_uris: DashMap<String, bool>, // URI -> 正在被 worker 处理
    pending_uris: DashMap<String, bool>,     // URI -> 已排队等待处理（在 worker 启动前就标记）
    // 信号机制：mpsc 通道任务队列
    job_sender: mpsc::Sender<AnalysisJob>,
    // Worker 线程的接收端（在 spawn_worker 时取出使用）
    job_receiver: Mutex<Option<mpsc::Receiver<AnalysisJob>>>,
    // 处理完成的信号
    processed_signal: Arc<(Mutex<HashMap<String, bool>>, Condvar)>,
    /// Track cancelled request IDs from $/cancelRequest
    cancelled_requests: Mutex<HashSet<RequestId>>,

    infer: Arc<Mutex<Infer>>,
    cxt: Arc<Mutex<Cxt>>,

    /// Timing data: (uri, parser_secs, infer_secs, change_secs)
    pub timings: Mutex<Vec<(String, f64, f64, f64)>>,
}

impl<C: ClientLike + Send + Sync + 'static> Backend<C> {
    /// General-purpose constructor: [`Engine::from_env`] — the reference engine
    /// unless `TYPORT_LSP_ENGINE` explicitly maps `twin` / `l13a` (so a bare
    /// `cargo test` and the `l13-ref` package/import suite stay on the reference
    /// engine).  The **CLI / emit / tutorial** paths do not use it: they call
    /// [`Backend::new_with_engine`] with [`Engine::cli_default`], which defaults
    /// to **L13a** — the sealed Reference engine panics (`lvl2ix` /
    /// `eval_budget::DanglingLevel`) on today's `ModuleDef.CoreCtl` payloads for
    /// designs L13a elaborates (docs/emit-core-printer.md).
    pub fn new(client: C) -> Arc<Self> {
        Self::new_with_engine(client, Engine::from_env())
    }

    /// Construct a Backend with an explicit engine (the LSP server, tests /
    /// embedding).
    pub fn new_with_engine(client: C, engine: Engine) -> Arc<Self> {
        let ast_map = Default::default();
        let type_map = Default::default();
        let document_map = Default::default();
        let document_id = Default::default();
        let hover_table = Default::default();

        let processed_signal = Arc::new((Mutex::new(HashMap::new()), Condvar::new()));
        let infer = Infer::new();
        let cxt = Cxt::new(&infer);
        let timings = Mutex::new(Vec::new());

        let (tx, rx) = mpsc::channel::<AnalysisJob>();

        let ret = Arc::new(Backend {
            client,
            ast_map,
            type_map,
            document_map,
            document_id,
            next_path_id: AtomicU32::new(0),
            document_buffers: Mutex::new(HashMap::new()),
            format_settings: Mutex::new(FormatSettings::default()),
            hover_table,
            twin_tables: DashMap::new(),
            twin_fallback: DashMap::new(),
            twin_gate_distrusted: DashMap::new(),
            l13a_tables: DashMap::new(),
            l13a_prelude: Mutex::new(None),
            l13a_prelude_defs: Mutex::new(None),
            l13a_macros: Mutex::new(Default::default()),
            engine,
            twin_prelude: Mutex::new(None),
            quickfix_map: DashMap::new(),
            exported_macros: DashMap::new(),
            file_macros: DashMap::new(),
            macro_expansion_map: DashMap::new(),
            file_symbols: DashMap::new(),
            file_namespace_regs: DashMap::new(),
            file_deps: DashMap::new(),
            file_namespaces: DashMap::new(),
            ns_providers: DashMap::new(),
            ns_dependents: DashMap::new(),
            processing_uris: DashMap::new(),
            pending_uris: DashMap::new(),
            job_sender: tx,
            job_receiver: Mutex::new(Some(rx)),
            processed_signal,
            cancelled_requests: Mutex::new(HashSet::new()),
            infer: Arc::new(Mutex::new(infer)),
            cxt: Arc::new(Mutex::new(cxt)),
            timings,
        });
        ret
    }

    /// 分配一个**单调递增、从不回收**的 `path_id`（文档 id）。原实现用
    /// `document_id.len()` 当新 id：那时条目只增不删，`len()` 恰好等于
    /// 「下一个 id」；`did_close` 开始删除条目后 `len()` 会与**仍存活**的
    /// 条目撞车（两个文档共用 path_id，hover / goto 的 `path_id` 过滤和
    /// 「id 反查 URI」都会取错文件），因此改成独立计数器。
    fn next_path_id(&self) -> u32 {
        self.next_path_id.fetch_add(1, Ordering::Relaxed)
    }

    /// Core hover logic shared by the LSP trait handler and tests: resolve
    /// `position` in `uri` to rust-analyzer-style markdown panels —
    /// definition signature first, then the hovered expression's own type.
    pub fn hover_at(&self, uri: &Url, position: Position) -> Option<Hover> {
        let uri = normalize_builtin_uri(uri);
        let rope = self.document_map.get(uri.as_str())?;
        let id = self.document_id.get(uri.as_str()).map(|x| *x)?;
        let offset = position_to_offset(position, &rope)?;
        // rust-analyzer-style panels: definition signature first, then the
        // hovered expression's own type.
        let make_hover = |range_span: Span<()>, def_block: Option<String>, type_str: String| {
            let mut value = if let Some(d) = def_block {
                d
            } else {
                Self::hover_code_block(&type_str)
            };
            Some(Hover {
                contents: HoverContents::Markup(MarkupContent {
                    kind: MarkupKind::Markdown,
                    value,
                }),
                range: Some(Range::new(
                    offset_to_position(range_span.start_offset as usize, &rope)?,
                    offset_to_position(range_span.end_offset as usize, &rope)?,
                )),
            })
        };
        if self.engine == Engine::L13a {
            let (span, def_span, type_str) = self.hover_entry_owned(uri.as_str(), id, offset)?;
            let def_block = self.l13a_def_name(uri.as_str(), &def_span).map(|name| {
                let mut out = Self::hover_code_block(&format!("{name} : {type_str}"));
                if let Some(docs) = self.hover_doc_text(&def_span) {
                    out.push_str("\n\n");
                    out.push_str(&Self::render_doc_text(&docs));
                }
                out
            });
            return make_hover(span, def_block, type_str);
        }
        let semantic = self.type_map.get(uri.as_str())?;
        semantic.iter()
            .flat_map(|x| match x {
                DeclTm::Def { name, typ_pretty, .. } => Some((name, typ_pretty)),
                _ => None
            })
            .find(|x| x.0.contains(offset))
            .and_then(|x| {
                let def_span = x.0.to_span();
                make_hover(def_span, self.hover_def_block(&def_span), x.1.clone())
            })
            .or_else(|| {
                self.hover_entry_owned(uri.as_str(), id, offset)
                    .and_then(|(span, def_span, type_str)| {
                        make_hover(span, self.hover_def_block(&def_span), type_str)
                    })
            })
    }

    /// L13a 引擎的定义名旁表查询（本文件 O(1) -> 共享 prelude 表 O(1)；locals 不在 decl_spans 里）。
    /// 旧实现遍历所有打开文件的 DashMap l13a_tables 逐表扫，hover 热路径成本高且跨文件撞 span。
    fn l13a_def_name(&self, uri_str: &str, def_span: &Span<()>) -> Option<String> {
        let key = (def_span.path_id, def_span.start_offset, def_span.end_offset);
        if let Some(s) = self.l13a_tables.get(uri_str) {
            if let Some(n) = s.defs.get(&key) {
                return Some(n.clone());
            }
        }
        if let Some(pd) = self.l13a_prelude_defs.lock().unwrap().as_ref() {
            return pd.get(&key).cloned();
        }
        None
    }

    /// Engine-appropriate per-file hover entry at `offset`: the twin
    /// observation snapshot when running twin, else the reference `Infer`.
    /// Only the single winning entry is cloned, so the frequent hover request
    /// stays cheap.
    fn hover_entry_owned(
        &self,
        uri: &str,
        path_id: u32,
        offset: usize,
    ) -> Option<(Span<()>, Span<()>, String)> {
        if self.engine == Engine::L13a {
            let s = self.l13a_tables.get(uri)?;
            return s
                .hover_entry_at(path_id, offset)
                .map(|(a, b, c)| (*a, *b, c.clone()));
        }
        if self.engine == Engine::Twin {
            if let Some(s) = self.twin_tables.get(uri) {
                if let Some((a, b, c)) = s.hover_entry_at(path_id, offset) {
                    return Some((*a, *b, c.clone()));
                }
                // Twin snapshot exists but has no entry here: fall through to
                // the reference table (kept in sync while both engines run).
            }
        }
        self.hover_table
            .get(uri)
            .and_then(|x| x.hover_entry_at(path_id, offset).map(|(a, b, c)| (*a, *b, c.clone())))
    }

    /// Public engine-routed full hover table (see [`Self::hover_entries_owned`]).
    pub fn hover_entries(&self, uri: &str) -> Vec<(Span<()>, Span<()>, String)> {
        self.hover_entries_owned(uri).unwrap_or_default()
    }

    /// Engine-appropriate full hover table for `uri` (owned).  Used by goto /
    /// references, which need to scan every entry rather than a single
    /// winner; hover itself uses [`Self::hover_entry_owned`].
    fn hover_entries_owned(&self, uri: &str) -> Option<Vec<(Span<()>, Span<()>, String)>> {
        self.with_hover_entries(uri, |t| t.to_vec())
    }

    /// **借用式**访问整张 hover 表：只做一次 `DashMap` 读锁，不克隆任何条目。
    ///
    /// 为什么需要它：goto / references / inlay 都要扫全表，而克隆整表的成本是
    /// 纯拷贝（实测 1599 条 57.5 µs vs 借用扫 0.77 µs，**74×**；25609 条 1084.8 µs
    /// vs 13.9 µs）。让调用方在闭包里扫完再走，就只付扫描的钱。
    ///
    /// 闭包内部**不得**调用会写 `hover_table` 的方法（`DashMap` 读锁重入会死锁）。
    fn with_hover_entries<R>(
        &self,
        uri: &str,
        f: impl FnOnce(&[(Span<()>, Span<()>, String)]) -> R,
    ) -> Option<R> {
        if self.engine == Engine::L13a {
            return self
                .l13a_tables
                .get(uri)
                .map(|s| f(&s.observe.hover));
        }
        if self.engine == Engine::Twin {
            if let Some(s) = self.twin_tables.get(uri) {
                return Some(f(&s.hover));
            }
        }
        self.hover_table.get(uri).map(|x| f(&x.hover_table))
    }

    /// 借用式 inlay 表（同 [`Self::with_hover_entries`]）。
    fn with_inlay_entries<R>(&self, uri: &str, f: impl FnOnce(&[(u32, String)]) -> R) -> Option<R> {
        if self.engine == Engine::L13a {
            return self
                .l13a_tables
                .get(uri)
                .map(|s| f(&s.observe.inlay));
        }
        if self.engine == Engine::Twin {
            if let Some(s) = self.twin_tables.get(uri) {
                return Some(f(&s.inlay));
            }
        }
        self.hover_table.get(uri).map(|x| f(&x.inlay_hint_table))
    }

    /// 借用式 completion 表（同 [`Self::with_hover_entries`]）。
    fn with_completion_entries<R>(
        &self,
        uri: &str,
        f: impl FnOnce(&[(Span<()>, SmolStr)]) -> R,
    ) -> Option<R> {
        if self.engine == Engine::L13a {
            return self
                .l13a_tables
                .get(uri)
                .map(|s| f(&s.observe.completion));
        }
        if self.engine == Engine::Twin {
            if let Some(s) = self.twin_tables.get(uri) {
                return Some(f(&s.completion));
            }
        }
        self.hover_table.get(uri).map(|x| f(&x.completion_table))
    }

    /// Engine-appropriate completion table for `uri` (owned).  `None` when no
    /// successful analysis exists (parse error), matching the reference
    /// `hover_table` guard.
    fn completion_entries_owned(&self, uri: &str) -> Option<Vec<(Span<()>, SmolStr)>> {
        if self.engine == Engine::L13a {
            return self
                .l13a_tables
                .get(uri)
                .map(|s| s.observe.completion.clone());
        }
        if self.engine == Engine::Twin {
            if let Some(s) = self.twin_tables.get(uri) {
                return Some(s.completion.clone());
            }
        }
        self.hover_table.get(uri).map(|x| x.lsp_completion())
    }

    /// Engine-appropriate inlay table for `uri` (owned).
    fn inlay_entries_owned(&self, uri: &str) -> Option<Vec<(u32, String)>> {
        if self.engine == Engine::L13a {
            return self
                .l13a_tables
                .get(uri)
                .map(|s| s.observe.inlay.clone());
        }
        if self.engine == Engine::Twin {
            if let Some(s) = self.twin_tables.get(uri) {
                return Some(s.inlay.clone());
            }
        }
        self.hover_table.get(uri).map(|x| x.lsp_inlay())
    }

    /// Engine-routed hover entry at `offset` (rendered type string), the same
    /// entry `hover_at` would pick.  Public surface for tests/tools so guard
    /// suites do not reach into the reference `hover_table` directly (which
    /// is empty under twin ownership).
    pub fn hover_type_at(&self, uri: &str, offset: usize) -> Option<String> {
        self.resolved_hover_entry(uri, offset).map(|(_, _, s)| s)
    }

    /// Engine-routed winning hover entry `(range_span, def_span, rendered)`
    /// at `offset` — the full entry, not just the type string.
    pub fn resolved_hover_entry(
        &self,
        uri: &str,
        offset: usize,
    ) -> Option<(Span<()>, Span<()>, String)> {
        let id = self.document_id.get(uri).map(|x| *x)?;
        self.hover_entry_owned(uri, id, offset)
    }

    /// Engine-appropriate hover tables across every open file, as
    /// `(uri, entries)`.  Used by cross-file references: twin snapshots take
    /// precedence per file, with the reference table as the fallback for
    /// files the twin did not (yet) observe.
    fn all_hover_tables_owned(&self) -> Vec<(String, Vec<(Span<()>, Span<()>, String)>)> {
        let mut out: Vec<(String, Vec<(Span<()>, Span<()>, String)>)> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        if self.engine == Engine::L13a {
            for e in self.l13a_tables.iter() {
                out.push((e.key().clone(), e.value().observe.hover.clone()));
            }
            return out;
        }
        if self.engine == Engine::Twin {
            for e in self.twin_tables.iter() {
                out.push((e.key().clone(), e.value().hover.clone()));
                seen.insert(e.key().clone());
            }
        }
        for e in self.hover_table.iter() {
            if !seen.contains(e.key().as_str()) {
                out.push((e.key().clone(), e.value().lsp_surface().hover));
            }
        }
        out
    }

    /// One markdown code block for a hover panel.  Very long content is
    /// truncated (rust-analyzer-style `…`) so a runaway normalized type
    /// cannot flood the popup.
    pub fn hover_code_block(body: &str) -> String {
        const MAX_CHARS: usize = 600;
        const MAX_LINES: usize = 12;
        let over_chars = body.len() > MAX_CHARS;
        let over_lines = body.lines().count() > MAX_LINES;
        let mut text = if over_chars {
            let mut end = MAX_CHARS;
            while !body.is_char_boundary(end) {
                end -= 1;
            }
            body[..end].to_string()
        } else if over_lines {
            body.lines().take(MAX_LINES).collect::<Vec<_>>().join("\n")
        } else {
            body.to_string()
        };
        if over_chars || over_lines {
            text.push_str(" …");
        }
        format!("```typort\n{text}\n```")
    }

    /// Definition panel for a hover entry: resolve the entry's definition
    /// span (the name token of the targeted declaration) against the global
    /// decl table and render `<fq-name> : <pretty type>` as a typort code
    /// block.  The decl table stores each declaration's name-token span, so
    /// an exact span match identifies the declaration; auto-import aliases
    /// may duplicate a span, in which case the shortest (least qualified)
    /// key wins.  Locals have no global decl, so hovering them yields no
    /// panel (type-only hover).
    ///
    /// A sum type's name span is also shared by its synthesized `.mk`
    /// constructor(s) (struct/trait `mk` reuses the type's name token, and a
    /// trait may even register a bare `mk` alias), so the tie-break prefers
    /// the key whose term is a `Tm::Sum` — the type itself — over a
    /// constructor key.  Otherwise a plain `Name : Type 0` panel wins and
    /// the member list would never render.
    ///
    /// `///` doc-comment lines immediately above the declaration are
    /// appended below the signature (rust-analyzer-style: docs after the
    /// item, rendered as markdown — not inside the code block).
    pub fn hover_def_block(&self, def_span: &Span<()>) -> Option<String> {
        let cxt = self.cxt.lock().unwrap();
        // A key names a sum type when its term (λ-chain unwrapped) is a
        // `Tm::Sum`.  Constructors (`Name.Name.mk`, bare `mk`) are Pi chains.
        let is_sum = |tm: &Rc<L13_namespace::Tm>| -> bool {
            let mut cur = tm.clone();
            while let L13_namespace::Tm::Lam(_, _, b) = cur.as_ref() {
                cur = b.clone();
            }
            matches!(cur.as_ref(), L13_namespace::Tm::Sum(..))
        };
        let mut best: Option<(&SmolStr, &Rc<L13_namespace::Tm>, &str)> = None;
        for (k, e) in cxt.decl.iter() {
            let s = &e.0;
            if s.path_id == def_span.path_id
                && s.start_offset == def_span.start_offset
                && s.end_offset == def_span.end_offset
            {
                let better = match best {
                    None => true,
                    Some((bk, btm, _)) => {
                        let k_sum = is_sum(&e.1);
                        let b_sum = is_sum(btm);
                        match (b_sum, k_sum) {
                            // A constructor key loses to the type itself.
                            (false, true) => true,
                            (true, false) => false,
                            // Same kind: shortest (least qualified) key wins.
                            _ => (k.len(), k.as_str()) < (bk.len(), bk.as_str()),
                        }
                    }
                };
                if better {
                    // e.6 is the def-site `typ_pretty` rendering: computed with
                    // the elaboration context's own names at declaration time.
                    // The raw Tm (e.3) can embed AppPruning(Meta, pr) whose
                    // pruning is deeper than any display-side name list, so it
                    // is only a fallback for entries without a stored rendering
                    // (builtin prims, forward decls).
                    best = Some((k, &e.1, e.6.as_str()));
                }
            }
        }
        let (key, tm, ty_pretty) = best?;
        // Sum types (enum/struct/trait): render the members, rust-analyzer
        // style, instead of a bare `Name : Type 0`.
        let mut out = if let Some(def) =
            L13_namespace::pretty_sum_definition(key, tm, &cxt.decl)
        {
            Self::hover_code_block(&def)
        } else {
            let rendered = if ty_pretty.is_empty() {
                pretty_tm(0, crate::list::List::new(), tm)
            } else {
                ty_pretty.to_string()
            };
            Self::hover_code_block(&format!("{} : {}", key, rendered))
        };
        if let Some(docs) = self.hover_doc_text(def_span) {
            out.push_str("\n\n");
            out.push_str(&Self::render_doc_text(&docs));
        }
        Some(out)
    }

    /// Consecutive `///` doc-comment lines immediately above `def_span`
    /// (a declaration's name token), extracted from the defining document's
    /// text.  A blank or non-doc line stops the scan; the declaration's own
    /// line (`def foo...`) is skipped so a bare `def` prefix cannot break
    /// adjacency.  Works cross-file and into the prelude because both live
    /// in `document_map`.  Returns the doc body with the `///` markers and
    /// one leading space stripped, lines joined by `\n`.
    fn hover_doc_text(&self, def_span: &Span<()>) -> Option<String> {
        let uri = self.document_id.iter()
            .find(|e| *e.value() == def_span.path_id)
            .map(|e| e.key().clone())?;
        let rope = self.document_map.get(uri.as_str())?;
        // A def span that points outside this document (e.g. a macro
        // transcription token whose span lives in the macro RULE source)
        // must not be sliced against the document rope — bail out.
        if def_span.start_offset as usize > rope.len_bytes() {
            return None;
        }
        // 旧实现拷贝声明前的整个文档前缀（百 KB 文件里 def 在尾部时每次
        // hover 白拷全文）；而 extract_doc_prefix 只消费紧邻的连续 `///` 行。
        // 改取声明上方至多 DOC_WINDOW_LINES 个完整行的小窗口：窗口首行不是
        // doc 行 ⇒ 真实 doc 段必然整个落在窗口内，结果与全量扫描逐字节一致；
        // 首行仍是 doc 行（>64 行的超长 doc 段，现实中不存在）才回退全量前缀。
        const DOC_WINDOW_LINES: usize = 64;
        let def_line = rope.byte_to_line(def_span.start_offset as usize);
        let first_line = def_line.saturating_sub(DOC_WINDOW_LINES);
        let window_start = if first_line == 0 {
            0
        } else {
            rope.line_to_byte(first_line)
        };
        let window_head_is_doc = first_line == 0
            || rope.line(first_line).to_string().trim_start().starts_with("///");
        let before = if window_head_is_doc {
            rope.byte_slice(0..def_span.start_offset as usize).to_string()
        } else {
            rope.byte_slice(window_start..def_span.start_offset as usize).to_string()
        };
        // Single implementation shared with `typort doc`: complete lines above
        // the declaration (cut after the last newline, not before it) so the
        // declaration's own partial line (`def foo…`) is skipped without
        // discarding separating blank lines, which terminate the doc run.
        crate::doc::markup::extract_doc_prefix(&before)
    }

    /// Post-process an extracted doc body into hover-friendly markdown.
    /// The raw body is a series of prose lines; straight from the source it
    /// renders badly in a hover popup: consecutive `///` lines soft-wrap into
    /// one cramped line (worse for Chinese prose, which has no spaces), a
    /// `#` heading blows up to screen-filling size, and a stray unclosed
    /// `` ``` `` fence swallows the rest of the panel.  This pass makes each
    /// source line a visible line, keeps fenced code intact, downscales
    /// headings, and normalizes whitespace:
    ///
    /// 1. trailing whitespace is trimmed,
    /// 2. `` ``` `` fences are balanced (an unclosed fence gets a closer),
    /// 3. headings are downscaled `#`→`####`, `##`→`#####`, `###`+→`######`
    ///    so the small hover panel stays readable,
    /// 4. outside fences every line gets a trailing hard break so the doc
    ///    mirrors the source layout instead of merging into one paragraph,
    /// 5. runs of blank lines collapse to a single paragraph break.
    fn render_doc_text(body: &str) -> String {
        let mut out: Vec<String> = Vec::new();
        let mut in_fence = false;
        for raw in body.lines() {
            let line = raw.trim_end();
            // Toggle on any `` ``` ``/`~~~` fence line (language tags like
            // `` ```typort `` are kept verbatim).  Inside the fence the code
            // is preserved byte-for-byte: no hard breaks, no trims.
            if line.trim_start().starts_with("```") || line.trim_start().starts_with("~~~") {
                in_fence = !in_fence;
                out.push(line.to_string());
                continue;
            }
            if in_fence {
                out.push(line.to_string());
                continue;
            }
            if line.is_empty() {
                out.push(String::new());
                continue;
            }
            // Downscale a real ATX heading (`#`, `##`, … followed by a space)
            // so it cannot dominate the tiny hover panel; `#foo` is plain text
            // in CommonMark and stays untouched.
            let hashes = line.chars().take_while(|&c| c == '#').count();
            if hashes > 0
                && hashes < line.len()
                && line.as_bytes()[hashes].is_ascii_whitespace()
            {
                let level = (hashes + 3).min(6);
                out.push(format!("{} {}", "#".repeat(level), line[hashes..].trim_start()));
                continue;
            }
            // Prose: trailing hard break keeps each `///` line a visible line.
            out.push(format!("{line}  "));
        }
        if in_fence {
            out.push("```".to_string());
        }
        // Collapse blank runs to a single paragraph break.
        let mut result: Vec<String> = Vec::new();
        let mut prev_blank = false;
        for l in out {
            if l.is_empty() {
                if !prev_blank {
                    result.push(String::new());
                }
                prev_blank = true;
            } else {
                result.push(l);
                prev_blank = false;
            }
        }
        result.join("\n")
    }
}

// ---------------------------------------------------------------------------
// HDL self-check diagnostic source resolution.
//
// hdl-check.typort reports each issue at NAME level ("code|module|signal|
// message"; no source locations — see docs/hdl-selfcheck-design.md §5), and
// the warnings were previously pinned to the module declaration's name token,
// so a squiggle on `module top` told the user nothing about WHICH signal was
// at fault. These helpers re-derive a precise source span for the offending
// signal by scanning the module body: declaration rules point at the
// `let/input/output/reg NAME` line, driver rules at the first `NAME :=`,
// connection rules (`inst.port`) at the literal occurrence, and the dangling-
// read rule at the first non-declaration occurrence. If resolution fails
// (auto-generated `zz_` names, exotic shapes) the caller falls back to the
// module-name span.
// ---------------------------------------------------------------------------

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// Byte range of the module body: the `{` following the module name up to its
/// matching `}`, skipping line/block comments and nested braces.
fn module_body_bounds(text: &str, name_end: u32) -> Option<(usize, usize)> {
    let base = name_end as usize;
    let rest = text.get(base..)?;
    let open = rest.find('{')?;
    let bytes = rest.as_bytes();
    let mut depth = 1usize;
    let mut i = open + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return Some((base + open + 1, base + i));
                }
            }
            b'/' if i + 1 < bytes.len() && bytes[i + 1] == b'/' => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'/' if i + 1 < bytes.len() && bytes[i + 1] == b'*' => {
                i += 2;
                while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                    i += 1;
                }
                i += 2;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// First whole-identifier occurrence of `name` inside text[start..end].
fn find_ident(text: &str, start: usize, end: usize, name: &str) -> Option<usize> {
    let mut search = start;
    while search < end {
        let rel = text.get(search..end)?.find(name)?;
        let pos = search + rel;
        let before_ok = pos == start || !text[..pos].chars().next_back().map_or(false, is_ident_char);
        let after = pos + name.len();
        let after_ok = after >= end || !text[after..].chars().next().map_or(false, is_ident_char);
        if before_ok && after_ok {
            return Some(pos);
        }
        search = pos + name.len().max(1);
    }
    None
}

/// Read the identifier immediately following a keyword token at `kw_end`
/// (skipping whitespace), returning its byte range.
fn kw_next_ident(text: &str, end: usize, kw_end: usize) -> Option<(usize, usize)> {
    let mut i = kw_end;
    while i < end {
        let c = text[i..].chars().next()?;
        if !c.is_whitespace() {
            break;
        }
        i += c.len_utf8();
    }
    if i >= end {
        return None;
    }
    let c = text[i..].chars().next()?;
    if !(c.is_ascii_alphabetic() || c == '_') {
        return None;
    }
    let start = i;
    i += c.len_utf8();
    while i < end {
        let c = text[i..].chars().next()?;
        if !is_ident_char(c) {
            break;
        }
        i += c.len_utf8();
    }
    Some((start, i))
}

/// Locate the declaration of `name` in the body: a whole-word keyword
/// (`let`/`input`/`output`/`inout`/`reg`) immediately followed by `name`.
/// `output reg NAME` is found via the `reg` keyword; `TypeName.create`
/// bundle ports appear in the source as plain `let`/`input`/`output` lines.
fn find_declaration(text: &str, start: usize, end: usize, name: &str) -> Option<(usize, usize)> {
    const KWS: &[&str] = &["let", "input", "output", "inout", "reg"];
    for kw in KWS {
        let mut search = start;
        loop {
            // A missing keyword must only end this keyword's scan, not the
            // whole function (earlier keywords may have exhausted the range).
            let rel = match text.get(search..end).and_then(|s| s.find(kw)) {
                Some(r) => r,
                None => break,
            };
            let pos = search + rel;
            let before_ok = pos == start || !text[..pos].chars().next_back().map_or(false, is_ident_char);
            let kw_end = pos + kw.len();
            let kw_after_ok = kw_end >= end || !text[kw_end..].chars().next().map_or(false, is_ident_char);
            if before_ok && kw_after_ok {
                if let Some((ns, ne)) = kw_next_ident(text, end, kw_end) {
                    if ne - ns == name.len() && &text[ns..ne] == name {
                        return Some((ns, ne));
                    }
                }
            }
            search = pos + kw.len().max(1);
        }
    }
    None
}

/// Locate the first assignment driving `name` - the `NAME :=` pattern with
/// only whitespace between the name and the operator. Scanning each `NAME`
/// occurrence (rather than the first word then a later `:=`) keeps a header
/// port declaration like `output y = ...` from being mistaken for a driver.
fn find_driver(text: &str, start: usize, end: usize, name: &str) -> Option<(usize, usize)> {
    let mut search = start;
    while search < end {
        let rel = match text.get(search..end).and_then(|s| s.find(name)) {
            Some(r) => r,
            None => break,
        };
        let pos = search + rel;
        let before_ok = pos == start || !text[..pos].chars().next_back().map_or(false, is_ident_char);
        let after = pos + name.len();
        let after_ok = after >= end || !text[after..].chars().next().map_or(false, is_ident_char);
        if before_ok && after_ok {
            if let Some(op) = text.get(after..end).and_then(|s| s.find(":=")).map(|r| after + r) {
                if text.get(after..op).map_or(false, |g| g.trim().is_empty()) {
                    return Some((pos, after));
                }
            }
        }
        search = pos + name.len().max(1);
    }
    None
}

/// First occurrence of `name` that is not its own declaration (a read site),
/// falling back to the declaration when the name is only ever declared.
fn find_read(text: &str, start: usize, end: usize, name: &str) -> Option<(usize, usize)> {
    let decl = find_declaration(text, start, end, name);
    let mut search = start;
    while search < end {
        let rel = text.get(search..end)?.find(name)?;
        let pos = search + rel;
        let before_ok = pos == start || !text[..pos].chars().next_back().map_or(false, is_ident_char);
        let after = pos + name.len();
        let after_ok = after >= end || !text[after..].chars().next().map_or(false, is_ident_char);
        if before_ok && after_ok {
            let is_decl = decl.map_or(false, |(ds, de)| ds == pos && de == after);
            if !is_decl {
                return Some((pos, after));
            }
        }
        search = pos + name.len().max(1);
    }
    decl
}

/// Resolve an HDL self-check line to a source span within `text`, anchored on
/// the module-name span. Falls back to the module-name span when the signal
/// cannot be located (auto-generated names, exotic shapes).
fn check_issue_span(text: &str, line: &str, module_span: parser_lib::Span<()>) -> parser_lib::Span<()> {
    if module_span.end_offset == 0 {
        return module_span;
    }
    let mut parts = line.splitn(4, '|');
    let (code, sig) = match (parts.next(), parts.next(), parts.next(), parts.next()) {
        (Some(code), Some(_module), Some(sig), Some(_msg)) => (code, sig),
        _ => return module_span,
    };
    if sig.is_empty() {
        return module_span;
    }
    let Some((_, body_end)) = module_body_bounds(text, module_span.end_offset) else {
        return module_span;
    };
    // Search the whole module region — from the module name (so ports declared
    // in the header, before the body brace, are found) to the end of the body.
    let (search_start, search_end) = (module_span.end_offset as usize, body_end);
    let range = if sig.contains('.') && code != "HDL022" {
        // connection "inst.port": locate the literal occurrence in the module.
        let found = text.get(search_start..search_end).and_then(|s| s.find(sig));
        match found {
            Some(rel) => {
                let pos = search_start + rel;
                if pos == search_start || !text[..pos].chars().next_back().map_or(false, is_ident_char) {
                    Some((pos, pos + sig.len()))
                } else {
                    None
                }
            }
            None => None,
        }
    } else {
        // HDL022/024: the unconnected port is never written in the source, so
        // point at the instance declaration (`let u = child.create[...]`)
        // instead of the missing `u.port` literal. The instance name is the
        // part before the first dot (or the whole signal for raw instances).
        let inst = sig.split('.').next().unwrap_or(sig);
        let resolved = match code {
            "HDL001" => find_read(text, search_start, search_end, inst),
            "HDL010" | "HDL011" | "HDL012" | "HDL013" | "HDL023" => {
                find_driver(text, search_start, search_end, inst)
            }
            "HDL022" | "HDL024" => {
                find_declaration(text, search_start, search_end, inst)
                    .or_else(|| find_ident(text, search_start, search_end, inst).map(|p| (p, p + inst.len())))
            }
            _ => find_declaration(text, search_start, search_end, inst),
        };
        resolved
    };
    match range {
        Some((s, e)) => parser_lib::Span {
            data: (),
            start_offset: s as u32,
            end_offset: e as u32,
            path_id: module_span.path_id,
        },
        None => module_span,
    }
}

/// Span of the name token of a top-level declaration. For `module` macro
/// expansions this is the module name (`class` decl), used as the anchor to
/// locate the module's body in the source text.
fn decl_span(tm: &Decl) -> parser_lib::Span<()> {
    use crate::parser_lib::ToSpan;
    match tm {
        Decl::Def { name, .. }
        | Decl::Enum { name, .. }
        | Decl::TraitDecl { name, .. }
        | Decl::Class { name, .. } => name.to_span(),
        _ => parser_lib::Span { data: (), start_offset: 0, end_offset: 0, path_id: 0 },
    }
}

/// L13a 声明的名字 span（诊断锚定 / check-issue 定位用）。
fn l13a_decl_span(tm: &L13aDecl) -> parser_lib::Span<()> {
    use crate::parser_lib::ToSpan;
    match tm {
        L13aDecl::Def { name, .. }
        | L13aDecl::Enum { name, .. }
        | L13aDecl::TraitDecl { name, .. }
        | L13aDecl::Class { name, .. } => name.to_span(),
        L13aDecl::Println(raw) => L13a_hybrid::surface::raw_span(raw),
        L13aDecl::ImplDecl { name, .. } => L13a_hybrid::surface::raw_span(name),
        L13aDecl::Derive { decl, .. } => l13a_decl_span(decl),
    }
}

impl<C: ClientLike + Send + Sync + 'static> Backend<C> {
    pub fn get_infer(&self) -> Arc<Mutex<Infer>> {
        self.infer.clone()
    }

    pub fn get_cxt(&self) -> Arc<Mutex<Cxt>> {
        self.cxt.clone()
    }

    /// All keys currently in the global cxt.decl (sorted), for tests/tools.
    pub fn global_decl_keys(&self) -> Vec<String> {
        let cxt = self.cxt.lock().unwrap();
        let mut keys: Vec<String> = cxt.decl.keys().map(|k| k.to_string()).collect();
        keys.sort();
        keys
    }

    pub fn backend_stats(&self) -> serde_json::Value {
        use serde_json::json;
        let doc_count = self.document_map.len();
        let doc_bytes: usize = self.document_map.iter().map(|e| e.value().len_bytes()).sum();
        let ast_count = self.ast_map.len();
        let ast_entries: usize = self.ast_map.iter().map(|e| e.value().len()).sum();
        let type_count = self.type_map.len();
        let type_entries: usize = self.type_map.iter().map(|e| e.value().len()).sum();
        let hover_count = self.hover_table.len();
        let mac_count = self.exported_macros.len();
        let mac_rules: usize = self.exported_macros.iter().map(|e| e.value().len()).sum();
        json!({
            "document_map": {
                "files": doc_count,
                "total_bytes": doc_bytes,
            },
            "ast_map": {
                "files": ast_count,
                "total_decls": ast_entries,
            },
            "type_map": {
                "files": type_count,
                "total_decls": type_entries,
            },
            "hover_table_map": {
                "files": hover_count,
            },
            "exported_macros": {
                "names": mac_count,
                "total_rules": mac_rules,
            },
        })
    }

    /// Look up the text content of a builtin:// URI from the document map.
    /// Prelude files are loaded into `document_map` during `load_prelude()`.
    pub fn get_builtin_content(&self, uri: &str) -> Option<String> {
        // Try the URI as-is first.
        if let Some(content) = self.document_map.get(uri).map(|rope| rope.to_string()) {
            return Some(content);
        }
        // VS Code normalizes builtin:/// → builtin:/ (empty authority → no //).
        // Normalize to match the keys in document_map.
        if uri.starts_with("builtin:/") && !uri.starts_with("builtin://") {
            let normalized = uri.replacen("builtin:/", "builtin:///", 1);
            if let Some(content) = self.document_map.get(&normalized).map(|rope| rope.to_string()) {
                return Some(content);
            }
        }
        None
    }

    /// 在 LSP init 握手完成后加载 prelude 文件。
    /// 这时 connection 已经建立，diagnostics 会正确发送给客户端。
    pub fn load_prelude(self: &Arc<Self>) {
        self.load_prelude_impl(false);
    }

    pub fn load_prelude_skip_hdl(self: &Arc<Self>) {
        self.load_prelude_impl(true);
    }

    fn load_prelude_impl(self: &Arc<Self>, skip_hdl: bool) {
        if self.engine == Engine::L13a {
            self.load_l13a_prelude(!skip_hdl);
            return;
        }
        // Elaborate the builtin prelude once per process and clone the cached
        // infer/cxt/macro state into this Backend, instead of re-elaborating
        // ~24 files on every startup (LSP server, CLI check, tests).
        let (mut infer, mut cxt, global_macros) =
            match L13_namespace::clone_prelude_state(!skip_hdl) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("typort: prelude elaboration failed: {e:?}");
                    return;
                }
            };
        // Register the virtual builtin documents so goto/hover across the
        // prelude boundary and builtinContent requests keep working.
        //
        // 这张表必须与 `PRELUDE_CORE/HDL/SHOW` 的加载顺序逐一对齐：prelude
        // def span 里的 path_id 是加载器按加载顺序从 0 递增分配的
        // （mod.rs load_prelude_state_impl），而 goto/hover 反查 URI 走的就是
        // 这里的注册顺序（下方循环的 next_path_id()）。曾经这里是一份手抄
        // include_str! 清单，PRELUDE_HDL 新增 hdl-check-graph/enum/fsm/
        // verilog-compat 时漏同步，错位导致 hdl-check-graph 之后所有跨文件
        // goto/hover 都指向错误的 prelude 文件（impl_goto_tests 的
        // IMasterSlave→hdl-signals 即此根因）。现在直接从共享表生成，杜绝再漂移。
        {
            let mut docs: Vec<(String, &'static str)> = L13_namespace::PRELUDE_CORE
                .iter()
                .map(|(name, src)| (format!("builtin:///{name}.typort"), *src))
                .collect();
            if !skip_hdl {
                docs.extend(
                    L13_namespace::PRELUDE_HDL
                        .iter()
                        .map(|(name, src)| (format!("builtin:///{name}.typort"), *src)),
                );
            }
            docs.push((
                format!("builtin:///{}.typort", L13_namespace::PRELUDE_SHOW.0),
                L13_namespace::PRELUDE_SHOW.1,
            ));
            for (key, text) in docs {
                self.document_map.insert(key.clone(), Rope::from_str(text));
                if !self.document_id.contains_key(&key) {
                    // 每个 prelude 文档取一个全新的单调 id：首次调用分配的
                    // 0..n 与旧的 `len()` 实现逐字一致，重复调用不再多占 id。
                    let next_id = self.next_path_id();
                    self.document_id.insert(key, next_id);
                }
            }
        }
        // Merge prelude-exported macros into the global macro table.
        for (name, rules) in global_macros {
            self.exported_macros.insert(name, rules);
        }
        // Auto-import prelude: create short aliases for enum cases (e.g., Nat.zero → zero).
        // Namespace-registered instance methods (`TypeHead.method`, e.g. `Bool.mux`)
        // are excluded — methods are only reachable through `x.method` dispatch,
        // never by bare name, so they must not shadow constructor aliases.
        // Short-name collisions between constructors are resolved deterministically:
        // iterating in sorted full-key order makes the `or_insert` (first wins)
        // winner independent of HashMap iteration order.  Mirrors the test/cache
        // path in `L13_namespace::mod.rs::load_prelude_state`.
        {
            let ns_method_keys: std::collections::HashSet<SmolStr> = cxt.namespace.iter()
                .flat_map(|ns| ns.1.iter().map(move |m| SmolStr::new(format!("{}.{}", ns.2, m))))
                .collect();
            let mut aliases: Vec<(SmolStr, SmolStr, _)> = cxt.decl.iter()
                .filter(|(k, _)| k.contains('.') && !ns_method_keys.contains(*k))
                .map(|(k, v)| {
                    let short = SmolStr::new(k.split('.').last().unwrap());
                    (short, k.clone(), v.clone())
                })
                .collect();
            aliases.sort_by(|a, b| a.1.cmp(&b.1));
            let decl_map = Rc::make_mut(&mut cxt.decl);
            for (short, _full_key, v) in aliases {
                decl_map.entry(short).or_insert(v);
            }
        }
        // The cached state is never queried for hover/completion; drop the
        // accumulated tables and the mutable global map so per-file clones
        // stay cheap.
        infer.clear_observation_tables();
        infer.shrink();
        infer.mutable_map.write().unwrap().clear();
        *self.infer.lock().unwrap() = infer;
        *self.cxt.lock().unwrap() = cxt;

        // Twin engine: parse the prelude once and prime the resident twin
        // checkpoint NOW (at startup), so the first edit does not pay the
        // one-time ~3.3 s prime — only the ~100 ms per-kick user segment.
        // The resident is a thread-local; `load_prelude` and the analysis
        // loop run on the same (main) thread.
        if self.engine == Engine::Twin {
            let mut files: Vec<(&str, &str)> = L13_namespace::PRELUDE_CORE.to_vec();
            if !skip_hdl {
                files.extend_from_slice(L13_namespace::PRELUDE_HDL);
            }
            files.push(L13_namespace::PRELUDE_SHOW);
            let parsed = L13_namespace::parse_prelude_files(&files);
            if let Some(f) = &parsed.failed {
                eprintln!("typort: twin prelude parse failed at `{f}`");
            }
            if parsed.failed.is_none() {
                let include_hdl = !skip_hdl;
                let primed = TWIN_RESIDENT.with(|slot| {
                    let mut slot = slot.borrow_mut();
                    // Reuse a resident of the same prelude shape (the LSP has
                    // one Backend per process, but tests create many on one
                    // thread) — only (re)prime when absent or mismatched.
                    if matches!(slot.as_ref(), Some(r) if r.include_hdl == include_hdl) {
                        return true;
                    }
                    let mut t = L13_namespace::bump_spine_iter::Tycker::new();
                    if t.prime_resident(&parsed).is_err() {
                        return false;
                    }
                    *slot = Some(TwinResident { include_hdl, tycker: t });
                    true
                });
                if !primed {
                    eprintln!("typort: twin prelude prime failed");
                }
            }
            *self.twin_prelude.lock().unwrap() = Some(parsed);
        }
    }

    /// L13a 引擎的 prelude 装载：L13a 自己的 core(+hdl)+show 序列，builtin 文档
    /// 与 prelude 文件 path_id 同序注册（0..n 与 load_list 的 file_id 对齐）。
    fn load_l13a_prelude(&self, include_hdl: bool) {
        if self.l13a_prelude.lock().unwrap().is_some() {
            return;
        }
        let state = match L13a_hybrid::prelude::load_prelude_state(include_hdl) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("typort: l13a prelude elaboration failed: {e:?}");
                return;
            }
        };
        for (name, text) in L13a_hybrid::prelude::prelude_files(include_hdl) {
            let key = format!("builtin:///{name}.typort");
            self.document_map.insert(key.clone(), Rope::from_str(text));
            if !self.document_id.contains_key(&key) {
                let id = self.next_path_id();
                self.document_id.insert(key, id);
            }
        }
        {
            let mut macros = self.l13a_macros.lock().unwrap();
            for (k, v) in &state.macros {
                macros.insert(k.clone(), v.clone());
            }
        }
        let mut prelude_defs: HashMap<(u32, u32, u32), String> = HashMap::new();
        for (key, sp) in state.infer.decl_spans.iter() {
            let k = (sp.path_id, sp.start_offset, sp.end_offset);
            let name = key.to_string();
            let slot = prelude_defs.entry(k).or_insert_with(|| name.clone());
            if name.len() < slot.len() {
                *slot = name;
            }
        }
        *self.l13a_prelude_defs.lock().unwrap() = Some(std::sync::Arc::new(prelude_defs));
        *self.l13a_prelude.lock().unwrap() = Some(state);
    }

    /// L13a 引擎的单文件分析：克隆常驻 prelude（或空环境）→ 解析（带宏表）
    /// → 逐 decl infer（失败继续并记 failed_decl）→ 发布诊断 + 存 owned 观察面。
    fn elaborate_l13a(
        &self,
        uri: &Url,
        uri_str: &str,
        text: &str,
        version: Option<i32>,
        path_id: u32,
    ) {
        let (mut infer, mut cxt) = {
            let guard = self.l13a_prelude.lock().unwrap();
            match guard.as_ref() {
                Some(st) => (st.infer.clone(), st.cxt.clone()),
                None => {
                    let infer = L13a_hybrid::Infer::new();
                    let cxt = L13a_hybrid::Cxt::new(&infer);
                    (infer, cxt)
                }
            }
        };
        infer.lsp_collect = true;
        infer.quickfix_collect = true;
        infer.source_path_id = Some(path_id);
        infer.set_surface_query(L13a_hybrid::surface::SurfaceQuery::default());
        // 宏可见域与 CLI prelude::run_with_list 一致：用户文件只看到 prelude 宏 +
        // 本文件内 parser_with_macros_full 自己累积的宏。不能把单文件导出合并进全进程
        // l13a_macros：那会让文件 B 看到未导入文件 A 的宏，且 A 删除/改名/关闭后旧宏
        // 永远残留（解析失败的文件也会泄宏）。L13a 不支持跨文件 import，故只用 prelude 宏。
        let global_macros = self.l13a_macros.lock().unwrap().clone();
        let pre = L13a_hybrid::preprocess(text);
        // 解析放在 catch_unwind 内：宏/派生解析器是递归下降，异常不得杀 LSP worker。
        let parsed_full = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            L13a_hybrid::parser::parser_with_macros_full(&pre, path_id, &global_macros)
        }));
        let (parsed, _exports, expansions) = match parsed_full {
            Ok(v) => v,
            Err(payload) => {
                let msg = if let Some(s) = payload.downcast_ref::<&str>() {
                    (*s).to_string()
                } else if let Some(s) = payload.downcast_ref::<String>() {
                    s.clone()
                } else {
                    "unknown panic".to_string()
                };
                self.l13a_tables.remove(uri_str);
                self.type_map.remove(uri_str);
                self.quickfix_map.insert(uri_str.to_string(), HashMap::new());
                let mut diag = Diagnostic::new_simple(
                    Range::new(Position::new(0, 0), Position::new(0, 1)),
                    format!("internal error: L13a parser panicked: {msg}"),
                );
                diag.severity = Some(DiagnosticSeverity::ERROR);
                self.client.publish_diagnostics(uri.clone(), vec![diag], version);
                return;
            }
        };
        infer.macro_invocation_spans = expansions
            .iter()
            .map(|e| (e.start_offset, e.end_offset))
            .collect();
        let expansions: Vec<MacroExpansionInfo> = expansions
            .iter()
            .map(|e| MacroExpansionInfo {
                name: e.name.clone(),
                start_offset: e.start_offset,
                end_offset: e.end_offset,
                expanded_text: e.expanded_text.clone(),
                name_token_is_macro: e.name_token_is_macro,
                def_start_offset: e.def_start_offset,
                def_end_offset: e.def_end_offset,
                def_path_id: e.def_path_id,
            })
            .collect();
        self.macro_expansion_map
            .insert(uri_str.to_string(), expansions);
        let rope = Rope::from_str(text);
        let to_range = |span: Span<()>| -> Range {
            if span.end_offset as usize > rope.len_bytes() {
                return Range::new(Position::new(0, 0), Position::new(0, 0));
            }
            Range::new(
                offset_to_position(span.start_offset as usize, &rope).unwrap_or_default(),
                offset_to_position(span.end_offset as usize, &rope).unwrap_or_default(),
            )
        };
        let decls = match parsed {
            Ok(d) => d,
            Err((msg, span)) => {
                self.l13a_tables.remove(uri_str);
                self.type_map.remove(uri_str);
                self.quickfix_map.insert(uri_str.to_string(), HashMap::new());
                let mut diag = Diagnostic::new_simple(
                    to_range(span.unwrap_or(Span {
                        data: (),
                        start_offset: 0,
                        end_offset: 0,
                        path_id,
                    })),
                    msg,
                );
                diag.severity = Some(DiagnosticSeverity::ERROR);
                self.client.publish_diagnostics(uri.clone(), vec![diag], version);
                return;
            }
        };
        let decl_spans_vec: Vec<Span<()>> = decls.iter().map(l13a_decl_span).collect();
        let mut err_items: Vec<(
            String,
            Option<Span<()>>,
            DiagnosticSeverity,
            Vec<Box<dyn Fn() -> Option<String>>>,
        )> = Vec::new();
        for (idx, d) in decls.iter().enumerate() {
            let fallback = decl_spans_vec.get(idx).copied();
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                infer.infer(&cxt, d.clone())
            }));
            match res {
                Ok(Ok((x, _, nc))) => {
                    cxt = nc;
                    if let L13a_hybrid::DeclTm::Println(t) = x {
                        // `nf` quotes the printed term; a value that still carries a rigid bound
                        // by an enclosing boundary trips the `lvl2ix` invariant guard. The infer
                        // above is wrapped in catch_unwind, but this rendering was not — so an
                        // invariant violation killed the whole LSP worker. Cache the panic into an
                        // ERROR diagnostic instead of dying (this is a robustness boundary, not a
                        // fix: the underlying freeze is tracked in docs/l13-dangling-typed-struct.md).
                        let rendered_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            let t = infer.nf(cxt.decl(), &cxt.env, t);
                            L13a_hybrid::pretty::pretty_tm(0, cxt.names(), &t)
                        }));
                        let rendered = match rendered_res {
                            Ok(r) => r,
                            Err(payload) => {
                                let msg = if let Some(s) = payload.downcast_ref::<&str>() {
                                    (*s).to_string()
                                } else if let Some(s) = payload.downcast_ref::<String>() {
                                    s.clone()
                                } else {
                                    "unknown panic".to_string()
                                };
                                err_items.push((
                                    format!("internal error: L13a println rendering panicked: {msg}"),
                                    fallback,
                                    DiagnosticSeverity::ERROR,
                                    Vec::new(),
                                ));
                                continue;
                            }
                        };
                        let span = match d {
                            L13aDecl::Println(raw) => L13a_hybrid::surface::raw_span(raw),
                            _ => Span {
                                data: (),
                                start_offset: 0,
                                end_offset: 0,
                                path_id,
                            },
                        };
                        infer.push_println_span(span, &rendered);
                    }
                }
                Ok(Err(e)) => {
                    infer.note_failed_decl(d);
                    let fixes = infer.take_quickfix_for(&e.0).into_iter().collect();
                    err_items.push((e.0, e.1.or(fallback), DiagnosticSeverity::ERROR, fixes));
                }
                Err(payload) => {
                    let msg = if let Some(s) = payload.downcast_ref::<&str>() {
                        (*s).to_string()
                    } else if let Some(s) = payload.downcast_ref::<String>() {
                        s.clone()
                    } else {
                        "unknown panic".to_string()
                    };
                    err_items.push((
                        format!(
                            "internal error: L13a elaboration panicked: {msg} (remaining declarations skipped)"
                        ),
                        fallback,
                        DiagnosticSeverity::ERROR,
                        Vec::new(),
                    ));
                    break;
                }
            }
            // match 分支体等收集的「首条以外」错误：每条独立诊断（L13 同款）。
            let accumulated = std::mem::take(&mut infer.accumulated_errors);
            for e in accumulated {
                let fixes = infer.take_quickfix_for(&e.0).into_iter().collect();
                err_items.push((e.0, e.1.or(fallback), DiagnosticSeverity::ERROR, fixes));
            }
            infer.drain_check_issues(idx);
        }
        let surf = infer.take_lsp_surface();
        // 只存本用户文件的 defs；prelude 定义名放在共享的 l13a_prelude_defs 里（每进程一份），
        // 不再每个文件每次按键拷贝几千条 prelude def 字符串到各文件的 HashMap。
        let mut defs: HashMap<(u32, u32, u32), String> = HashMap::new();
        for (key, sp) in infer.decl_spans.iter().filter(|(_, sp)| sp.path_id == path_id) {
            let k = (sp.path_id, sp.start_offset, sp.end_offset);
            let name = key.to_string();
            let slot = defs.entry(k).or_insert_with(|| name.clone());
            if name.len() < slot.len() {
                *slot = name;
            }
        }
        let observe = ObserveSnapshot {
            hover: surf.hover,
            completion: surf
                .completion
                .into_iter()
                .map(|(sp, n)| (sp, SmolStr::new(n)))
                .collect(),
            inlay: surf.inlay_hint,
        };
        self.l13a_tables
            .insert(uri_str.to_string(), L13aFileSnapshot { observe, defs });
        let mut diags: Vec<Diagnostic> = Vec::new();
        let mut quickfixes_for_uri: HashMap<String, Vec<Box<dyn Fn() -> Option<String>>>> =
            HashMap::new();
        for (msg, span, severity, fixes) in err_items {
            let mut d = Diagnostic::new_simple(
                to_range(span.unwrap_or(Span {
                    data: (),
                    start_offset: 0,
                    end_offset: 0,
                    path_id,
                })),
                msg,
            );
            d.severity = Some(severity);
            if !fixes.is_empty() {
                static NEXT_ID: AtomicU64 = AtomicU64::new(1);
                let id = NEXT_ID.fetch_add(1, Ordering::SeqCst).to_string();
                d.data = Some(serde_json::Value::String(id.clone()));
                quickfixes_for_uri.insert(id, fixes);
            }
            diags.push(d);
        }
        for (idx, line) in surf.check_issues.iter() {
            let anchor = decl_spans_vec
                .get(*idx)
                .copied()
                .unwrap_or(Span {
                    data: (),
                    start_offset: 0,
                    end_offset: 0,
                    path_id,
                });
            let span = check_issue_span(text, line, anchor);
            let mut d = Diagnostic::new_simple(
                to_range(span),
                L13a_hybrid::surface::format_check_warning(line),
            );
            d.severity = Some(DiagnosticSeverity::WARNING);
            diags.push(d);
        }
        for (span, rendered) in surf.println_spans.iter() {
            let mut d = Diagnostic::new_simple(to_range(*span), rendered.clone());
            d.severity = Some(DiagnosticSeverity::INFORMATION);
            diags.push(d);
        }
        self.client
            .publish_diagnostics(uri.clone(), diags, version);
        self.quickfix_map
            .insert(uri_str.to_string(), quickfixes_for_uri);
        self.type_map.remove(uri_str);
    }

    /// Record + log that the twin declined to own `uri` on this kick.
    ///
    /// `class` is a stable short label, `detail` carries the offending
    /// names/keys/message so the log line is actionable.  Logging mirrors the
    /// existing per-kick `change:` lines (one line per fallback per kick); the
    /// last reason is kept in [`Self::twin_fallback_reason`] for tests/tools.
    fn note_twin_fallback(&self, uri: &str, class: &str, detail: &str) {
        let line = if detail.is_empty() {
            class.to_string()
        } else {
            format!("{class} ({detail})")
        };
        self.client.log_message(
            MessageType::LOG,
            format!("twin fallback: {uri} — {line}"),
        );
        self.twin_fallback.insert(uri.to_string(), line);
    }

    /// Why the twin declined to own `uri` on the last kick: `None` when the
    /// twin owns the file, when it was never attempted, or when the server runs
    /// the reference engine (then no file is a "fallback").
    pub fn twin_fallback_reason(&self, uri: &str) -> Option<String> {
        self.twin_fallback.get(uri).map(|r| r.value().clone())
    }

    /// Whether the twin can *fully own* this file's elaboration (stage 4).
    /// The twin replays only the prelude + this file, so a file that imports
    /// a project namespace, or declares one other files import, still needs
    /// the reference engine's cross-file data plane.  Files with no imports
    /// are prelude-only in a well-formed project, so the twin's view is
    /// complete; [`Self::twin_elaborate`] additionally verifies at run time
    /// that no unresolved name is actually defined by another open file, and
    /// falls back if so.
    fn twin_can_own(&self, uri_str: &str) -> bool {
        self.engine == Engine::Twin
            && !self.file_deps.contains_key(uri_str)
            && !self.file_namespaces.contains_key(uri_str)
    }

    /// Twin-authoritative elaboration (stage 4).  When the twin can own the
    /// file ([`Self::twin_can_own`]) this parses, elaborates with the
    /// resident twin, publishes the twin's own diagnostics (errors / HDL
    /// warnings / println), snapshots the observation tables, and merges the
    /// twin's exported decls into the reference-domain global table so Path1
    /// definition hover, member rendering and later cross-file reads keep
    /// working.  Returns `true` when it handled the file (the caller then
    /// skips the reference per-decl infer loop); `false` falls back to the
    /// reference path.
    ///
    /// Diagnostics come from the twin's per-decl accumulation (which the
    /// parity suite proves byte-equal to the reference's on an error corpus).
    /// Since 2026-09-14 the twin also stays authoritative on *error* states
    /// whose error classes have verified parity (parse errors are identical by
    /// construction; `can't unify` / genuinely-unresolved names by corpus) —
    /// see the trust gate inside.  An ERROR keeps the previous symbols,
    /// mirroring the reference path.
    ///
    /// The caller ([`Self::elaborate_with`]) has already checked
    /// [`Self::twin_can_own`] (engine + cross-file gate), parsed the file with
    /// the very same `parser_with_macros` call the reference path uses, and
    /// registered its macros.  The parser is *shared* between the two engines,
    /// so `decls` / `parse_errs` reach both byte-identically; a syntax error is
    /// therefore never a reason to decline (only a total parse failure — which
    /// the resilient lexer cannot produce — is, and the caller handles it).
    fn twin_elaborate(
        &self,
        uri: &Url,
        text: &str,
        version: Option<i32>,
        decls: &[Decl],
        parse_errs: &[crate::L13_namespace::parser::IError],
    ) -> bool {
        let uri_str = uri.to_string();
        let prelude_guard = self.twin_prelude.lock().unwrap();
        let Some(prelude) = prelude_guard.as_ref() else {
            self.note_twin_fallback(&uri_str, "prelude-unavailable", "");
            return false;
        };
        let include_hdl = prelude.counts.iter().any(|(n, _)| n == "hdl-core");
        // The resident Tycker holds a `!Sync` bump; the analysis loop is
        // single-threaded, so a thread-local (not a Backend field) is the
        // right home.  Reuse is keyed by prelude shape (HDL or core-only).
        let mut decline: &str = "resident-unavailable";
        // 求值预算看门狗（docs/l13-quirks-analysis-2026-10.md §4 R2）：用户
        // 文件里被求值的循环定义会让 observe_user 静默自旋、冻结整个
        // 内联排水的主循环。预算内正常跑；超时 panic_any(ElabTimeout)
        // 在此捕获——resident 半更新状态整体作废（下次 re-prime ~3.3s），
        // 回落参考版路径（参考版 eval 同款预算，见 on_change）。
        // AssertUnwindSafe：unwind 穿过的 RefCell/bump 状态按"废弃重 prime"
        // 处理，不要求逻辑一致性。
        let observe = |decline: &mut &str| {
            TWIN_RESIDENT.with(|slot| {
                let mut guard = slot.borrow_mut();
                let stale = !matches!(guard.as_ref(), Some(r) if r.include_hdl == include_hdl);
                if stale {
                    let mut t = L13_namespace::bump_spine_iter::Tycker::new();
                    if t.prime_resident(prelude).is_err() {
                        *guard = None;
                        *decline = "prelude-prime-failed";
                        return false;
                    }
                    *guard = Some(TwinResident { include_hdl, tycker: t });
                }
                let resident = guard.as_mut().expect("resident just primed");
                match resident.tycker.observe_user(prelude, decls) {
                    Ok(()) => {
                        let t = &resident.tycker;
                        let snap = ObserveSnapshot {
                            hover: t.hover_table().to_vec(),
                            completion: t.completion_table().to_vec(),
                            inlay: t.inlay_hint_table().to_vec(),
                        };
                        self.twin_tables.insert(uri_str.clone(), snap);
                        true
                    }
                    Err(_) => {
                        self.twin_tables.remove(&uri_str);
                        *decline = "observe-failed";
                        false
                    }
                }
            })
        };
        let ran = {
            let _budget = L13_namespace::eval_budget::scope(twin_observe_budget_ms());
            match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                observe(&mut decline)
            })) {
                Ok(r) => r,
                Err(p) => {
                    if L13_namespace::eval_budget::is_timeout(p.as_ref()) {
                        TWIN_RESIDENT.with(|slot| *slot.borrow_mut() = None);
                        self.twin_tables.remove(&uri_str);
                        decline = "observe-timeout";
                        false
                    } else {
                        std::panic::resume_unwind(p);
                    }
                }
            }
        };
        if !ran {
            // 兜底：twin 这次没能拥有该文件（如 prelude 形态变化导致 resident
            // 重新 prime 失败），上一版的快照不能留（observe 失败那一支已删，
            // 这里对已删条目是空操作）。
            self.twin_tables.remove(&uri_str);
            self.note_twin_fallback(&uri_str, decline, "");
            return false;
        }
        // Publish twin diagnostics + merge exports (resident still borrowed).
        let (errors, printlns, checks, exports) = TWIN_RESIDENT.with(|slot| {
            let guard = slot.borrow();
            let t = &guard.as_ref().expect("resident").tycker;
            let errors: Vec<(Span<()>, String)> = t
                .user_errors()
                .iter()
                .map(|e| (e.0.clone().map(|_| ()), e.0.data.clone()))
                .collect();
            (
                errors,
                t.println_spans().to_vec(),
                t.check_issue_lines().to_vec(),
                t.user_decl_exports().to_vec(),
            )
        });
        drop(prelude_guard);
        // **Correctness gate (narrowed 2026-09-14)**: the twin may own *error*
        // states, but only for error classes it is known to reproduce
        // byte-equal with the reference:
        //   - parse errors: both engines run the very same
        //     `parser_with_macros(&preprocess(text), now_id, ..)` call, so
        //     `parse_errs` is identical by construction;
        //   - `can't unify ...`: verified by the error corpus
        //     (`twin_user_errors_match_reference_diagnostics` /
        //     `twin_diagnostics_match_reference`);
        //   - `error name not in scope: X` where X is genuinely unknown —
        //     verified by the same corpus.  A name the reference's *global*
        //     table does define (another open file's symbol — the reference's
        //     local cxt sees every file's symbols) is view insufficiency, not
        //     a real error: distrust it.  This file's own previous symbols
        //     don't count (the reference drops them from its local cxt too —
        //     the rename-transient case).
        // Anything else (solve-trait failures, ambiguous names, universes, …)
        // still falls back: the twin is a faithful port but not complete on
        // every real input, and a wrong diagnostic is worse than a slow one
        // (e.g. 18-utils' implicit-hole divergence surfaces as a spurious
        // "solve trait failed").
        let own_prev: HashSet<String> = self
            .file_symbols
            .get(&uri_str)
            .map(|k| k.value().clone())
            .unwrap_or_default();
        // `(trusted, view_insufficiency)`: the second flag isolates the one
        // rule that is about the *twin's view* (a name the reference's global
        // table defines, i.e. another file's symbol) rather than about an
        // unverified error class.
        let classify = |msg: &str| -> (bool, bool) {
            if msg.starts_with("can't unify") {
                return (true, false);
            }
            if let Some(name) = msg.strip_prefix("error name not in scope: ") {
                let dotted = format!(".{name}");
                let cxt = self.cxt.lock().unwrap();
                let defined_elsewhere = cxt
                    .decl
                    .keys()
                    .any(|k| (k == name || k.ends_with(&dotted)) && !own_prev.contains(k.as_str()));
                return (!defined_elsewhere, defined_elsewhere);
            }
            (false, false)
        };
        let untrusted = errors.iter().find_map(|e| {
            let (trusted, view_insufficiency) = classify(&e.1);
            (!trusted).then_some((e.1.as_str(), view_insufficiency))
        });
        if let Some((msg, view_insufficiency)) = untrusted {
            self.twin_tables.remove(&uri_str);
            let detail: String = msg.lines().next().unwrap_or("").chars().take(160).collect();
            if view_insufficiency {
                self.note_twin_fallback(&uri_str, "symbol-defined-in-another-file", &detail);
            } else {
                self.note_twin_fallback(&uri_str, "untrusted-error", &detail);
            }
            return false;
        }
        // ── 值输出面闸（2026-09-30 追加）────────────────────────────────────
        //
        // 信任闸只判"错误的**类别**"，判不了"错误态下孪生算出来的**值**"。
        // 实测反例（docs/review-l13/LEAD-probes.md F2，走真实 LSP 面
        // `new_with_engine` + `load_prelude` + `process_file`）：
        //
        //     def add : Nat -> Nat -> Nat =
        //         fun a b => match a { case zero => b
        //                              case succ(n) => succ(add n b) }
        //     def two : Nat = succ(succ(zero))
        //     println(add two two)
        //
        // `add` 是非递归 def 却自引用 ⇒ 两版都报 `can't unify`；但参考版接着
        // 报 `error name not in scope: add`（失败的 decl 不导出）**且不产出任何
        // println**，孪生把失败的 `add` 当不透明 rigid 留在会话里继续求值，
        // 于是 INFO 面板出现 `add 2 2`：用户看到"算出来了"，而参考版认定那个
        // 名字根本不在作用域。错误类别命中白名单（`can't unify`）⇒ 旧的信任
        // 闸放行 ⇒ 错的**结果**被当成正确结果发布，比错的诊断更糟。
        //
        // 判据只取证据支持的那一半：**孪生自报错误 + 又产出了 println 值**。
        // 参考版是权威输出，回落只会变慢、不会变错（有 println 的文件在错误态
        // 下多跑一遍参考版；错误态无 println 的常见打字路径不受影响）。INFO 面
        // 没有语料级对拍可依赖（tests/twin_engine_tests.rs 的
        // `twin_diagnostics_match_reference` 只覆盖到"错误+println 且两版恰好
        // 一致"的形状），所以这里不尝试判"哪个值更对"，直接交回参考版。
        // 若将来孪生侧把"失败 decl 的名字"按参考版口径移出作用域
        // （bump_spine_iter/machine.rs:2822/2848/2940 一线，属 A3），本闸可撤。
        // 注意：`parse_errs` 不计入——两引擎同一 parser、逐字节相同，
        // 把它们也算进来会让打字期的半成品文件大规模回落（那是信任闸本来
        // 要消除的双跑）。
        if !errors.is_empty() && !printlns.is_empty() {
            self.twin_tables.remove(&uri_str);
            self.note_twin_fallback(
                &uri_str,
                "error-state-with-println",
                &format!("{} error(s) + {} println value(s)", errors.len(), printlns.len()),
            );
            return false;
        }
        let has_error = !errors.is_empty() || !parse_errs.is_empty();
        // ── HDL self-check gate: **removed 2026-09-23** ────────────────────
        //
        // The gate used to distrust any file that "declares a module and
        // produced 0 check issues", because the twin could build the module
        // tree incompletely and report *no* issues where the reference reports
        // several (13-adder-tree, 2026-09-10: twin 0 vs reference 8
        // HDL001/HDL002 warnings).
        //
        // Why it had to go:
        //
        // 1. **Its root cause was already fixed.**  The 2026-09-10 mechanism
        //    was a *stale session-global* `ModuleTree` left over from the
        //    prelude load; `prime_resident` now resets `WhenStack` /
        //    `ModuleTree` / `CombCtx` / `ModulePortTable` at every run
        //    (`bump_spine_iter/entry.rs`, "会话级全局复位").
        // 2. **Its cost had inverted.**  The 2026-09-22 example cleanup
        //    (`fafe143`, warnings 531→11) made "clean module, no issues" the
        //    *normal* state, so the gate demoted 21 of the 26 HDL examples and
        //    22 of the 30 example files overall — the twin was systematically
        //    denied exactly the files it handles best.  Verified against the
        //    corpus: every demoted file is warning-free in the reference, and
        //    every twin-owned file still carries warnings.
        // 3. **The evidence says the twin is right on all of them.**  With the
        //    gate disabled, all 29 non-`untrusted-error` example files become
        //    twin-owned and pass ERROR+WARNING parity against the reference.
        //
        // What replaces it: `twin_ownership_and_warning_parity_on_all_examples`
        // now asserts *real* warning parity for those files (while the gate was
        // in place the assertion was vacuous for every demoted file, since both
        // backends published the reference's own set), and that suite is part
        // of `tools/gate_l13.sh` since the same change.
        //
        // Two probe designs were tried and rejected before removing the gate,
        // both because the twin cannot read a ground value back out of its own
        // `mutable` table at kick end: the module macro restores the pre-entry
        // empty `ModuleTree` right after the check (`hdl-macros.typort:346/363`),
        // and `ModuleRegistry` entries are held as *stuck* `Call(headModuleDef)`
        // values, not reduced `ModuleDef` sums.
        //
        // **Residual risk (accepted, documented):** an input outside the corpus
        // could still make the twin under-report HDL warnings, and nothing
        // detects that at run time any more.  Re-enabling is a six-line change:
        // distrust when `decls` declares a module, `checks` is empty and no
        // module of this file overlaps an error/parse-error span.  The
        // `twin_gate_distrusted` plumbing and its sticky early-return are kept
        // for exactly that.
        let rope = Rope::from_str(text);
        // Merge exports into the reference global table (mirrors the
        // reference path's per-file symbol replacement).  On error the
        // previous symbols are kept instead (the reference's decision 1-a):
        // failed decls never export, and a partial merge would delete
        // symbols other files may already use.
        if !has_error {
            let mut cxt = self.cxt.lock().unwrap();
            let m = Rc::make_mut(&mut cxt.decl);
            if let Some(keys) = self.file_symbols.get(&uri_str) {
                for k in keys.value().clone() {
                    if m.remove(k.as_str()).map_or(false, |e| e.5.is_some()) {
                        L13_namespace::prim_version_bump();
                    }
                }
            }
            let mut new_keys: HashSet<String> = HashSet::new();
            for (name, e) in &exports {
                m.insert(
                    name.clone(),
                    (e.span, e.tm.clone(), e.val.clone(), e.ty.clone(), e.vty.clone(), None, e.typ_pretty.clone()),
                );
                new_keys.insert(name.to_string());
            }
            if new_keys.is_empty() {
                self.file_symbols.remove(&uri_str);
            } else {
                self.file_symbols.insert(uri_str.clone(), new_keys);
            }
        }
        // Path1 fallback entries for defs (name span + signature rendering).
        let mut terms = Vec::new();
        for d in decls {
            if let Decl::Def { name, .. } = d {
                if let Some((_, e)) = exports.iter().find(|(k, _)| k == &name.data) {
                    terms.push(DeclTm::Def {
                        name: name.clone(),
                        typ: e.vty.clone(),
                        body: e.val.clone(),
                        typ_pretty: e.typ_pretty.clone(),
                        body_pretty: String::new(),
                    });
                }
            }
        }
        self.type_map.insert(uri_str.clone(), terms);
        // Twin errors carry no quick-fix thunks; clear any entries a previous
        // reference fallback may have left behind (twin diagnostics carry no
        // `data` id, so nothing may look them up).
        self.quickfix_map.insert(uri_str.clone(), HashMap::new());
        // Build diagnostics: twin errors (ERROR) + parse errors + HDL
        // warnings (WARNING, span resolved like the reference) + println
        // (INFORMATION).
        let mut diags: Vec<Diagnostic> = Vec::new();
        for e in &errors {
            // 宏展开拼接的 span 可能超出现 rope（陈旧表/跨文件拼接）：跳过
            // 该条而不是 unwrap_or_default 钉到 (0,0)（对齐 cross_file_
            // references 的越界防御）。
            if e.0.end_offset as usize > rope.len_bytes() {
                continue;
            }
            let start_position = offset_to_position(e.0.start_offset as usize, &rope).unwrap_or_default();
            let end_position = offset_to_position(e.0.end_offset as usize, &rope).unwrap_or_default();
            let mut d = Diagnostic::new_simple(Range::new(start_position, end_position), e.1.clone());
            d.severity = Some(DiagnosticSeverity::ERROR);
            diags.push(d);
        }
        for e in parse_errs {
            let ie = e.clone().to_err();
            if ie.0.end_offset as usize > rope.len_bytes() {
                continue;
            }
            let start_position = offset_to_position(ie.0.start_offset as usize, &rope).unwrap_or_default();
            let end_position = offset_to_position(ie.0.end_offset as usize, &rope).unwrap_or_default();
            let mut d = Diagnostic::new_simple(Range::new(start_position, end_position), ie.0.data.clone());
            d.severity = Some(DiagnosticSeverity::ERROR);
            diags.push(d);
        }
        for (idx, line) in &checks {
            let anchor = decls.get(*idx).map(decl_span).unwrap_or_else(|| Span { data: (), start_offset: 0, end_offset: 0, path_id: 0 });
            let span = check_issue_span(text, line, anchor);
            if span.end_offset as usize > rope.len_bytes() {
                continue;
            }
            let start_position = offset_to_position(span.start_offset as usize, &rope).unwrap_or_default();
            let end_position = offset_to_position(span.end_offset as usize, &rope).unwrap_or_default();
            let mut d = Diagnostic::new_simple(
                Range::new(start_position, end_position),
                L13_namespace::format_check_warning(line),
            );
            d.severity = Some(DiagnosticSeverity::WARNING);
            diags.push(d);
        }
        // Two-phase publish, mirroring the reference: errors/warnings first
        // (fast), then the same set plus println INFORMATION results.  The
        // twin computes println values inline during elaboration, so it has
        // them already — but publishing twice keeps the client's UX (errors
        // land immediately) and the two-phase guard suite engine-agnostic.
        self.client.publish_diagnostics(uri.clone(), diags.clone(), version);
        if !printlns.is_empty() {
            let mut with_print = diags;
            for (span, s) in &printlns {
                if span.end_offset as usize > rope.len_bytes() {
                    continue;
                }
                let start_position = offset_to_position(span.start_offset as usize, &rope).unwrap_or_default();
                let end_position = offset_to_position(span.end_offset as usize, &rope).unwrap_or_default();
                let mut d = Diagnostic::new_simple(Range::new(start_position, end_position), s.clone());
                d.severity = Some(DiagnosticSeverity::INFORMATION);
                with_print.push(d);
            }
            self.client.publish_diagnostics(uri.clone(), with_print, version);
        }
        // The twin owns this file again: drop the stale "fell back" record so a
        // later decline is logged afresh.
        self.twin_fallback.remove(&uri_str);
        true
    }

    /// Process queued analysis jobs inline (latest-per-URI wins).
    ///
    /// Previously a dedicated worker thread drained this queue; running it
    /// on the main-loop thread after every dispatched message is
    /// equivalent: the coalescing window is the analysis itself (messages
    /// arriving during an analysis are queued by the connection channel and
    /// latest-wins-skipped on the next drain), and requests now always see
    /// the state produced by every message dispatched before them.
    /// `pending/processing/processed_signal` bookkeeping is kept so
    /// `completion_at`'s wait (a no-op now that draining is synchronous)
    /// still compiles unchanged.
    pub fn drain_analysis_jobs(&self) {
        // Drain all queued jobs, keeping only the latest per URI.
        // If user types faster than we can analyze, intermediate versions
        // are skipped — only the most recent content of each file matters.
        let latest: Vec<AnalysisJob> = {
            let mut latest: HashMap<String, AnalysisJob> = HashMap::new();
            let rx = self.job_receiver.lock().unwrap();
            if let Some(rx) = rx.as_ref() {
                while let Ok(job) = rx.try_recv() {
                    latest.insert(job.uri.to_string(), job);
                }
            }
            latest.into_iter().map(|(_, job)| job).collect()
        };

        for job in latest {
            let uri_str = job.uri.to_string();
            self.pending_uris.remove(&uri_str);
            {
                let (lock, _) = &*self.processed_signal;
                let mut processed = lock.lock().unwrap();
                processed.remove(&uri_str);
                drop(processed);
            }
            self.processing_uris.insert(uri_str.clone(), true);

            self.client.log_message(MessageType::LOG, format!("Worker starting job for version {:?}", job.version));
            self.process_file(&job.uri, &job.text, job.version);

            self.processing_uris.remove(&uri_str);
            let (lock, cvar) = &*self.processed_signal;
            let mut processed = lock.lock().unwrap();
            processed.insert(uri_str, true);
            cvar.notify_all();
        }
    }

    pub fn on_change<const MUT:bool>(&self, params: TextDocumentItem<'_>) {
        let start_all = std::time::Instant::now();
        let mut prof = Prof::new();
        // Fresh force-memo epoch: bounds the memory pinned by memo
        // keepalives of values that die with the previous elaboration.
        L13_namespace::force_memo_clear();
        self.client.log_message(MessageType::LOG, format!("change: {}", params.uri.as_str()));
        //dbg!(&params.version);
        let rope = ropey::Rope::from_str(params.text);
        self.document_map
            .insert(params.uri.to_string(), rope.clone());
        let now_id = self.document_id.get(params.uri.as_str())
            .map(|x| *x)
            .unwrap_or_else(|| self.next_path_id());
        self.document_id.insert(params.uri.to_string(), now_id);
        let start = std::time::Instant::now();
        // Collect all currently exported macros from the global table
        let global_macros: std::collections::HashMap<String, Vec<MacroRule>> = self.exported_macros.iter()
            .map(|entry| (entry.key().clone(), entry.value().clone()))
            .collect();
        if let Some((decls, parse_errs, new_exports, expansions)) = parser_with_macros(&preprocess(params.text), now_id, &global_macros) {
            prof.mark("parse+preprocess");
            self.client.log_message(MessageType::LOG, format!("parser {:?}", start.elapsed().as_secs_f32()));
            let parser_dur = start.elapsed().as_secs_f64();
            // Merge newly exported macros into the global table
            self.update_file_macros(params.uri.as_str(), &new_exports);
            // Store macro expansions for the "expand macro" feature
            self.macro_expansion_map.insert(params.uri.to_string(), expansions);
            let mut err_collect = vec![];
            // self.ast_map.insert(params.uri.to_string(), decls.clone());
            let mut i = self.infer.lock().unwrap();
            let mut c = self.cxt.lock().unwrap();
            let (mut ic, mut cc);
            let infer: &mut Infer;
            let cxt: &mut Cxt;
            if MUT {
                infer = &mut i;
                cxt = &mut c;
            } else {
                ic = i.clone();
                cc = c.clone();
                infer = &mut ic;
                cxt = &mut cc;
            };
            prof.mark("clone_infer_cxt");
            let mut terms = vec![];
            let start = std::time::Instant::now();
            // 求值预算看门狗（docs/l13-quirks-analysis-2026-10.md §4）：CLI
            // 显式 --max-infer-ms 在外层已设时这里不动（scope_default 只兜
            // 默认）；参考版 eval 循环里的 checkpoint 超时 panic 在下方
            // 逐 decl catch——把挂死降级为"锚定到 decl 的诊断 + 跳过剩余"。
            let _ref_budget = L13_namespace::eval_budget::scope_default(on_change_budget_ms());
            for tm in decls {
                let decl_start = std::time::Instant::now();
                let f0 = L13_namespace::FUNC_PROF.force.1.load(Ordering::Relaxed);
                let e0 = L13_namespace::FUNC_PROF.eval.1.load(Ordering::Relaxed);
                let q0 = L13_namespace::FUNC_PROF.quote.1.load(Ordering::Relaxed);
                let u0 = L13_namespace::FUNC_PROF.unify.1.load(Ordering::Relaxed);
                let v0 = L13_namespace::FUNC_PROF.v_app.1.load(Ordering::Relaxed);
                let inferred = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    infer.infer(cxt, tm.clone())
                })) {
                    Ok(r) => r,
                    Err(p) => {
                        if L13_namespace::eval_budget::is_timeout(p.as_ref()) {
                            let msg = format!(
                                "elaboration timed out after {} ms (possible non-terminating definition); remaining declarations skipped",
                                L13_namespace::eval_budget::current_budget_ms()
                                    .unwrap_or_else(on_change_budget_ms)
                            );
                            err_collect.push((
                                crate::L13_namespace::Error(
                                    decl_span(&tm).map(|_| msg.clone()),
                                    vec![],
                                ),
                                DiagnosticSeverity::ERROR,
                            ));
                            break;
                        }
                        // **dangling level 降级（2026-11-27 R24）**：这是引擎内部不变量
                        // 被破坏（known-diff #19：Val::Match 缺 pending），但**不能让宿主
                        // 会话崩掉**。落一条 ERROR 并跳过该文件剩余 decl——语义不变
                        // （该文件本来就是错的），服务存活。
                        if L13_namespace::eval_budget::is_dangling_level(p.as_ref()) {
                            let (ctx, lvl) = p
                                .downcast_ref::<L13_namespace::eval_budget::DanglingLevel>()
                                .map(|d| (d.ctx, d.lvl))
                                .unwrap_or((0, 0));
                            let msg = format!(
                                "internal: dangling elaboration-time variable (level {lvl} in a \
                                 context of level {ctx}); this declaration and the rest of the \
                                 file were skipped. The file is still rejected — this is a \
                                 known engine limitation, not a valid program"
                            );
                            err_collect.push((
                                crate::L13_namespace::Error(
                                    decl_span(&tm).map(|_| msg.clone()),
                                    vec![],
                                ),
                                DiagnosticSeverity::ERROR,
                            ));
                            break;
                        }
                        std::panic::resume_unwind(p)
                    }
                };
                match inferred {
                    Ok((x, _, new_cxt)) => {
                        if let DeclTm::Println(_, ref s, span) = x {
                            err_collect.push((
                                crate::L13_namespace::Error(span.map(|_| s.clone()), vec![]),
                                DiagnosticSeverity::INFORMATION
                            ))
                        }
                        terms.push(x);
                        *cxt = new_cxt;
                    },
                    Err(err) => {
                        err_collect.push((err, DiagnosticSeverity::ERROR));
                        // A2（docs/l13-quirks-analysis-2026-10.md §3.1）：失败
                        // decl 的名字进 failed_decls——下游引用命中时 "not in
                        // scope" 降级为「引用了上方失败的声明」，根因不再被
                        // 二阶错误淹没。
                        infer.note_failed_decl(&tm);
	                }
	                }
	                // 取出模式匹配分支中累积的额外类型错误，每个变成独立诊断
		                for err in infer.accumulated_errors.drain(..) {
		                    err_collect.push((err, DiagnosticSeverity::ERROR));
		                }
		                // HDL self-check warnings (hdl-check.typort close-check runs
		                // during the module class decl's elaboration): drain per decl
		                // and resolve each to the offending signal's source span.
		                for line in L13_namespace::take_fresh_check_issues(infer) {
		                    let anchor = decl_span(&tm);
		                    let span = check_issue_span(params.text, &line, anchor);
		                    let err = L13_namespace::Error(
		                        span.map(|_| L13_namespace::format_check_warning(&line)),
		                        vec![],
		                    );
		                    err_collect.push((err, DiagnosticSeverity::WARNING));
		                }
		                let f1 = L13_namespace::FUNC_PROF.force.1.load(Ordering::Relaxed);
		                let e1 = L13_namespace::FUNC_PROF.eval.1.load(Ordering::Relaxed);
		                let q1 = L13_namespace::FUNC_PROF.quote.1.load(Ordering::Relaxed);
		                let u1 = L13_namespace::FUNC_PROF.unify.1.load(Ordering::Relaxed);
		                let v1 = L13_namespace::FUNC_PROF.v_app.1.load(Ordering::Relaxed);
		                prof.decl(decl_label(&tm), decl_start.elapsed().as_secs_f64(), f1 - f0, e1 - e0, q1 - q0, u1 - u0, v1 - v0);
	            }
	            prof.mark("infer_loop");
	            self.client.log_message(MessageType::LOG, format!("infer {:?}", start.elapsed().as_secs_f32()));
            let infer_dur = start.elapsed().as_secs_f64();
            // Record timing for benchmark
            self.timings.lock().unwrap().push((
                params.uri.to_string(),
                parser_dur,
                infer_dur,
                start_all.elapsed().as_secs_f64(),
            ));
            let is_builtin = params.uri.scheme() == "builtin";
            if !is_builtin {
                self.type_map.insert(params.uri.to_string(), terms);
            }
            if MUT {
                // Prelude load path: drop the per-file tables accumulated in
                // the global infer.  Hover/inlay/completion requests read the
                // per-file snapshots stored below, never the global state.
                infer.clear_observation_tables();
                infer.shrink();
            }
            infer.mutable_map.write().unwrap().clear();
            let mut diags = Vec::new();
            let mut quickfixes_for_uri = HashMap::new();

            // 生成诊断（原有的 err_collect + parse errors）
            for (e, severity) in err_collect.into_iter().chain(parse_errs.into_iter().map(|e| (e.to_err(), DiagnosticSeverity::ERROR))) {
                if e.0.end_offset as usize > rope.len_bytes() {
                    continue;
                }
                let start_position = offset_to_position(e.0.start_offset as usize, &rope).unwrap_or_default();
                let end_position = offset_to_position(e.0.end_offset as usize, &rope).unwrap_or_default();
                let mut diagnostic = Diagnostic::new_simple(
                    Range::new(start_position, end_position),
                    e.0.data.clone(),
                );
                diagnostic.severity = Some(severity);

                // 如果有 Quick Fix 修复函数
                if !e.1.is_empty() {
                    // 生成唯一 ID（可用原子计数器或 UUID）
                    static NEXT_ID: AtomicU64 = AtomicU64::new(1);
                    let id = NEXT_ID.fetch_add(1, Ordering::SeqCst).to_string();
                    diagnostic.data = Some(serde_json::Value::String(id.clone()));

                    let mut code_actions: Vec<Box<dyn Fn() -> Option<String>>> = Vec::new();
                    for fix_fn in e.1.into_iter() {
                        let url = params.uri.clone();
                        code_actions.push(fix_fn);
                    }
                    if !code_actions.is_empty() {
                        quickfixes_for_uri.insert(id, code_actions);
                    }
                }
                diags.push(diagnostic);
            }
            prof.mark("diagnostics");

            // 发布诊断
            self.client.publish_diagnostics(params.uri.clone(), diags, params.version);
            // 存储 Quick Fix 映射（覆盖旧的）
            self.quickfix_map.insert(params.uri.to_string(), quickfixes_for_uri);
            if !is_builtin {
                if MUT {
                    self.hover_table.insert(params.uri.to_string(), infer.clone());
                } else {
                    // Store the elaborated snapshot by MOVING it (no deep clone
                    // of `meta`/trait tables); the local clone is replaced.
                    self.hover_table.insert(params.uri.to_string(), std::mem::replace(infer, Infer::new()));
                }
            }
            prof.mark("publish+snapshot");
        } else {
            // Parser returned None — file has syntax errors.
            // Clear any stale analysis results for this URI so the editor
            // doesn't show outdated hovers / type info from the last good parse.
            self.type_map.remove(params.uri.as_str());
            self.hover_table.remove(params.uri.as_str());
            self.twin_tables.remove(params.uri.as_str());
            self.quickfix_map.remove(params.uri.as_str());
            self.macro_expansion_map.remove(params.uri.as_str());
            self.remove_file_macros(params.uri.as_str());
            self.client
                .publish_diagnostics(params.uri.clone(), vec![Diagnostic::new_simple(
                    Range::new(
                        Position { line: 0, character: 0 },
                        Position { line: 0, character: 1 },
                    ), "parse error".to_owned())], params.version);
            self.timings.lock().unwrap().push((
                params.uri.to_string(),
                start_all.elapsed().as_secs_f64(),
                -1.0,
                start_all.elapsed().as_secs_f64(),
            ));
        }
        prof.report(params.uri.as_str(), 10);
        self.client.log_message(MessageType::LOG, format!("change {:?}", start_all.elapsed().as_secs_f32()));
    }

    // ── Cross-file dependency tracking (incremental rebuild) ────────────────

    /// Record `uri`'s freshly-parsed macro exports and rebuild `exported_macros`
    /// accounting for removed names: a macro name is dropped from the global
    /// table only when no other open file exports it (G5).
    fn update_file_macros(&self, uri: &str, new_exports: &HashMap<String, Vec<MacroRule>>) {
        let old: HashSet<String> = self.file_macros.get(uri)
            .map(|e| e.value().clone())
            .unwrap_or_default();
        let new: HashSet<String> = new_exports.keys().cloned().collect();
        // Insert/update this file's exports (last writer wins for name clashes).
        for (name, rules) in new_exports {
            self.exported_macros.insert(name.clone(), rules.clone());
        }
        // Drop names this file no longer exports, if no other file does.
        for name in old.difference(&new) {
            let others_export = self.file_macros.iter()
                .any(|e| e.key() != uri && e.value().contains(name));
            if !others_export {
                self.exported_macros.remove(name);
            }
        }
        if new.is_empty() {
            self.file_macros.remove(uri);
        } else {
            self.file_macros.insert(uri.to_string(), new);
        }
    }

    /// Remove a closed/failed file's macro exports from the global table
    /// (only the names no other open file exports).  Called on file close and
    /// on parse failure (G5/G8).
    fn remove_file_macros(&self, uri: &str) {
        if let Some((_, names)) = self.file_macros.remove(uri) {
            for name in names.iter() {
                let others_export = self.file_macros.iter()
                    .any(|e| e.value().contains(name));
                if !others_export {
                    self.exported_macros.remove(name);
                }
            }
        }
    }

    /// L2: completion items for `import <prefix>.<typed>` / `import <prefix>.{ <typed>`.
    /// Offers the first-level members of the namespace under `<prefix>` that
    /// start with the typed text.  Reads the global decl (works mid-edit even
    /// when the current file failed to parse).
    fn import_context_completions(&self, rope: &Rope, offset: usize, line: &str) -> Vec<CompletionItem> {
        let Some((prefix, typed)) = import_completion_prefix(line) else {
            return vec![];
        };
        let search = format!("{}.", prefix);
        let mut items = vec![];
        let cxt = self.cxt.lock().unwrap();
        for k in cxt.decl.keys() {
            let Some(rest) = k.strip_prefix(&search) else { continue };
            // Only first-level members (`Tree`, `foo` — not `Tree.mk`).
            if rest.contains('.') || !rest.starts_with(&typed) {
                continue;
            }
            let start = offset.checked_sub(typed.len()).unwrap_or(offset);
            let (Some(sp), Some(ep)) = (offset_to_position(start, rope), offset_to_position(offset, rope))
            else { continue };
            items.push(CompletionItem {
                label: rest.to_string(),
                insert_text: Some(rest.to_string()),
                text_edit: Some(CompletionTextEdit::Edit(TextEdit {
                    range: Range::new(sp, ep),
                    new_text: rest.to_string(),
                })),
                kind: Some(CompletionItemKind::FIELD),
                detail: Some(format!("{}.{}", prefix, rest)),
                ..Default::default()
            });
        }
        items.sort_by(|a, b| a.label.cmp(&b.label));
        items
    }

    /// L4: cross-file references.  The cursor is on a definition; find every
    /// open file's use of that definition.  Def-span identity is compared by
    /// path_id + offsets (`Span<()>` PartialEq only compares the payload).
    fn cross_file_references(&self, uri: &Url, offset: usize) -> Option<Vec<Location>> {
        let uri = normalize_builtin_uri(uri);
        let all_tables = self.all_hover_tables_owned();
        let semantic = all_tables.iter().find(|(u, _)| u == uri.as_str())?;
        // 目标定义三元组收进哈希集：下方对全量 hover 表逐条匹配（大文件
        // 单轮 2.4 万条 × targets 线性 any）由 O(1) 判定替代。
        let targets: rustc_hash::FxHashSet<(u32, u32, u32)> = semantic.1.iter()
            .filter(|x| x.1.contains(offset))
            .map(|x| (x.1.path_id, x.1.start_offset, x.1.end_offset))
            .collect();
        if targets.is_empty() {
            return Some(vec![]);
        }
        let mut ret: Vec<Location> = Vec::new();
        for (file_uri, hover_table) in &all_tables {
            let f_rope = self.document_map.get(file_uri.as_str())?.clone();
            for x in hover_table.iter() {
                if targets.contains(&(x.1.path_id, x.1.start_offset, x.1.end_offset)) {
                    // Macro-expansion splices rule-source tokens (their spans
                    // point into the macro DEFINITION file, e.g. hdl-macros)
                    // into the user document's hover table.  Such spans can
                    // exceed the current rope and must not be turned into
                    // locations against it — skip them (defensive; a doc's
                    // own tokens are always within bounds).
                    if x.0.end_offset as usize > f_rope.len_bytes() {
                        continue;
                    }
                    if let (Some(sp), Some(ep)) = (
                        offset_to_position(x.0.start_offset as usize, &f_rope),
                        offset_to_position(x.0.end_offset as usize, &f_rope),
                    ) {
                        if let Ok(u) = Url::parse(file_uri) {
                            ret.push(Location::new(u, Range::new(sp, ep)));
                        }
                    }
                }
            }
        }
        Some(ret)
    }

    /// L3: rename the definition under the cursor (and every cross-file use)
    /// to `new_name`.  For a qualified use (`mylib.foo`) only the last segment
    /// is replaced (`mylib.<new>`); bare identifiers are replaced whole.
    fn rename_at(&self, uri: &Url, offset: usize, new_name: &str) -> Option<WorkspaceEdit> {
        let locations = self.cross_file_references(uri, offset)?;
        let mut changes: HashMap<Url, Vec<TextEdit>> = HashMap::new();
        for loc in locations {
            let text = self.document_map.get(loc.uri.as_str())?;
            let start = position_to_offset(loc.range.start, &text)?;
            let end = position_to_offset(loc.range.end, &text)?;
            let span_text = text.byte_slice(start..end).to_string();
            let (edit_start, edit_end) = if let Some(dot) = span_text.rfind('.') {
                (start + dot + 1, end)
            } else {
                (start, end)
            };
            let te = TextEdit {
                range: Range::new(
                    offset_to_position(edit_start, &text)?,
                    offset_to_position(edit_end, &text)?,
                ),
                new_text: new_name.to_string(),
            };
            changes.entry(loc.uri.clone()).or_default().push(te);
        }
        Some(WorkspaceEdit {
            changes: Some(changes),
            document_changes: None,
            change_annotations: None,
        })
    }

    /// Recompute the dependency records for `uri` from its import/package decls.
    fn update_deps(&self, uri: &str, decls: &[Decl]) {
        // Clear stale records.
        if let Some(deps) = self.file_deps.get(uri) {
            for ns in deps.value().clone() {
                if let Some(mut d) = self.ns_dependents.get_mut(&ns) {
                    d.remove(uri);
                }
            }
        }
        self.file_deps.remove(uri);
        if let Some(nss) = self.file_namespaces.get(uri) {
            for ns in nss.value() {
                if let Some(mut p) = self.ns_providers.get_mut(ns) {
                    p.remove(uri);
                }
            }
        }
        self.file_namespaces.remove(uri);
        // Re-scan decls.
        let mut deps = HashSet::new();
        let mut namespaces: HashSet<String> = HashSet::new();
        for d in decls {
            match d {
                Decl::Import { prefix, .. } if !prefix.is_empty() => {
                    let ns_str = prefix.join(".");
                    deps.insert(ns_str.clone());
                    self.ns_dependents.entry(ns_str).or_default().insert(uri.to_string());
                }
                Decl::Package { path } => {
                    // G3: a file may declare several packages; record them all.
                    namespaces.insert(path.iter().map(|s| s.data.as_str()).collect::<Vec<_>>().join("."));
                }
                _ => {}
            }
        }
        if !namespaces.is_empty() {
            for ns in &namespaces {
                self.ns_providers.entry(ns.clone()).or_default().insert(uri.to_string());
            }
            self.file_namespaces.insert(uri.to_string(), namespaces);
        }
        if !deps.is_empty() {
            self.file_deps.insert(uri.to_string(), deps);
        }
    }

    /// Remove all dependency records involving `uri` (used on file close).
    fn clear_file_deps(&self, uri: &str) {
        if let Some(deps) = self.file_deps.get(uri) {
            for ns in deps.value().clone() {
                if let Some(mut d) = self.ns_dependents.get_mut(&ns) {
                    d.remove(uri);
                }
            }
        }
        self.file_deps.remove(uri);
        if let Some(nss) = self.file_namespaces.get(uri) {
            for ns in nss.value() {
                if let Some(mut p) = self.ns_providers.get_mut(ns) {
                    p.remove(uri);
                }
            }
        }
        self.file_namespaces.remove(uri);
    }

    /// True when namespace `ns` is a segment-boundary prefix of path `p`
    /// (`p == ns`, or `p` starts with `ns.`).  Used for G2: a provider's
    /// namespace covers every import path under it, so `package a.b` provides
    /// keys matched by `import a.b.C._` where `C` is a type in that package.
    fn ns_prefix_of(&self, ns: &str, p: &str) -> bool {
        p == ns || p.strip_prefix(ns).map_or(false, |rest| rest.starts_with('.'))
    }

    /// All dependents whose import path is under namespace `ns` (prefix match).
    fn dependents_under(&self, ns: &str) -> HashSet<String> {
        let mut out = HashSet::new();
        for e in self.ns_dependents.iter() {
            if self.ns_prefix_of(ns, e.key()) {
                out.extend(e.value().clone());
            }
        }
        out
    }

    /// All providers whose namespace is a prefix of import path `p`.
    fn providers_under(&self, p: &str) -> HashSet<String> {
        let mut out = HashSet::new();
        for e in self.ns_providers.iter() {
            if self.ns_prefix_of(e.key(), p) {
                out.extend(e.value().clone());
            }
        }
        out
    }

    /// DFS helper for `rebuild_set`: visit `f`, recursing into its namespace
    /// providers that are part of the rebuild set, then push `f`.
    fn visit_dep(&self, f: &str, set: &HashSet<String>, visited: &mut HashSet<String>, order: &mut Vec<String>) {
        if !visited.insert(f.to_string()) {
            return;
        }
        if let Some(deps) = self.file_deps.get(f) {
            for dep in deps.value().clone() {
                // G2: providers whose namespace is a prefix of the import path.
                let mut ps: Vec<String> = self.providers_under(&dep).into_iter().collect();
                ps.sort();
                for p in ps {
                    if set.contains(&p) {
                        self.visit_dep(&p, set, visited, order);
                    }
                }
            }
        }
        order.push(f.to_string());
    }

    /// Compute the set of files that must be rebuilt when `changed` changes:
    /// `changed` plus, transitively, every file that imports the namespaces
    /// provided by a file in the set.  Returned in topological order
    /// (dependencies before dependents).
    fn rebuild_set(&self, changed: &str) -> Vec<String> {
        let mut set: HashSet<String> = HashSet::new();
        let mut queue = vec![changed.to_string()];
        set.insert(changed.to_string());
        while let Some(f) = queue.pop() {
            if let Some(nss) = self.file_namespaces.get(&f) {
                for ns in nss.value().clone() {
                    // G2: dependents whose import path is under this namespace.
                    let deps: Vec<String> = self.dependents_under(&ns).into_iter().collect();
                    for d in deps {
                        if set.insert(d.clone()) {
                            queue.push(d);
                        }
                    }
                }
            }
        }
        let set_ref = set.clone();
        let mut order: Vec<String> = Vec::new();
        let mut visited: HashSet<String> = HashSet::new();
        let mut set_list: Vec<String> = set_ref.into_iter().collect();
        set_list.sort();
        for f in &set_list {
            self.visit_dep(f, &set_list.iter().cloned().collect(), &mut visited, &mut order);
        }
        order
    }

    /// Analyze a single file and publish its diagnostics (see
    /// [`Self::elaborate_with`] for the engine dispatch).
    fn elaborate(&self, uri: &Url, text: &str, version: Option<i32>) {
        self.elaborate_with(uri, text, version, None)
    }

    /// [`Self::elaborate`] with an optional pre-parsed file (see
    /// [`Self::parse_file`]).  `process_file` passes the parse it already made
    /// for the dependency scan, so a twin-owned file is parsed **once** per
    /// kick instead of twice (and the reference path re-parses only when the
    /// twin actually ran and declined).
    fn elaborate_with(
        &self,
        uri: &Url,
        text: &str,
        version: Option<i32>,
        pre: Option<ParsedFile>,
    ) {
        let uri_str = uri.to_string();
        if !self.twin_can_own(&uri_str) {
            // 该文件此前可能由 twin 拥有过（快照还在 twin_tables 里），后来
            // 加了 import / package 使 twin 不再能完整拥有它：旧快照必须立刻
            // 清掉。hover / completion / inlay 在 twin 模式下优先读
            // twin_tables，残留快照既占内存、又会拿上一版文本的 span 出结果，
            // 还会盖住紧接着的参考引擎结果。
            self.twin_tables.remove(&uri_str);
            // With `Engine::Reference` the twin never runs, so nothing "fell
            // back": only report the decline when the twin was selected.
            if self.engine == Engine::Twin {
                let mut why: Vec<String> = Vec::new();
                if let Some(deps) = self.file_deps.get(&uri_str) {
                    let mut names: Vec<&str> = deps.value().iter().map(|s| s.as_str()).collect();
                    names.sort_unstable();
                    why.push(format!("imports {}", names.join(", ")));
                }
                if let Some(ns) = self.file_namespaces.get(&uri_str) {
                    let mut names: Vec<&str> = ns.value().iter().map(|s| s.as_str()).collect();
                    names.sort_unstable();
                    why.push(format!("declares package {}", names.join(", ")));
                }
                self.note_twin_fallback(&uri_str, "cross-file", &why.join("; "));
            }
            // The twin never touched `pre`: hand it to the reference path.
            return self.elaborate_reference(uri, text, version, pre);
        }
        if self.twin_gate_distrusted.contains_key(&uri_str) {
            // Sticky HDL self-check demotion (see `twin_gate_distrusted`): the
            // twin's diagnostics were discarded for this file, so skip the
            // whole twin pass.  `twin_fallback_reason` still reports the gate.
            self.twin_tables.remove(&uri_str);
            return self.elaborate_reference(uri, text, version, pre);
        }
        if !self.document_id.contains_key(&uri_str) {
            // Defensive: `process_file` seeds the id before analysing, and
            // `remove_file` only re-elaborates open documents.
            self.note_twin_fallback(&uri_str, "no-document-id", "");
            return self.elaborate_reference(uri, text, version, pre);
        }
        let parsed: ParsedFile = match pre {
            Some(p) => p,
            None => match self.parse_file(&uri_str, text) {
                Some(p) => p,
                None => {
                    // `parser_with_macros` yields nothing at all — a total
                    // parse failure, unreachable today because the resilient
                    // lexer accepts any input (and a *syntax error* is not a
                    // decline: `parse_errs` reach both engines identically, so
                    // the twin publishes them itself).  The reference path
                    // publishes the synthetic "parse error" diagnostic for it.
                    self.twin_tables.remove(&uri_str);
                    self.note_twin_fallback(&uri_str, "no-parse-result", "");
                    return self.elaborate_reference(uri, text, version, None);
                }
            },
        };
        self.update_file_macros(&uri_str, &parsed.2);
        self.macro_expansion_map.insert(uri_str.clone(), parsed.3);
        if self.twin_elaborate(uri, text, version, &parsed.0, &parsed.1) {
            return;
        }
        // The twin ran and declined (untrusted error class, HDL self-check
        // gate, prelude/resident state).  The reference path consumes `Decl` by
        // value, so it re-parses instead of deep-cloning the AST.
        self.elaborate_reference(uri, text, version, None)
    }

    /// The one parse per kick: same call, same macro table and same `path_id`
    /// for both engines (the parser is shared, so the two engines see
    /// byte-identical `decls` and `parse_errs`).
    fn parse_file(&self, uri_str: &str, text: &str) -> Option<ParsedFile> {
        let now_id = self.document_id.get(uri_str).map(|x| *x).unwrap_or(0);
        let global_macros: std::collections::HashMap<String, Vec<MacroRule>> = self.exported_macros.iter()
            .map(|entry| (entry.key().clone(), entry.value().clone()))
            .collect();
        parser_with_macros(&preprocess(text), now_id, &global_macros)
    }

    /// Analyze a single file and publish its diagnostics.  The file's symbols
    /// are merged back into the *global* cxt.decl so other files can import
    /// them; on a type error the previous successful symbols are kept.
    ///
    /// `pre` reuses an already-computed parse (the reference path consumes
    /// `Decl` by value, so it takes ownership rather than borrowing).
    fn elaborate_reference(&self, uri: &Url, text: &str, version: Option<i32>, pre: Option<ParsedFile>) {
        let uri_str = uri.to_string();
        let rope = Rope::from_str(text);
        let parsed = match pre {
            Some(p) => Some(p),
            None => self.parse_file(&uri_str, text),
        };
        if let Some((decls, parse_errs, new_exports, expansions)) = parsed {
            self.update_file_macros(&uri_str, &new_exports);
            self.macro_expansion_map.insert(uri_str.clone(), expansions);
            let mut infer = self.infer.lock().unwrap();
            let mut cxt = self.cxt.lock().unwrap();
            // Local cxt = global copy minus this file's previous symbols.
            let mut local_cxt = cxt.clone();
            if let Some(keys) = self.file_symbols.get(&uri_str) {
                let m = Rc::make_mut(&mut local_cxt.decl);
                for k in keys.value().clone() {
                    // Removing a prim-backed entry (a user shadow of a
                    // builtin name) restores the prelude prim on merge:
                    // a prim-ness transition for the force memo.
                    if m.remove(k.as_str()).map_or(false, |e| e.5.is_some()) {
                        L13_namespace::prim_version_bump();
                    }
                }
            }
            // Also drop this file's previous namespace entries from the local
            // cxt (I4): the global still has them; if left in the local clone,
            // the write-back merge would re-add them alongside the freshly
            // re-registered ones → duplicate entries → ambiguous `x.method`.
            if let Some(entry) = self.file_namespace_regs.get(&uri_str) {
                let removed: std::collections::HashSet<usize> = entry.value().iter().map(|(p, _)| *p).collect();
                let keep: Vec<_> = local_cxt.namespace.iter()
                    .filter(|e| !removed.contains(&(Rc::as_ptr(&e.0) as usize)))
                    .cloned()
                    .collect();
                local_cxt.namespace = keep.iter().rev()
                    .fold(crate::list::List::new(), |l, e| l.prepend(e.clone()));
            }
            let before_keys: HashSet<SmolStr> = local_cxt.decl.keys().cloned().collect();
            let mut local_infer = infer.clone();
            // Phase 1 (fast): type-check without normalizing `println` args, so
            // tyck errors reach the client before the slow `nf` phase.
            local_infer.defer_println = true;
            // HDL self-check support: purge the previous pass's phase-2
            // leftovers — deferred-println normalization re-runs create-side
            // constructors after the mutable_map clear, re-appending check
            // lines that would otherwise land on this pass's first decl.
            let _ = L13_namespace::take_check_issues(&local_infer);


            let mut err_collect = vec![];
            let mut terms = vec![];
            // 同 on_change：参考版回落路径的求值预算看门狗（外层已设则不动）。
            let _ref_budget = L13_namespace::eval_budget::scope_default(on_change_budget_ms());
            for tm in decls {
                // HDL 警告锚点需在 infer 消费 tm 前取好——否则得为它深拷
                // 整棵 Decl AST（每 decl 一次，随文件线性）。
                let anchor = decl_span(&tm);
                // A2（§3.1）：同上在 tm 被 catch_unwind 闭包按值消费前预取
                // 失败名字（Err 分支只此一处可用）。
                let failed_names = L13_namespace::failed_decl_names(&tm);
                let inferred = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    local_infer.infer(&local_cxt, tm)
                })) {
                    Ok(r) => r,
                    Err(p) => {
                        if L13_namespace::eval_budget::is_timeout(p.as_ref()) {
                            let msg = format!(
                                "elaboration timed out after {} ms (possible non-terminating definition); remaining declarations skipped",
                                L13_namespace::eval_budget::current_budget_ms()
                                    .unwrap_or_else(on_change_budget_ms)
                            );
                            err_collect.push((
                                L13_namespace::Error(anchor.map(|_| msg.clone()), vec![]),
                                DiagnosticSeverity::ERROR,
                            ));
                            break;
                        }
                        if L13_namespace::eval_budget::is_dangling_level(p.as_ref()) {
                            let (ctx, lvl) = p
                                .downcast_ref::<L13_namespace::eval_budget::DanglingLevel>()
                                .map(|d| (d.ctx, d.lvl))
                                .unwrap_or((0, 0));
                            let msg = format!(
                                "internal: dangling elaboration-time variable (level {lvl} in a \
                                 context of level {ctx}); this declaration and the rest of the \
                                 file were skipped. The file is still rejected — this is a \
                                 known engine limitation, not a valid program"
                            );
                            err_collect.push((
                                L13_namespace::Error(anchor.map(|_| msg.clone()), vec![]),
                                DiagnosticSeverity::ERROR,
                            ));
                            break;
                        }
                        std::panic::resume_unwind(p)
                    }
                };
                match inferred {
                    Ok((x, _, new_cxt)) => {
                        terms.push(x);
                        local_cxt = new_cxt;
                    }
                    Err(err) => {
                        err_collect.push((err, DiagnosticSeverity::ERROR));
                        // A2（§3.1）：同 on_change——失败 decl 名义集，下游
                        // "not in scope" 降级提示。
                        local_infer.note_failed_names(failed_names);
                    }
                }
                for err in local_infer.accumulated_errors.drain(..) {
                    err_collect.push((err, DiagnosticSeverity::ERROR));
                }
                // HDL self-check warnings: attributed to the decl currently
                // being checked (the module close-check runs during the
                // module class decl's elaboration; replays are deduped in
                // take_fresh_check_issues via the CheckIssuesSeen global).
                // Each line is resolved to the offending signal's source span
                // in the module body (falling back to the module name span).
                for line in L13_namespace::take_fresh_check_issues(&local_infer) {
                    let span = check_issue_span(text, &line, anchor);
                    let err = L13_namespace::Error(
                        span.map(|_| L13_namespace::format_check_warning(&line)),
                        vec![],
                    );
                    err_collect.push((err, DiagnosticSeverity::WARNING));
                }
            }
            // 新增键 = after 中 before 没有的键。after 侧只借键收集（免
            // 每键全量 SmolStr 深拷 ×2），差集后的新增键（少数）才克隆。
            let new_keys: Vec<SmolStr> = {
                let after: HashSet<&SmolStr> = local_cxt.decl.keys().collect();
                after
                    .into_iter()
                    .filter(|k| !before_keys.contains(*k))
                    .cloned()
                    .collect()
            };
            // Decision 1-a: on type error, keep the previous successful symbols.
            let has_error = err_collect.iter().any(|(_, sev)| *sev == DiagnosticSeverity::ERROR);
            if !has_error {
                // 提交的 decl 值可能引用本文件 local_infer 的 meta 槽；把新增槽
                // 并入全局 Infer 模板，后续文件的 shallow clone 才能解析它们。
                infer.absorb_meta_tail(&local_infer);
                // Publish the elaborated decl map by Arc hand-off: the map is
                // immutable from here on (all writes go through make_mut
                // copy-on-write), so a full-table deep clone is unnecessary.
                cxt.decl = local_cxt.decl.clone();
                if new_keys.is_empty() {
                    self.file_symbols.remove(&uri_str);
                } else {
                    self.file_symbols.insert(uri_str.clone(), new_keys.into_iter().map(|k| k.to_string()).collect());
                }
                // I4-cross-file: sync inherent-impl namespace entries into the
                // global cxt.namespace so files importing this file's package
                // can dispatch `x.method`.  This file's previous entries are
                // dropped first (edits may change the method set), then the
                // fresh ones are merged (dedup by type-value pointer) and
                // tracked for removal on close.
                let old: std::collections::HashSet<usize> = self.file_namespace_regs.get(&uri_str)
                    .map(|r| r.value().iter().map(|(p, _)| *p).collect())
                    .unwrap_or_default();
                let keep: Vec<_> = cxt.namespace.iter()
                    .filter(|e| !old.contains(&(Rc::as_ptr(&e.0) as usize)))
                    .cloned()
                    .collect();
                cxt.namespace = keep.iter().rev()
                    .fold(crate::list::List::new(), |l, e| l.prepend(e.clone()));
                let mut regs: Vec<(usize, SmolStr)> = Vec::new();
                for entry in local_cxt.namespace.iter() {
                    let already = cxt.namespace.iter()
                        .any(|e| Rc::ptr_eq(&e.0, &entry.0));
                    if !already {
                        cxt.namespace = cxt.namespace.prepend(entry.clone());
                        regs.push((Rc::as_ptr(&entry.0) as usize, entry.2.clone()));
                    }
                }
                if regs.is_empty() {
                    self.file_namespace_regs.remove(&uri_str);
                } else {
                    self.file_namespace_regs.insert(uri_str.clone(), regs);
                }
            }
            let is_builtin = uri.scheme() == "builtin";
            if !is_builtin {
                self.type_map.insert(uri_str.clone(), terms);
            }
            local_infer.mutable_map.write().unwrap().clear();
            drop(infer);
            drop(cxt);
            let (mut diags, quickfixes_for_uri) = self.build_diags(&uri, &rope, err_collect, parse_errs);
            // Publish tyck errors first (fast path).
            self.client.publish_diagnostics(uri.clone(), diags.clone(), version);
            self.quickfix_map.insert(uri_str.clone(), quickfixes_for_uri);
            // Phase 2: normalize deferred `println`s, then re-publish with the
            // results still bundled alongside the current errors.
            if !local_infer.println_jobs.is_empty() {
                let start = std::time::Instant::now();
                let print_diags = self.println_info_diags(&local_infer, &rope);
                local_infer.println_jobs.clear();
                self.client.log_message(MessageType::LOG, format!("println nf {:?}", start.elapsed().as_secs_f32()));
                diags.extend(print_diags);
                self.client.publish_diagnostics(uri.clone(), diags, version);
            }
            // Store the elaborated snapshot for hover/inlay/completion requests
            // by MOVING it (no deep clone of `meta`/trait tables); the local
            // `local_infer` is replaced with a fresh instance.
            if !is_builtin {
                self.hover_table.insert(uri_str.clone(), std::mem::replace(&mut local_infer, Infer::new()));
            }
            // This is the reference fallback path, taken only when
            // `twin_elaborate` declined ownership (cross-file file, or twin
            // disabled).  Twin observation is not run here: its prelude-only
            // replay would miss the other files' symbols, and it costs a
            // replay per kick for snapshots that would immediately clear.
        } else {
            // Parse error: clear per-file analysis state, keep previous symbols.
            self.type_map.remove(uri.as_str());
            self.hover_table.remove(uri.as_str());
            self.twin_tables.remove(uri.as_str());
            self.quickfix_map.remove(uri.as_str());
            self.macro_expansion_map.remove(uri.as_str());
            self.remove_file_macros(&uri_str);
            self.client.publish_diagnostics(
                uri.clone(),
                vec![Diagnostic::new_simple(
                    Range::new(
                        Position { line: 0, character: 0 },
                        Position { line: 0, character: 1 },
                    ),
                    "parse error".to_owned(),
                )],
                version,
            );
        }
    }

    /// Convert collected errors into LSP diagnostics (and quick-fix mappings),
    /// without publishing — the caller publishes them (possibly more than once
    /// when deferred `println` results arrive in a second phase).
    fn build_diags(
        &self,
        uri: &Url,
        rope: &Rope,
        err_collect: Vec<(crate::L13_namespace::Error, DiagnosticSeverity)>,
        parse_errs: Vec<crate::L13_namespace::parser::IError>,
    ) -> (Vec<Diagnostic>, HashMap<String, Vec<Box<dyn Fn() -> Option<String>>>>) {
        let mut diags = Vec::new();
        let mut quickfixes_for_uri = HashMap::new();
        for (e, severity) in err_collect.into_iter().chain(parse_errs.into_iter().map(|e| (e.to_err(), DiagnosticSeverity::ERROR))) {
            if e.0.end_offset as usize > rope.len_bytes() {
                continue;
            }
            let start_position = offset_to_position(e.0.start_offset as usize, rope).unwrap_or_default();
            let end_position = offset_to_position(e.0.end_offset as usize, rope).unwrap_or_default();
            let mut diagnostic = Diagnostic::new_simple(
                Range::new(start_position, end_position),
                e.0.data.clone(),
            );
            diagnostic.severity = Some(severity);
            if !e.1.is_empty() {
                static NEXT_ID: AtomicU64 = AtomicU64::new(1);
                let id = NEXT_ID.fetch_add(1, Ordering::SeqCst).to_string();
                diagnostic.data = Some(serde_json::Value::String(id.clone()));
                let mut code_actions: Vec<Box<dyn Fn() -> Option<String>>> = Vec::new();
                for fix_fn in e.1.into_iter() {
                    code_actions.push(fix_fn);
                }
                if !code_actions.is_empty() {
                    quickfixes_for_uri.insert(id, code_actions);
                }
            }
            diags.push(diagnostic);
        }
        (diags, quickfixes_for_uri)
    }

    /// Phase 2 of a file analysis: normalize deferred `println` terms and turn
    /// the results into INFORMATION diagnostics (mirroring the pre-existing
    /// inline behavior).
    fn println_info_diags(
        &self,
        infer: &crate::L13_namespace::Infer,
        rope: &Rope,
    ) -> Vec<Diagnostic> {
        let mut diags = Vec::new();
        for job in &infer.println_jobs {
            // 延迟 println 的求值也在预算看门狗管辖内（docs §4 R2/R3）：
            // 超时（如超大字面量的链展开）跳过该条 note 并落一条诊断，
            // 而不是让 ElabTimeout 冲出排水点冻结主循环。
            let nf_tm = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                infer.nf(&job.decl, &job.env, &job.tm)
            })) {
                Ok(t) => t,
                Err(p) => {
                    if crate::L13_namespace::eval_budget::is_timeout(p.as_ref()) {
                        continue;
                    }
                    std::panic::resume_unwind(p);
                }
            };
            let s = pretty_tm(0, job.names.clone(), &nf_tm);
            if job.span.end_offset as usize > rope.len_bytes() {
                continue;
            }
            let start_position = offset_to_position(job.span.start_offset as usize, rope).unwrap_or_default();
            let end_position = offset_to_position(job.span.end_offset as usize, rope).unwrap_or_default();
            let mut diagnostic = Diagnostic::new_simple(
                Range::new(start_position, end_position),
                s.to_string(),
            );
            diagnostic.severity = Some(DiagnosticSeverity::INFORMATION);
            diags.push(diagnostic);
        }
        diags
    }

    /// Entry point for a changed file: update dependency records, compute the
    /// incremental rebuild set, and re-elaborate each affected file in order.
    pub fn process_file(&self, uri: &Url, text: &str, version: Option<i32>) {
        let start_all = std::time::Instant::now();
        // 与 did_* 写侧同归一化：本函数也被测试/CLI 直接以 file:// 调用，
        // memfs 作业进来的 URI 已在 did_change 归一化，这里兜底防直调漏网。
        let uri = normalize_builtin_uri(uri);
        self.client.log_message(MessageType::LOG, format!("change: {}", uri.as_str()));
        let uri_str = uri.to_string();
        self.document_map.insert(uri_str.clone(), Rope::from_str(text));
        let now_id = self.document_id.get(&uri_str)
            .map(|x| *x)
            .unwrap_or_else(|| self.next_path_id());
        self.document_id.insert(uri_str.clone(), now_id);
        if self.engine == Engine::L13a {
            self.elaborate_l13a(&uri, &uri_str, text, version, now_id);
            self.client.log_message(
                MessageType::LOG,
                format!("change {:?}", start_all.elapsed().as_secs_f32()),
            );
            return;
        }
        let global_macros: std::collections::HashMap<String, Vec<MacroRule>> = self.exported_macros.iter()
            .map(|entry| (entry.key().clone(), entry.value().clone()))
            .collect();
        // Parsed once here for the dependency scan; the same parse is handed to
        // the changed file's elaboration below (same text, same `path_id`, same
        // macro table), so a twin-owned file costs one parse per kick.
        let mut parsed: Option<ParsedFile> = parser_with_macros(&preprocess(text), now_id, &global_macros);
        if let Some((decls, _, _, _)) = &parsed {
            self.update_deps(&uri_str, decls);
        }
        let rebuild = self.rebuild_set(&uri_str);
        for f in &rebuild {
            let f_text = self.document_map.get(f).map(|r| r.to_string()).unwrap_or_default();
            if let Ok(f_url) = Url::parse(f) {
                let f_version = if f == &uri_str { version } else { None };
                // Only the changed file can reuse this kick's parse: the other
                // members of the rebuild set are re-elaborated from unchanged
                // text and parse on their own.
                let pre = if f == &uri_str { parsed.take() } else { None };
                self.elaborate_with(&f_url, &f_text, f_version, pre);
            }
        }
        self.client.log_message(MessageType::LOG, format!("change {:?}", start_all.elapsed().as_secs_f32()));
    }

    /// Remove a closed file's symbols from the global cxt and rebuild its dependents.
    pub fn remove_file(&self, uri: &Url) {
        let uri_str = uri.to_string();
        if self.engine == Engine::L13a {
            self.l13a_tables.remove(&uri_str);
            self.macro_expansion_map.remove(&uri_str);
            self.quickfix_map.remove(&uri_str);
            self.type_map.remove(&uri_str);
            return;
        }
        let dependents: Vec<String> = {
            let mut deps = HashSet::new();
            if let Some(nss) = self.file_namespaces.get(&uri_str) {
                for ns in nss.value().clone() {
                    // G2: dependents whose import path is under this namespace.
                    deps.extend(self.dependents_under(&ns));
                }
            }
            deps.into_iter().collect()
        };
        {
            let mut infer = self.infer.lock().unwrap();
            let mut cxt = self.cxt.lock().unwrap();
            if let Some(keys) = self.file_symbols.get(&uri_str) {
                let m = Rc::make_mut(&mut cxt.decl);
                for k in keys.value().clone() {
                    if m.remove(k.as_str()).map_or(false, |e| e.5.is_some()) {
                        L13_namespace::prim_version_bump();
                    }
                }
            }
            self.file_symbols.remove(&uri_str);
            // I4-cross-file: drop this file's merged namespace entries.
            if let Some((_, regs)) = self.file_namespace_regs.remove(&uri_str) {
                let removed: std::collections::HashSet<usize> = regs.iter().map(|(p, _)| *p).collect();
                let keep: Vec<_> = cxt.namespace.iter()
                    .filter(|e| !removed.contains(&(Rc::as_ptr(&e.0) as usize)))
                    .cloned()
                    .collect();
                cxt.namespace = keep.iter().rev()
                    .fold(crate::list::List::new(), |l, e| l.prepend(e.clone()));
            }
            drop(infer);
            drop(cxt);
        }
        self.clear_file_deps(&uri_str);
        self.type_map.remove(uri.as_str());
        self.hover_table.remove(uri.as_str());
        self.twin_tables.remove(uri.as_str());
        self.twin_fallback.remove(uri.as_str());
        self.twin_gate_distrusted.remove(uri.as_str());
        self.quickfix_map.remove(uri.as_str());
        self.macro_expansion_map.remove(uri.as_str());
        self.remove_file_macros(&uri_str);
        for f in dependents {
            if let Some(text) = self.document_map.get(&f).map(|r| r.to_string()) {
                if let Ok(f_url) = Url::parse(&f) {
                    self.elaborate(&f_url, &text, None);
                }
            }
        }
    }

    /// Goto-definition for macro invocations. The cursor is matched against
    /// the use-site spans recorded during parsing (`macro_expansion_map`):
    /// first against the macro name token span, then against the full
    /// invocation span. The matched expansion carries the definition span and
    /// path_id of the rule that actually matched, so the target resolves
    /// across files (e.g. the prelude's `hdl-macros.typort`).
    ///
    /// Note: the full `goto_definition` path uses `goto_macro_definition_name`
    /// first and only falls back to this method (which also matches the whole
    /// invocation span) when the semantic hover table has nothing for the
    /// cursor position.
    pub fn goto_macro_definition(&self, uri: &Url, offset: usize) -> Option<GotoDefinitionResponse> {
        let uri_str = uri.as_str();
        let exp = self.macro_expansion_at(&uri_str, offset, false)?;
        self.macro_def_location(uri, &exp)
    }

    /// Name-token-only variant of `goto_macro_definition`: the cursor must be
    /// inside the macro NAME token of an invocation. `goto_definition` uses
    /// this before the semantic hover table, so a click on the `calc` keyword
    /// jumps to `macro_rules calc` while a click on an identifier inside the
    /// macro body resolves to that identifier's own definition.
    pub fn goto_macro_definition_name(&self, uri: &Url, offset: usize) -> Option<GotoDefinitionResponse> {
        let uri_str = uri.as_str();
        let exp = self.macro_expansion_at(&uri_str, offset, true)?;
        self.macro_def_location(uri, &exp)
    }

    /// The `MacroExpansionInfo` whose span covers `offset`, preferring the
    /// innermost (smallest) match. With `name_only`, only the macro name token
    /// span matches; otherwise the full invocation span is the fallback.
    fn macro_expansion_at(
        &self,
        uri_str: &str,
        offset: usize,
        name_only: bool,
    ) -> Option<MacroExpansionInfo> {
        let expansions = self.macro_expansion_map.get(uri_str)?;
        let name_match = || expansions.iter()
            // Only expansions whose recorded `name` is an actual macro name
            // token at the call site participate in the name-token match.
            // Fragment-driven expansions (Expr inside a module/when body) use
            // the first call-site token as `name`; for a plain body statement
            // (`sum := a +^ b`) that token is user code, and clicking it must
            // NOT jump to the fragment macro's definition.
            .filter(|e| e.name_token_is_macro)
            .filter(|e| offset >= e.start_offset as usize && offset < e.start_offset as usize + e.name.len())
            .min_by_key(|e| e.end_offset - e.start_offset)
            .cloned();
        if name_only {
            name_match()
        } else {
            name_match().or_else(|| expansions.iter()
                .filter(|e| offset >= e.start_offset as usize && offset < e.end_offset as usize)
                .min_by_key(|e| e.end_offset - e.start_offset)
                .cloned())
        }
    }

    /// Resolve a matched expansion's definition location (macro_rules name
    /// token + defining file) into an LSP Location. `None` for built-in macros
    /// such as `stringify`, which have no textual definition.
    fn macro_def_location(&self, uri: &Url, exp: &MacroExpansionInfo) -> Option<GotoDefinitionResponse> {
        let uri_str = uri.as_str();
        let (def_start, def_end, def_path_id) = (
            exp.def_start_offset?,
            exp.def_end_offset?,
            exp.def_path_id?,
        );
        let def_uri = self.document_id.iter()
            .find(|e| *e.value() == def_path_id)
            .map(|e| Url::parse(e.key()).ok())
            .flatten()
            .unwrap_or_else(|| uri.clone());
        let def_rope = if def_uri.as_str() == uri_str {
            self.document_map.get(uri_str)?.clone()
        } else {
            self.document_map.get(def_uri.as_str())?.clone()
        };
        let start_position = offset_to_position(def_start as usize, &def_rope)?;
        let end_position = offset_to_position(def_end as usize, &def_rope)?;
        Some(GotoDefinitionResponse::Scalar(Location::new(
            def_uri,
            Range::new(start_position, end_position),
        )))
    }

    /// Full goto-definition logic shared by the LSP `textDocument/definition`
    /// handler and tests. Resolution order:
    ///
    /// 1. A click on a macro invocation's NAME token resolves to the matching
    ///    `macro_rules` declaration (e.g. the `calc` keyword → the calc macro).
    /// 2. Semantic resolution from the hover table. The most specific entry
    ///    (smallest span containing the cursor) wins — macro expansion emits
    ///    whole-invocation-span entries for its literal tokens, which are
    ///    larger than the user's own tokens, so identifiers written inside a
    ///    macro body (variables, functions, types) resolve to their own
    ///    definitions, not to the macro's.
    /// 3. Fallback: a cursor anywhere else inside a macro invocation with no
    ///    semantic entry (e.g. a macro argument naming a declaration) resolves
    ///    to the macro definition via the full invocation span.
    pub fn goto_definition_at(&self, uri: &Url, offset: usize) -> Option<GotoDefinitionResponse> {
        // 1. Macro name token → macro definition.
        if let Some(def) = self.goto_macro_definition_name(uri, offset) {
            return Some(def);
        }
        // 2. Semantic resolution (most specific entry wins, like hover).
        //    借用扫描：只取**赢家**的一份 owned 副本（原先先克隆整表再扫，
        //    实测 1599 条慢 74×、25609 条慢 78×）。
        let file_id = self.document_id.get(uri.as_str())?;
        let winner = self.with_hover_entries(uri.as_str(), |entries| {
            entries
                .iter()
                .filter(|x| x.0.path_id == *file_id)
                .filter(|x| x.0.contains(offset))
                .min_by_key(|x| x.0.end_offset - x.0.start_offset)
                .map(|x| (x.0, x.1))
        })?;
        // 无赢家（光标不在任何条目上）要**继续**走第 3 步宏回退，不能提前返回。
        let Some(winner) = winner else {
            return self.goto_macro_definition(uri, offset);
        };
        let winner = winner.1;
        let interval = {
            let def_span = &winner;
                // Look up the source file URI for the definition span's path_id
                let def_uri = self.document_id.iter()
                    .find(|e| *e.value() == def_span.path_id)
                    .map(|e| Url::parse(e.key()).ok())
                    .flatten()
                    .unwrap_or_else(|| uri.clone());
                let def_rope = if def_uri == *uri {
                    self.document_map.get(uri.as_str())?.clone()
                } else {
                    self.document_map.get(def_uri.as_str())?.clone()
                };
                let start_position = offset_to_position(def_span.start_offset as usize, &def_rope)?;
                let end_position = offset_to_position(def_span.end_offset as usize, &def_rope)?;
                Some(GotoDefinitionResponse::Scalar(Location::new(
                    def_uri,
                    Range::new(start_position, end_position),
                )))
        };

        if let Some(g) = interval {
            return Some(g);
        }
        // 3. Full-invocation fallback → macro definition.
        self.goto_macro_definition(uri, offset)
    }

    /// Completion handler body, kept on the generic `Backend<C>` so the real
    /// request path is directly exercised by integration tests (the concrete
    /// `LanguageServer for Backend<Client>` impl forwards to it).
    pub fn completion_at(&self, params: CompletionParams) -> Result<Option<CompletionResponse>> {
        let uri = params.text_document_position.text_document.uri;
        let uri = normalize_builtin_uri(&uri);
        let uri_str = uri.to_string();

        // Wait for any pending/ongoing analysis of this file to complete,
        // so completion_table reflects the most recent edit.
        {
            let (lock, cvar) = &*self.processed_signal;
            let mut processed = lock.lock().unwrap();
            let start = std::time::Instant::now();
            let timeout = Duration::from_millis(1500);
            while start.elapsed() < timeout
                && (self.pending_uris.contains_key(&uri_str)
                    || self.processing_uris.contains_key(&uri_str))
            {
                if processed.contains_key(&uri_str) {
                    break;
                }
                processed = cvar.wait_timeout(processed, Duration::from_millis(50)).unwrap().0;
            }
            processed.remove(&uri_str);
        }

        self.client.log_message(MessageType::LOG, "on completion".to_string());
        let position = params.text_document_position.position;
        let completions = || -> Option<Vec<CompletionItem>> {
            let rope = self.document_map.get(&uri.to_string())?;
            // Position -> byte offset, UTF-16 aware (same as hover/definition).
            // The old `try_line_to_char + character` math mixed char and byte
            // offsets, which drifted whenever a non-ASCII character appeared
            // before the cursor.
            let offset = position_to_offset(position, &rope)?;
            // L2: import-context completion — `import mylib.<prefix>` /
            // `import mylib.{ <prefix>`.  Runs even when the file is mid-edit
            // (incomplete import → parse error → hover_table absent).
            // 只取光标所在行的前缀（原实现拷贝光标前整个文档前缀再
            // rsplit——百 KB 文件每次补全白拷全文）。offset 恰在换行后
            // 时 byte_to_line 给下一行、line_to_byte==offset，切片为空，
            // 与原 rsplit 语义逐字一致。
            let off = offset.min(rope.len_bytes());
            let li = rope.byte_to_line(off);
            let line: String = rope.byte_slice(rope.line_to_byte(li)..off).to_string();
            let mut items = self.import_context_completions(&rope, offset, &line);
            let mut seen: HashSet<String> = items.iter().map(|i| i.label.clone()).collect();
            // Member-access completions need a successful analysis.
            // 借用扫描：成员补全要遍历全表，但不克隆（同 goto/inlay 的理由）。
            let completion_scan = self.with_completion_entries(uri.as_str(), |completion_table| {
                // Member-access entries are keyed to the RECEIVER's span (not
                // the whole `x.y` access).  The cursor's member prefix starts
                // one byte past the last `.` on the line; a candidate matches
                // only when the receiver's span ends exactly at that `.` —
                // covering the empty `p.` state, a typed prefix `p.xyz`, and a
                // nested trailing dot `outer.inner.`.  Keying by receiver
                // instead of the access span is what keeps the nested case
                // clean: in `outer.inner.` the inner `inner` access keys to
                // `outer` (which ends before the outer dot), so its fields can
                // never leak into the trailing dot's completion — only the
                // trailing empty member's receiver (`outer.inner`) touches that
                // dot.
                let prefix_start = member_prefix_start(&rope, offset).unwrap_or(offset);
                // The dot directly before the cursor's member prefix, if any.
                let dot_end = prefix_start.checked_sub(1);
                let filter = |span: &parser_lib::Span<()>| {
                    let end = span.end_offset as usize;
                    match dot_end {
                        // The receiver's span must end exactly at that dot,
                        // i.e. it is the expression right before the cursor.
                        Some(d) => {
                            end == d && rope.byte_slice(end..end + 1).chars().next() == Some('.')
                        }
                        None => false,
                    }
                };
                completion_table
                    .iter()
                    .filter(|(span, _)| filter(span))
                    .filter_map(|(span, name)| {
                        if !seen.insert(name.to_string()) {
                            return None;
                        }
                        // Replace the typed member prefix (`x.<le>` -> `x.<length>`)
                        // instead of relying on client-side word replacement.
                        let range = Range::new(
                            offset_to_position(prefix_start, &rope)?,
                            offset_to_position(offset, &rope)?,
                        );
                        Some(CompletionItem {
                            label: name.to_string(),
                            insert_text: Some(name.to_string()),
                            text_edit: Some(CompletionTextEdit::Edit(TextEdit {
                                range,
                                new_text: name.to_string(),
                            })),
                            kind: Some(CompletionItemKind::VARIABLE),
                            detail: Some(name.to_string()),
                            ..Default::default()
                        })
                    })
                    .for_each(|i| items.push(i));
                true
            });
            let _ = completion_scan;
            Some(items)
        }();
        Ok(completions.map(CompletionResponse::Array))
    }

    /// Inlay-hint handler body, kept on the generic `Backend<C>` so tests can
    /// exercise the real engine-routing path (the LSP trait impl forwards).
    pub fn inlay_hint_at(&self, raw_uri: &Url) -> Option<Vec<InlayHint>> {
        let uri = normalize_builtin_uri(raw_uri);
        // 借用扫描：inlay 要遍历全表，但只需要每条的 owned 副本（不克隆整表——
        // 实测克隆是纯拷贝，25609 条时 1084.8 µs vs 借用 13.9 µs）。
        let rope = self.document_map.get(uri.as_str())?;
        let ret = self.with_inlay_entries(uri.as_str(), |inlay| {
            let mut ret = Vec::new();
            for (offset, label) in inlay.iter() {
            // 单条越界（陈旧表）只跳过该条：旧实现 `?` 会让整个文件的
            // inlay 全部消失。
            let Some(position) = offset_to_position(*offset as usize, &rope) else {
                continue;
            };
                ret.push(InlayHint {
                    position,
                    label: InlayHintLabel::String(label.clone()),
                    kind: Some(InlayHintKind::TYPE),
                    text_edits: None,
                    tooltip: None,
                    padding_left: Some(true),
                    padding_right: None,
                    data: None,
                });
            }
            ret
        });
        ret
    }

    /// Seed the process-wide formatter options from
    /// `InitializeParams.initialization_options` (`{"format": {...}}`).
    /// Unknown/malformed settings are ignored, leaving defaults in place.
    pub fn apply_initialization_options(&self, init: Option<Value>) {
        let Some(fmt) = init.as_ref().and_then(|v| v.get("format")) else {
            return;
        };
        let Ok(s) = serde_json::from_value::<FormatSettings>(fmt.clone()) else {
            return;
        };
        let mut cfg = self.format_settings.lock().unwrap();
        if s.indent_width.is_some() {
            cfg.indent_width = s.indent_width.filter(|v| *v > 0);
        }
        if s.use_tabs.is_some() {
            cfg.use_tabs = s.use_tabs;
        }
        if s.max_blank_lines.is_some() {
            cfg.max_blank_lines = s.max_blank_lines;
        }
        if s.max_bytes.is_some() {
            cfg.max_bytes = s.max_bytes.filter(|v| *v > 0);
        }
    }

    /// Current full text of `uri` (normalized by the caller), preferring the
    /// live sync buffer and falling back to the analysed rope.
    fn document_text(&self, uri: &Url) -> Option<String> {
        let buffers = self.document_buffers.lock().unwrap_or_else(|e| e.into_inner());
        match buffers.get(uri.as_str()) {
            Some(t) => Some(t.to_string()),
            None => self.document_map.get(uri.as_str()).map(|r| r.to_string()),
        }
    }

    /// Merge the process-wide formatter config with per-request options.
    fn format_options(&self, options: &FormattingOptions) -> crate::format::FormatOptions {
        let s = *self.format_settings.lock().unwrap();
        let d = crate::format::FormatOptions::default();
        crate::format::FormatOptions {
            // Explicit initializationOptions wins; else the editor's tab size.
            indent_width: s.indent_width.unwrap_or(options.tab_size.max(1) as usize),
            use_tabs: s.use_tabs.unwrap_or(!options.insert_spaces),
            max_blank_lines: s.max_blank_lines.unwrap_or(d.max_blank_lines),
            max_bytes: s.max_bytes.unwrap_or(d.max_bytes),
        }
    }

    /// Core format-document logic shared by the LSP trait handler and tests.
    ///
    /// Returns `None` when the formatter declines (unsafe input), an empty edit
    /// list when the document is already formatted, or a single whole-document
    /// `TextEdit` replacing the buffer.
    pub fn format_document_at(
        &self,
        uri: &Url,
        options: &FormattingOptions,
    ) -> Option<Vec<TextEdit>> {
        let uri = normalize_builtin_uri(uri);
        // builtin:// 是只读虚拟文档（prelude）：回空编辑，不给只读文档发
        // 整卷 TextEdit（客户端会弹 read-only 编辑错误）。
        if uri.scheme() == "builtin" {
            return Some(Vec::new());
        }
        let text = self.document_text(&uri)?;
        let opts = self.format_options(options);
        let formatted = crate::format::format_document(&text, &opts)?;
        if formatted == text {
            return Some(Vec::new());
        }
        let rope = Rope::from_str(&text);
        let end = offset_to_position(text.len(), &rope)?;
        Some(vec![TextEdit {
            range: Range::new(Position::new(0, 0), end),
            new_text: formatted,
        }])
    }

    /// Core range-format logic. Returns `None` when the formatter declines, an
    /// empty edit list when the selected lines are already formatted, or one
    /// `TextEdit` replacing the selected whole-line span.
    pub fn format_range_at(
        &self,
        uri: &Url,
        range: Range,
        options: &FormattingOptions,
    ) -> Option<Vec<TextEdit>> {
        let uri = normalize_builtin_uri(uri);
        // builtin:// 只读虚拟文档：与 format_document_at 同守卫。
        if uri.scheme() == "builtin" {
            return Some(Vec::new());
        }
        let text = self.document_text(&uri)?;
        let opts = self.format_options(options);
        let mut start_line = range.start.line as usize;
        let mut end_line = range.end.line as usize;
        // A selection ending at column 0 of a line does not include that line.
        if end_line > start_line && range.end.character == 0 {
            end_line -= 1;
        }
        let edit = match crate::format::format_range(&text, &opts, start_line, end_line)? {
            Some(edit) => edit,
            // Declined? no — safely formatted but the range is already clean.
            None => return Some(Vec::new()),
        };
        let rope = Rope::from_str(&text);
        let start = offset_to_position(edit.start_byte, &rope)?;
        let end = offset_to_position(edit.end_byte, &rope)?;
        Some(vec![TextEdit {
            range: Range::new(start, end),
            new_text: edit.new_text,
        }])
    }
}

impl LanguageServer for Backend<Client> {
    fn initialize(&self, params: InitializeParams) -> Result<InitializeResult> {
        self.apply_initialization_options(params.initialization_options);
        Ok(InitializeResult {
            server_info: None,
            offset_encoding: None,
            capabilities: ServerCapabilities {
                text_document_sync: Some(TextDocumentSyncCapability::Options(
                    TextDocumentSyncOptions {
                        open_close: Some(true),
                        change: Some(TextDocumentSyncKind::INCREMENTAL),
                        save: Some(TextDocumentSyncSaveOptions::SaveOptions(SaveOptions {
                            include_text: Some(true),
                        })),
                        ..Default::default()
                    },
                )),
                hover_provider: Some(HoverProviderCapability::Simple(true)),
                inlay_hint_provider: Some(OneOf::Left(true)),
                completion_provider: Some(CompletionOptions {
                    resolve_provider: Some(false),
                    trigger_characters: Some(vec![".".to_string()]),
                    work_done_progress_options: Default::default(),
                    all_commit_characters: None,
                    completion_item: None,
                }),
                code_action_provider: Some(CodeActionProviderCapability::Simple(true)),
                execute_command_provider: Some(ExecuteCommandOptions {
                    commands: vec!["typort.applyQuickFix".to_string()],
                    work_done_progress_options: Default::default(),
                }),

                workspace: Some(WorkspaceServerCapabilities {
                    workspace_folders: Some(WorkspaceFoldersServerCapabilities {
                        supported: Some(true),
                        change_notifications: Some(OneOf::Left(true)),
                    }),
                    file_operations: None,
                }),
                definition_provider: Some(OneOf::Left(true)),
                references_provider: Some(OneOf::Left(true)),
                rename_provider: Some(OneOf::Left(true)),
                document_formatting_provider: Some(OneOf::Left(true)),
                document_range_formatting_provider: Some(OneOf::Left(true)),
                ..ServerCapabilities::default()
            },
        })
    }
    fn initialized(&self, _: InitializedParams) {
        debug!("initialized!");
    }

    fn shutdown(&self) -> Result<()> {
        Ok(())
    }

    fn did_open(&self, params: DidOpenTextDocumentParams) {
        // Skip builtin:// prelude files — they are already loaded during load_prelude()
        if params.text_document.uri.scheme() == "builtin" {
            return;
        }
        // 写侧与读侧同归一化：VS Code web 宿主的文档 URI 是 memfs://，读侧
        // 请求全部 normalize 成 file:// 键；写侧若按原始 memfs 键存，web 版
        // 的 hover/定义/诊断查找永远落空（整个特性死路）。
        let doc_uri = normalize_builtin_uri(&params.text_document.uri);
        // Store full text for incremental sync（rope 一份；作业直接移动
        // params 自带的 String，不再多克隆一份全文）
        let open_text = params.text_document.text;
        self.document_buffers.lock().unwrap_or_else(|e| e.into_inner()).insert(
            doc_uri.to_string(),
            Rope::from_str(&open_text),
        );
        let uri = doc_uri.to_string();
        self.pending_uris.insert(uri.clone(), true);
        let job = AnalysisJob {
            uri: doc_uri.clone(),
            text: open_text,
            version: Some(params.text_document.version),
        };
        self.job_sender.send(job).ok();
    }

    fn did_change(&self, params: DidChangeTextDocumentParams) {
        // Skip builtin:// prelude files — they are read-only virtual documents
        if params.text_document.uri.scheme() == "builtin" {
            return;
        }
        // 空 contentChanges 是合法 no-op：直接返回。旧实现对未 open 的 URI
        // 会落到 content_changes[0] 索引（越界 panic → document_buffers
        // Mutex 中毒）。
        if params.content_changes.is_empty() {
            return;
        }
        // Apply incremental edits to the stored document buffer（直接在常驻
        // rope 上编辑：position→offset 本就需要 rope，旧实现每键击的
        // String→Rope 全卷重建与写回 Rope→String 全卷拷贝都省掉；作业
        // 仍需一次 to_string，与旧 buffer.clone() 同价）
        let doc_uri = normalize_builtin_uri(&params.text_document.uri);
        let full_text = {
            let mut buffers = self.document_buffers.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(buffer) = buffers.get_mut(doc_uri.as_str()) {
                for change in &params.content_changes {
                    apply_content_change(buffer, change);
                }
                buffer.to_string()
            } else {
                // 无 buffer（did_open 未到达/被跳过）：按「从零开始」的语义
                // 应用整批 change（无 range 的项是全量替换，有 range 的项
                // clamp 到当前内容上增量应用），并把缓冲注册进
                // document_buffers，让后续 did_change 走正常增量路径。
                // 旧实现取 [0].text 当全文且不注册 buffer——增量片段被当
                // 成全文、后续 change 永远拿不到正确基线。
                let mut buffer = Rope::new();
                for change in &params.content_changes {
                    apply_content_change(&mut buffer, change);
                }
                buffers.insert(doc_uri.to_string(), buffer.clone());
                buffer.to_string()
            }
        };
        let uri = doc_uri.to_string();
        self.pending_uris.insert(uri.clone(), true);
        let job = AnalysisJob {
            uri: doc_uri.clone(),
            text: full_text,
            version: Some(params.text_document.version),
        };
        self.job_sender.send(job).ok();
    }

    fn did_save(&self, params: DidSaveTextDocumentParams) {
        // Skip builtin:// prelude files — they are read-only virtual documents
        if params.text_document.uri.scheme() == "builtin" {
            return;
        }
        if let Some(text) = params.text {
            let doc_uri = normalize_builtin_uri(&params.text_document.uri);
            let uri = doc_uri.to_string();
            self.pending_uris.insert(uri.clone(), true);
            let job = AnalysisJob {
                uri: doc_uri.clone(),
                text,
                version: None,
            };
            self.job_sender.send(job).ok();
        }
        debug!("file saved!");
    }
    fn did_close(&self, params: DidCloseTextDocumentParams) {
        debug!("file closed!");
        let uri = normalize_builtin_uri(&params.text_document.uri);
        // builtin:// 是服务端自带的虚拟文档（prelude），不由客户端管理：与
        // did_open/did_change/did_save 一致地跳过，避免关闭一个 prelude 标签页
        // 就把它的 document_map / document_id 条目删掉（hover 的 doc 注释、
        // 宏定义跳转、依赖者重建都靠它们）。
        if uri.scheme() == "builtin" {
            return;
        }
        let uri_str = uri.to_string();
        // 增量同步缓冲区（全文的又一份拷贝）最先释放。
        self.document_buffers.lock().unwrap_or_else(|e| e.into_inner()).remove(uri.as_str());
        // 关闭前已入队、尚未被 drain_analysis_jobs 取走的作业要丢掉：否则
        // drain 会把 process_file 跑一遍，document_map / document_id /
        // type_map / hover_table / file_symbols 全被重新插回来，等于没关。
        // 只筛掉这一个 URI，其余作业按原序重新入队，latest-wins 去抖语义不变。
        {
            let guard = self.job_receiver.lock().unwrap();
            if let Some(jobs) = guard.as_ref() {
                let mut keep: Vec<AnalysisJob> = Vec::new();
                while let Ok(job) = jobs.try_recv() {
                    if job.uri.as_str() != uri.as_str() {
                        keep.push(job);
                    }
                }
                for job in keep {
                    self.job_sender.send(job).ok();
                }
            }
        }
        // 先删 document_map / document_id：`remove_file` 只有在重建依赖者时
        // 才读 document_map，且读的是**别的**文件的文本；对本文件自己的条目
        // 提前删除正好让依赖者集合万一包含它自身时不会重新 elaborate 一遍
        // （那会把 type_map / hover_table / file_symbols 又插回来）。全文
        // (Rope) 与 path_id 原本是「只插不删」的常驻泄漏点，关掉就释放；
        // id 由单调计数器分配（见 `next_path_id`），不会把这个 id 复用给新文档。
        self.document_map.remove(&uri_str);
        self.document_id.remove(&uri_str);
        // remove_file 的输入是 file_symbols / file_namespaces /
        // file_namespace_regs / file_deps（它据此从全局 cxt 摘键、按命名空间
        // 找依赖者重建），这些必须在它跑完之后才轮到清 —— 它内部自行清理
        // type_map / hover_table / twin_tables / quickfix_map /
        // macro_expansion_map / file_macros，所以这里不重复做，也不提前删。
        // 旧实现在 file_symbols 不含该 URI 时直接 return：语法错误/空文件/
        // 只有 import·package 的文件关闭后，上面这些 per-file 表单就永远留着。
        self.remove_file(&uri);
        // 纯统计/信号类 per-URI 状态：关闭后不再有人查询（timings 只被
        // bin/cli.rs 在批量跑完后整体读取，LSP 路径下删自己那几行即可；
        // processed_signal/pending/processing 是「等待分析完成」的信号，
        // 文档已关就没有等待者）。
        self.timings.lock().unwrap().retain(|(u, _, _, _)| u != &uri_str);
        self.pending_uris.remove(&uri_str);
        self.processing_uris.remove(&uri_str);
        {
            let (lock, _) = &*self.processed_signal;
            lock.lock().unwrap().remove(&uri_str);
        }
    }

    fn hover(&self, params: HoverParams) -> Result<Option<Hover>> {
        Ok(self.hover_at(
            &params.text_document_position_params.text_document.uri,
            params.text_document_position_params.position,
        ))
    }

    fn inlay_hint(&self, params: InlayHintParams) -> Result<Option<Vec<InlayHint>>> {
        Ok(self.inlay_hint_at(&params.text_document.uri))
    }

    fn goto_definition(
        &self,
        params: GotoDefinitionParams,
    ) -> Result<Option<GotoDefinitionResponse>> {
        let definition = || -> Option<GotoDefinitionResponse> {
            let uri = params.text_document_position_params.text_document.uri;
            let uri = normalize_builtin_uri(&uri);
            let rope = self.document_map.get(uri.as_str())?;
            let position = params.text_document_position_params.position;
            let offset = position_to_offset(position, &rope)?;
            self.goto_definition_at(&uri, offset)
        };
        Ok(definition())
    }

    fn references(&self, params: ReferenceParams) -> Result<Option<Vec<Location>>> {
        let reference_list = || -> Option<Vec<Location>> {
            let uri = normalize_builtin_uri(&params.text_document_position.text_document.uri);
            let rope = self.document_map.get(uri.as_str())?;
            let offset = position_to_offset(params.text_document_position.position, &rope)?;
            self.cross_file_references(&uri, offset)
        }();
        Ok(reference_list)
    }

    fn rename(&self, params: RenameParams) -> Result<Option<WorkspaceEdit>> {
        let edit = || -> Option<WorkspaceEdit> {
            let uri = normalize_builtin_uri(&params.text_document_position.text_document.uri);
            let rope = self.document_map.get(uri.as_str())?;
            let offset = position_to_offset(params.text_document_position.position, &rope)?;
            self.rename_at(&uri, offset, &params.new_name)
        }();
        Ok(edit)
    }

    fn completion(&self, params: CompletionParams) -> Result<Option<CompletionResponse>> {
        self.completion_at(params)
    }

    fn formatting(&self, params: DocumentFormattingParams) -> Result<Option<Vec<TextEdit>>> {
        let uri = normalize_builtin_uri(&params.text_document.uri);
        Ok(self.format_document_at(&uri, &params.options))
    }

    fn range_formatting(
        &self,
        params: DocumentRangeFormattingParams,
    ) -> Result<Option<Vec<TextEdit>>> {
        let uri = normalize_builtin_uri(&params.text_document.uri);
        Ok(self.format_range_at(&uri, params.range, &params.options))
    }

    fn did_change_configuration(&self, _: DidChangeConfigurationParams) {
        debug!("configuration changed!");
    }

    fn did_change_workspace_folders(&self, _: DidChangeWorkspaceFoldersParams) {
        debug!("workspace folders changed!");
    }

    fn did_change_watched_files(&self, _: DidChangeWatchedFilesParams) {
        debug!("watched files have changed!");
    }

    fn execute_command(&self, params: ExecuteCommandParams) -> Result<Option<Value>> {
        if params.command == "typort.applyQuickFix" {
            let args = params.arguments;
            // 旧实现 args[0]/args[1] 直接索引 + serde unwrap：空参/单参/
            // 类型不符都会 panic 终结会话。参数畸形统一回 -32602（handler
            // 的 Err 由 dispatch_request! 转成错误响应，会话不受影响）。
            let bad_args = || crate::ls::Error {
                code: -32602,
                message: "Invalid arguments: expected [uri: string, id: string]".to_owned(),
            };
            let uri: String = serde_json::from_value(args.first().ok_or_else(bad_args)?.clone())
                .map_err(|_| bad_args())?;
            let id: String = serde_json::from_value(args.get(1).ok_or_else(bad_args)?.clone())
                .map_err(|_| bad_args())?;

			let result_text = if let Some(map) = self.quickfix_map.get(&uri) {
				if let Some(code_actions) = map.get(&id) {
					code_actions.iter().flat_map(|x| {
						x()
					}).next()
						.unwrap_or("failed to find a solution".to_owned())
				} else {
					"failed to find a solution".to_owned()
				}
			} else {
				"failed to find a solution".to_owned()
			};

            self.client.show_message(MessageType::INFO, format!("find a possible solution: {}", result_text));
        }
        Ok(None)
    }

    fn code_action(&self, params: CodeActionParams) -> Result<Option<CodeActionResponse>> {
        let uri = normalize_builtin_uri(&params.text_document.uri).to_string();
        if let Some(map) = self.quickfix_map.get(&uri) {
            let mut actions = Vec::new();
            for diagnostic in params.context.diagnostics {
                if let Some(data) = diagnostic.data {
                    if let Some(id) = data.as_str() {
                        if map.get(id).is_some() {
                            let command = Command {
                                title: "Canonical Quick Fix".to_string(),
                                command: "typort.applyQuickFix".to_string(),
                                arguments: Some(vec![
                                    serde_json::Value::String(uri.clone()),
                                    serde_json::Value::String(id.to_string()),
                                ]),
                            };
                            actions.push(CodeActionOrCommand::CodeAction(CodeAction {
                                title: "Search solution".to_string(),
                                kind: Some(CodeActionKind::QUICKFIX),
                                command: Some(command),
                                edit: None,
                                ..Default::default()
                            }));
                        }
                    }
                }
            }
            if !actions.is_empty() {
                return Ok(Some(actions));
            }
        }
        Ok(None)
    }
}

impl Backend<Client> {
    pub fn init(&self) -> std::result::Result<serde_json::Value, ProtocolError> {
        let server_capabilities = serde_json::to_value(
            self.initialize(Default::default()).unwrap().capabilities
        ).unwrap();
        self.client.connection.initialize(server_capabilities)
    }
    pub fn main_loop(&self) -> std::result::Result<(), Box<dyn Error + Sync + Send>> {
        self.client.log_message(MessageType::INFO, "starting example main loop".to_string());
        for msg in self.client.connection.receiver.clone() {
            match msg {
                Message::Request(req) => {
                    if self.client.connection.handle_shutdown(&req)? {
                        return Ok(());
                    }
                    // Requests must observe the state produced by every
                    // notification dispatched before them: process any
                    // pending analysis jobs first (the worker thread that
                    // used to do this concurrently is gone; draining here
                    // preserves the previous Mutex-blocking behavior with
                    // a bound of one analysis per request).
                    self.drain_analysis_jobs();
                    // Custom request: fetch prelude/builtin file content for virtual documents
                    if req.method == "typort-hdl/builtinContent" {
                        #[derive(Deserialize)]
                        struct BuiltinContentParams {
                            uri: String,
                        }
                        match serde_json::from_value::<BuiltinContentParams>(req.params) {
                            Ok(params) => {
                                let content = self.get_builtin_content(&params.uri);
                                let resp = Response { id: req.id, result: Some(serde_json::to_value(&content).unwrap()), error: None };
                                self.client.connection.sender.send(Message::Response(resp))?;
                            }
                            Err(_) => {
                                let resp = Response::new_err(req.id, -32602, "Invalid params: expected { uri: string }".into());
                                self.client.connection.sender.send(Message::Response(resp))?;
                            }
                        }
                        continue;
                    }
                    // Custom request: expand macro at cursor position
                    if req.method == "typort-hdl/expandMacro" {
                        #[derive(Deserialize)]
                        struct ExpandMacroParams {
                            uri: String,
                            position: lsp_types::Position,
                        }
                        #[derive(Serialize)]
                        struct ExpandMacroResult {
                            name: String,
                            range: lsp_types::Range,
                            expanded_text: String,
                        }
                        match serde_json::from_value::<ExpandMacroParams>(req.params) {
                            Ok(params) => {
                                // Normalize URI: parse into Url to handle builtin:/// vs builtin:/
                                // and ensure consistent casing on Windows.
                                let uri = Url::parse(&params.uri)
                                    .map(|u| normalize_builtin_uri(&u).to_string())
                                    .unwrap_or(params.uri);
                                self.client.log_message(MessageType::LOG,
                                    format!("expandMacro: uri={:?}, pos={}:{}",
                                        uri, params.position.line, params.position.character));
                                let has_expansions = self.macro_expansion_map.contains_key(&uri);
                                let has_doc = self.document_map.contains_key(&uri);
                                let expansions_count = self.macro_expansion_map.get(&uri).map(|e| e.len()).unwrap_or(0);
                                self.client.log_message(MessageType::LOG,
                                    format!("expandMacro: in map? {} ({} expansions), doc? {}",
                                        has_expansions, expansions_count, has_doc));
                                if !has_expansions {
                                    self.client.log_message(MessageType::LOG,
                                        format!("expandMacro: available uris in macro_expansion_map: {:?}",
                                            self.macro_expansion_map.iter().map(|e| e.key().clone()).collect::<Vec<_>>()));
                                }
                                let result = self.macro_expansion_map.get(&uri).and_then(|expansions| {
                                    let rope = self.document_map.get(&uri)?;
                                    let offset = position_to_offset(params.position, &rope)?;
                                    self.client.log_message(MessageType::LOG,
                                        format!("expandMacro: cursor byte offset={}", offset));
                                    let found = expansions.iter().find(|e| {
                                        offset >= e.start_offset as usize && offset < e.end_offset as usize
                                    });
                                    if found.is_none() {
                                        self.client.log_message(MessageType::LOG,
                                            format!("expandMacro: no match among {} expansions at offset {}",
                                                expansions.len(), offset));
                                        for (i, e) in expansions.iter().enumerate() {
                                            self.client.log_message(MessageType::LOG,
                                                format!("  expansion[{}]: name={:?} range={}-{}",
                                                    i, e.name, e.start_offset, e.end_offset));
                                        }
                                    }
                                    found.map(|e| {
                                        let start = offset_to_position(e.start_offset as usize, &rope)?;
                                        let end = offset_to_position(e.end_offset as usize, &rope)?;
                                        Some(ExpandMacroResult {
                                            name: e.name.clone(),
                                            range: lsp_types::Range::new(start, end),
                                            expanded_text: e.expanded_text.clone(),
                                        })
                                    }).flatten()
                                });
                                self.client.log_message(MessageType::LOG,
                                    format!("expandMacro: result={}", result.is_some()));
                                let resp = Response { id: req.id, result: Some(serde_json::to_value(&result).unwrap()), error: None };
                                self.client.connection.sender.send(Message::Response(resp))?;
                            }
                            Err(_) => {
                                let resp = Response::new_err(req.id, -32602, "Invalid params: expected { uri: string, position: { line: u32, character: u32 } }".into());
                                self.client.connection.sender.send(Message::Response(resp))?;
                            }
                        }
                        continue;
                    }
                    // Method-first 分派：旧实现对每条请求顺序试探
                    // `cast::<T>(req.clone())`——未知方法最多 12 次完整 JSON
                    // 深克隆（被支持的方法平均也要先白付 1-10 次克隆）。先比
                    // 方法名、命中才把 req 移进 cast（params 只反序列化一次）。
                    //
                    // 协议层失败的收尾全部是「回错误响应后继续」：cast 的
                    // JsonError 回 -32602，handler 的 Err 回其自带错误码。
                    // 旧实现里这两处分别走 panic! 和 `?`，一个畸形请求就能
                    // 终结 main_loop（服务端假死）。JsonError 不携带 id
                    // （lsp-server 0.7.8 只存 method/error），回包用分派前
                    // 克隆的 req_id。
                    let req_id = req.id.clone();
                    // 每个新请求开跑前清空取消集：单线程按序读取下，取消通
                    // 知总是晚于其目标请求被处理完，此刻集合里只可能是已完
                    // 成请求的陈旧条目，不清则永久泄漏。（取消本身在"分析
                    // 内联进主循环"的架构下结构性无效果——请求派发时其取消
                    // 必然尚未到达——此处仅做内存卫生。）
                    self.cancelled_requests.lock().unwrap_or_else(|e| e.into_inner()).clear();
                    let send_err = |id: RequestId, code: i32, message: String| -> std::result::Result<(), Box<dyn Error + Sync + Send>> {
                        let resp = Response::new_err(id, code, message);
                        Ok(self.client.connection.sender.send(Message::Response(resp))?)
                    };
                    macro_rules! dispatch_request {
                        ($ty:ty, $handler:ident) => {
                            match cast::<$ty>(req) {
                                Ok((id, params)) => match self.$handler(params) {
                                    Ok(result) => {
                                        let result = serde_json::to_value(&result).unwrap();
                                        let resp = Response { id, result: Some(result), error: None };
                                        self.client.connection.sender.send(Message::Response(resp))?;
                                    }
                                    Err(err) => send_err(id, err.code, err.message)?,
                                },
                                Err(ExtractError::JsonError { error, .. }) => {
                                    send_err(req_id.clone(), -32602, format!("Invalid params: {error}"))?;
                                }
                                Err(ExtractError::MethodMismatch(_)) => unreachable!("arm matched on req_method"),
                            }
                        };
                    }
                    let req_method = req.method.clone();
                    match req_method.as_str() {
                        GotoDefinition::METHOD => dispatch_request!(GotoDefinition, goto_definition),
                        HoverRequest::METHOD => dispatch_request!(HoverRequest, hover),
                        InlayHintRequest::METHOD => dispatch_request!(InlayHintRequest, inlay_hint),
                        References::METHOD => dispatch_request!(References, references),
                        Rename::METHOD => dispatch_request!(Rename, rename),
                        CodeActionRequest::METHOD => dispatch_request!(CodeActionRequest, code_action),
                        ExecuteCommand::METHOD => dispatch_request!(ExecuteCommand, execute_command),
                        Formatting::METHOD => dispatch_request!(Formatting, formatting),
                        RangeFormatting::METHOD => dispatch_request!(RangeFormatting, range_formatting),
                        Completion::METHOD => {
                            // 唯一带取消抑制的请求：handler 完成后若 id 已被
                            // $/cancelRequest 记录，则吞掉响应。
                            match cast::<Completion>(req) {
                                Ok((id, params)) => match self.completion(params) {
                                    Ok(result) => {
                                        let result = serde_json::to_value(&result).unwrap();
                                        if !self.cancelled_requests.lock().unwrap_or_else(|e| e.into_inner()).remove(&id) {
                                            let resp = Response { id, result: Some(result), error: None };
                                            self.client.connection.sender.send(Message::Response(resp))?;
                                        }
                                    }
                                    Err(err) => send_err(id, err.code, err.message)?,
                                },
                                Err(ExtractError::JsonError { error, .. }) => {
                                    send_err(req_id.clone(), -32602, format!("Invalid params: {error}"))?;
                                }
                                Err(ExtractError::MethodMismatch(_)) => unreachable!("arm matched on req_method"),
                            }
                        }
                        _ => {
                            // 未识别的请求按 JSON-RPC 规范回 -32601：旧实现
                            // 静默丢弃、永不回包，客户端的 promise 只能挂到
                            // 自身超时。（通知侧的 `_ => {}` 静默丢弃是正确
                            // 语义，不受影响。）
                            send_err(req_id, -32601, format!("Method not found: {req_method}"))?;
                        }
                    }
                }
                Message::Response(resp) => {
                }
                Message::Notification(not) => {
                    let is_cancel = not.method == "$/cancelRequest";
                    if is_cancel {
                        if let Ok(cancel) = serde_json::from_value::<CancelParams>(not.params) {
                            let rid = match cancel.id {
                                // lsp-types 与 lsp_server 的请求 id 都是 i32：
                                // 不存在截断问题；超范围数值在反序列化时即被拒。
                                NumberOrString::Number(n) => RequestId::from(n),
                                NumberOrString::String(s) => RequestId::from(s),
                            };
                            self.client.log_message(MessageType::LOG, format!("cancelled request {:?}", rid));
                            self.cancelled_requests.lock().unwrap_or_else(|e| e.into_inner()).insert(rid);
                        }
                    } else {
                        // 同请求侧：方法名先行（didSave 此前白付 3 次
                        // not.clone() 的全文深克隆）。
                        let not_method = not.method.clone();
                        match not_method.as_str() {
                            DidOpenTextDocument::METHOD => {
                                match on::<DidOpenTextDocument>(not) {
                                    Ok(params) => self.did_open(params),
                                    // 通知没有 id 可回包：畸形参数丢弃并记日志，
                                    // 不再 panic 终结会话。
                                    Err(ExtractError::JsonError { error, .. }) => {
                                        eprintln!("typort-lsp: dropping malformed {not_method} notification: {error}");
                                    }
                                    Err(ExtractError::MethodMismatch(_)) => unreachable!("arm matched on not_method"),
                                }
                            }
                            DidChangeTextDocument::METHOD => {
                                match on::<DidChangeTextDocument>(not) {
                                    Ok(params) => self.did_change(params),
                                    Err(ExtractError::JsonError { error, .. }) => {
                                        eprintln!("typort-lsp: dropping malformed {not_method} notification: {error}");
                                    }
                                    Err(ExtractError::MethodMismatch(_)) => unreachable!("arm matched on not_method"),
                                }
                            }
                            DidCloseTextDocument::METHOD => {
                                match on::<DidCloseTextDocument>(not) {
                                    Ok(params) => self.did_close(params),
                                    Err(ExtractError::JsonError { error, .. }) => {
                                        eprintln!("typort-lsp: dropping malformed {not_method} notification: {error}");
                                    }
                                    Err(ExtractError::MethodMismatch(_)) => unreachable!("arm matched on not_method"),
                                }
                            }
                            DidSaveTextDocument::METHOD => {
                                match on::<DidSaveTextDocument>(not) {
                                    Ok(params) => self.did_save(params),
                                    Err(ExtractError::JsonError { error, .. }) => {
                                        eprintln!("typort-lsp: dropping malformed {not_method} notification: {error}");
                                    }
                                    Err(ExtractError::MethodMismatch(_)) => unreachable!("arm matched on not_method"),
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            // After a notification (did* handlers enqueue analysis jobs):
            // when more messages are already waiting, defer processing so a
            // typing burst coalesces to its latest version; otherwise run
            // the pending analysis now so diagnostics track the last edit
            // immediately.
            if self.client.connection.receiver.is_empty() {
                self.drain_analysis_jobs();
            }
        }
        // 通道关闭但从未收到 shutdown：客户端未握手直接 exit（LSP 规范要求
        // 视为异常退出，exit code 1）或 EOF（客户端崩溃）。旧实现同样返回
        // Ok(())，宿主无法区分正常关闭与崩溃。回 Err 让进程以非零码退出
        // （run_lsp_server → CLI main 的 `?` 链）。
        Err("client closed connection without shutdown".into())
    }
}

/// Normalize a builtin:// URI for map lookups.
/// VS Code serializes builtin:/// → builtin:/ (empty authority → no //),
/// but our maps store keys with builtin:///.
fn normalize_builtin_uri(uri: &Url) -> Url {
    let s = uri.as_str();
    if s.starts_with("builtin:/") && !s.starts_with("builtin://") {
        if let Ok(normalized) = Url::parse(&s.replacen("builtin:/", "builtin:///", 1)) {
            return normalized;
        }
    }
    // VSCode may use memfs:// scheme for in-memory virtual files;
    // normalize to file:// to match keys in document_map / macro_expansion_map.
    // 走字符串替换而非 set_scheme：memfs（非 special）→ file（special）的
    // scheme 切换语义依赖 url 版本行为，失败时 set_scheme 静默返回原 URL，
    // 归一化会整个失效。
    if uri.scheme() == "memfs" {
        if let Ok(normalized) = Url::parse(&uri.as_str().replacen("memfs://", "file://", 1)) {
            return normalized;
        }
    }
    uri.clone()
}

pub struct TextDocumentItem<'a> {
    pub uri: Url,
    pub text: &'a str,
    pub version: Option<i32>,
}

pub fn offset_to_position(offset: usize, rope: &Rope) -> Option<Position> {
    let line = rope.try_byte_to_line(offset).ok()?;
    let line_byte_start = rope.try_line_to_byte(line).ok()?;
    let line_text = rope.line(line);
    // Convert byte offset to UTF-16 code unit column position
    let mut column = 0u32;
    let mut byte_i = 0usize;
    for ch in line_text.chars() {
        if line_byte_start + byte_i >= offset {
            break;
        }
        column += ch.len_utf16() as u32;
        byte_i += ch.len_utf8();
    }
    Some(Position::new(line as u32, column))
}

pub fn position_to_offset(position: Position, rope: &Rope) -> Option<usize> {
    let line_byte_start = rope.try_line_to_byte(position.line as usize).ok()?;
    let line_text = rope.line(position.line as usize);
    // LSP 语义：character 超出**行内容**长度时收敛到行末——不能滑进换行符
    // （CRLF 下旧实现会落在 \r 与 \n 之间，拆散终止符）乃至下一行行首。
    // 行切片含终止符，先量出内容长度（排除 \n 及紧邻 \n 的 \r）再 clamp。
    let mut content_utf16 = 0u32;
    let mut chars = line_text.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\n' || (ch == '\r' && chars.peek() == Some(&'\n')) {
            break;
        }
        content_utf16 += ch.len_utf16() as u32;
    }
    // Convert UTF-16 code unit column to byte offset within line
    let mut col_byte_offset = 0usize;
    let mut utf16_count = 0u32;
    for ch in line_text.chars() {
        if utf16_count >= position.character.min(content_utf16) {
            break;
        }
        col_byte_offset += ch.len_utf8();
        utf16_count += ch.len_utf16() as u32;
    }
    Some(line_byte_start + col_byte_offset)
}

/// 越界端点的 clamp 解析：position_to_offset 只在**行号**超界时失败
/// （character 越界在函数内部已 clamp 到行内容末尾），此时把端点钉到
/// 文档末尾。did_change 的增量编辑用它替代旧的「整卷替换」兜底。
fn clamped_position_offset(position: Position, rope: &Rope) -> usize {
    position_to_offset(position, rope).unwrap_or_else(|| rope.len_bytes())
}

/// 把单个 content change 应用到 rope。无 range 为全量替换；有 range 先
/// clamp 两端再增量应用（start > end 的畸形 range 按交换序处理，避免
/// ropey 对逆序区间的 panic）。
fn apply_content_change(buffer: &mut Rope, change: &TextDocumentContentChangeEvent) {
    match change.range {
        Some(range) => {
            let start = clamped_position_offset(range.start, buffer);
            let end = clamped_position_offset(range.end, buffer);
            let (start, end) = if start <= end { (start, end) } else { (end, start) };
            // ropey 的 remove/insert 用 char 偏移
            let start_char = buffer.byte_to_char(start);
            let end_char = buffer.byte_to_char(end);
            buffer.remove(start_char..end_char);
            buffer.insert(start_char, &change.text);
        }
        None => *buffer = Rope::from_str(&change.text),
    }
}

/// Byte offset of the start of the member name being completed at `offset`:
/// one past the last `.` on the same line before the cursor.  The completion's
/// text edit replaces exactly the typed member prefix (`x.<le>` -> `x.<len>`).
/// Falls back to `offset` (pure insertion) when no dot precedes the cursor.
pub fn member_prefix_start(rope: &Rope, offset: usize) -> Option<usize> {
    let line = rope.try_byte_to_line(offset).ok()?;
    let line_byte_start = rope.try_line_to_byte(line).ok()?;
    let mut dot: Option<usize> = None;
    let mut byte_i = line_byte_start;
    for ch in rope.line(line).chars() {
        if byte_i >= offset {
            break;
        }
        if ch == '.' {
            dot = Some(byte_i);
        }
        byte_i += ch.len_utf8();
    }
    dot.map(|d| d + 1)
}

/// For a line like `import mylib.<typed>` or `import mylib.{ a, <typed>`,
/// return the namespace prefix and the typed member prefix.  None when the
/// cursor is not inside an import statement.
fn import_completion_prefix(line: &str) -> Option<(String, String)> {
    let rest = line.trim_start().strip_prefix("import")?.trim_start();
    if rest.is_empty() {
        return None;
    }
    let last_dot = rest.rfind('.');
    let last_brace = rest.rfind('{');
    let sep = match (last_dot, last_brace) {
        (Some(d), Some(b)) => d.max(b),
        (Some(d), None) => d,
        (None, Some(b)) => b,
        (None, None) => return None,
    };
    let prefix = rest[..sep]
        .trim_end_matches(|c| c == '{' || c == ' ' || c == '\t')
        .trim_end_matches('.');
    if prefix.is_empty() {
        return None;
    }
    let mut typed = rest[sep + 1..].trim_start();
    if let Some(c) = typed.rfind(',') {
        typed = typed[c + 1..].trim_start();
    }
    Some((prefix.to_string(), typed.to_string()))
}

pub fn cast<R>(req: Request) -> std::result::Result<(RequestId, R::Params), ExtractError<Request>>
where
    R: lsp_types::request::Request,
    R::Params: serde::de::DeserializeOwned,
{
    req.extract(R::METHOD)
}

pub fn on<N>(not: lsp_server::Notification) -> std::result::Result<N::Params, ExtractError<lsp_server::Notification>>
where
    N: lsp_types::notification::Notification,
    N::Params: serde::de::DeserializeOwned,
{
    not.extract(N::METHOD)
}

use std::fs;

pub fn run_lsp_server() -> std::result::Result<(), Box<dyn Error + Sync + Send>> {
    // Note that we must have our logging only write out to stderr.
    eprintln!("starting generic LSP server");

    // This is a workaround for a deadlock issue in WASI libc.
    // See https://github.com/WebAssembly/wasi-libc/pull/491
    let _ = fs::metadata("/workspace");

    // Create the transport. Includes the stdio (stdin and stdout) versions.
    // Reads/writes are chunked to 64 KiB per call, so large JSON frames
    // (didOpen payloads, big publishDiagnostics) survive WASI runtimes with
    // per-call buffer limits; desktop behavior is unchanged.
    let (connection, io_threads) = lsp_stdio::stdio();

    // When the "stdio-monitor" feature is enabled, wrap the connection with
    // proxy threads that dump the full wire format (Content-Length + JSON body)
    // to stderr for debugging LSP protocol issues.
    #[cfg(not(feature = "stdio-monitor"))]
    let connection = connection;
    #[cfg(feature = "stdio-monitor")]
    let connection = create_monitored_connection(connection);

    // Run the server and wait for the two threads to end.  The server starts
    // on L13a unless `TYPORT_LSP_ENGINE` selects `reference` or `twin`.
    let backend = Backend::new_with_engine(Client { connection }, Engine::lsp_default());
    eprintln!("typort: lsp engine = {:?}", backend.engine);
    let _initialization_params = match backend.init() {
        Ok(it) => it,
        Err(e) => {
            let disconnected = e.channel_is_disconnected();
            // 同 main-loop 收尾：writer 通道的唯一发送端在 `backend` 里，
            // 不先释放则 `io_threads.join()` 等 writer 线程永久挂起。
            drop(backend);
            if disconnected {
                io_threads.join()?;
            }
            return Err(e.into());
        }
    };

    // 在 init 握手完成后加载 prelude，避免 diagnostics 发送在握手之前
    backend.load_prelude();
    // 分析任务由 main_loop 内联排水处理（原 worker 线程已合并，见
    // `drain_analysis_jobs`），不再需要单独的工作线程。

    let main_result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        backend.main_loop()
    }));
    match main_result {
        Ok(result) => { result?; }
        Err(panic_err) => {
            // Engine-guard payloads are typed; name them and say what to do
            // instead of "unknown panic" (see `describe_panic_payload`).
            let msg = describe_panic_payload(&*panic_err);
            eprintln!("main loop panicked: {}", msg);
            // 崩溃必须与正常关闭可区分——这正是 09c78e9 的修复口径，但旧实现
            // 在这里吞掉 panic 后继续走到 `Ok(())`，宿主把真崩溃当正常关闭
            // （反之"无 shutdown 断连"却 exit 1）。这里也**不能**先 join：
            // main_loop 已死、无人消费消息，两个 IO 线程仍在跑，join 只会把
            // 崩溃表现成挂起。直接回 Err，由进程退出带走线程。
            return Err(format!("main loop panicked: {msg}").into());
        }
    }
    // `Connection.sender` 是 writer 通道的唯一发送端，且被 `backend` 持有：
    // 不先释放，writer 线程的 `writer_receiver.into_iter()` 永不返回（通道
    // 未断开），下面的 join 永久挂起——正常 shutdown 后进程不退出，
    // "shutting down server" 打不出来，编辑器只能强杀（常驻孪生 ~430MB 一起
    // 留下）。上游 lsp-server 的示例没有这个问题，因为它的 main_loop 按值
    // 吃掉 Connection，函数返回时发送端随手一起 drop。
    drop(backend);
    io_threads.join()?;

    // Shut down gracefully.
    eprintln!("shutting down server");
    Ok(())
}

#[cfg(feature = "stdio-monitor")]
fn create_monitored_connection(connection: lsp_server::Connection) -> lsp_server::Connection {
    #[derive(serde::Serialize)]
    struct JsonRpcMsg {
        jsonrpc: &'static str,
        #[serde(flatten)]
        msg: lsp_server::Message,
    }
    let (monitored_tx, monitored_rx) = crossbeam_channel::bounded::<lsp_server::Message>(64);
    let orig_sender = connection.sender.clone();
    let seq = std::sync::Arc::new(std::sync::atomic::AtomicU64::new(0));
    let seq_clone = seq.clone();
    std::thread::spawn(move || {
        while let Ok(msg) = monitored_rx.recv() {
            let n = seq_clone.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let json = serde_json::to_string(&JsonRpcMsg { jsonrpc: "2.0", msg }).unwrap();
            let header = format!("Content-Length: {}\r\n\r\n", json.len());
            eprintln!("[STDOUT #{:04}] {}", n, header);
            for line in json.lines() {
                eprintln!("[STDOUT #{:04}] {}", n, line);
            }
            eprintln!("[STDOUT #{:04}] (end, {} bytes total)", n, header.len() + json.len());
            let reconstructed: lsp_server::Message = serde_json::from_str(&json).unwrap();
            if orig_sender.send(reconstructed).is_err() {
                eprintln!("[STDOUT] channel closed, stopping monitor");
                break;
            }
        }
    });
    let (stdin_tx, stdin_rx) = crossbeam_channel::bounded::<lsp_server::Message>(64);
    let orig_receiver = connection.receiver.clone();
    std::thread::spawn(move || {
        while let Ok(msg) = orig_receiver.recv() {
            let json = serde_json::to_string(&JsonRpcMsg { jsonrpc: "2.0", msg }).unwrap();
            let header = format!("Content-Length: {}\r\n\r\n", json.len());
            eprintln!("[STDIN ] {}", header);
            for line in json.lines() {
                eprintln!("[STDIN ] {}", line);
            }
            eprintln!("[STDIN ] (end, {} bytes total)", header.len() + json.len());
            let reconstructed: lsp_server::Message = serde_json::from_str(&json).unwrap();
            if stdin_tx.send(reconstructed).is_err() {
                eprintln!("[STDIN] channel closed, stopping monitor");
                break;
            }
        }
    });
    lsp_server::Connection {
        sender: monitored_tx,
        receiver: stdin_rx,
    }
}

#[cfg(test)]
mod l13a_engine_tests;

#[cfg(test)]
mod engine_default_tests {
    use super::Engine;

    #[test]
    fn lsp_default_engine_is_l13a_unless_explicitly_overridden() {
        assert_eq!(Engine::lsp_engine_for_env(None), Engine::L13a);
        assert_eq!(Engine::lsp_engine_for_env(Some("")), Engine::L13a);
        assert_eq!(Engine::lsp_engine_for_env(Some("l13a")), Engine::L13a);
        assert_eq!(Engine::lsp_engine_for_env(Some("L13A")), Engine::L13a);
        assert_eq!(Engine::lsp_engine_for_env(Some("typo")), Engine::L13a);
        assert_eq!(Engine::lsp_engine_for_env(Some("twin")), Engine::Twin);
        assert_eq!(Engine::lsp_engine_for_env(Some("TWIN")), Engine::Twin);
        assert_eq!(Engine::lsp_engine_for_env(Some("reference")), Engine::Reference);
    }
}

#[cfg(all(test, feature = "l13-ref"))]
// L13 Reference 专属：package/import 命名空间层只在参考引擎里实现（2026-12-23 封印测试面）。
mod namespace_l2_tests {
    use super::*;
    use crate::client::CliClient;

    #[test]
    fn import_completion_prefix_parses_forms() {
        assert_eq!(import_completion_prefix("import mylib."), Some(("mylib".into(), "".into())));
        assert_eq!(import_completion_prefix("import mylib.fo"), Some(("mylib".into(), "fo".into())));
        assert_eq!(import_completion_prefix("import mylib.Tree."), Some(("mylib.Tree".into(), "".into())));
        assert_eq!(import_completion_prefix("import mylib.{ "), Some(("mylib".into(), "".into())));
        assert_eq!(import_completion_prefix("import mylib.{ a, fo"), Some(("mylib".into(), "fo".into())));
        assert_eq!(import_completion_prefix("  import mylib.fo"), Some(("mylib".into(), "fo".into())));
        assert_eq!(import_completion_prefix("import"), None);
        assert_eq!(import_completion_prefix("import "), None);
        assert_eq!(import_completion_prefix("def f = 1"), None);
        assert_eq!(import_completion_prefix(""), None);
    }

    #[test]
    fn import_context_completion_offers_first_level_members() {
        let b = Arc::new(Backend::new(CliClient::new()));
        b.load_prelude_skip_hdl();
        b.process_file(
            &Url::parse("file:///a.typort").unwrap(),
            "package mylib\n\ndef foo(x: Nat): Nat = succ x\n\nstruct Tree {\n    h: Nat\n}\n",
            Some(1),
        );
        // Cursor right after `import mylib.` → offer all first-level members.
        let text = "import mylib.";
        let rope = Rope::from_str(text);
        let items = b.import_context_completions(&rope, text.len(), text);
        let labels: Vec<String> = items.iter().map(|i| i.label.clone()).collect();
        assert!(labels.iter().any(|l| l == "foo"), "应建议 foo，labels: {:?}", labels);
        assert!(labels.iter().any(|l| l == "Tree"), "应建议 Tree，labels: {:?}", labels);
        assert!(!labels.iter().any(|l| l.contains('.')), "不应建议带点成员，labels: {:?}", labels);

        // Typed prefix filters.
        let text = "import mylib.fo";
        let rope = Rope::from_str(text);
        let items = b.import_context_completions(&rope, text.len(), text);
        let labels: Vec<String> = items.iter().map(|i| i.label.clone()).collect();
        assert_eq!(labels, vec!["foo".to_string()], "typed 前缀应过滤出 foo");
    }

    #[test]
    fn cross_file_references_find_uses_in_other_files() {
        let b = Arc::new(Backend::new(CliClient::new()));
        b.load_prelude_skip_hdl();
        let a_uri = Url::parse("file:///a.typort").unwrap();
        let a_text = "package mylib\n\ndef foo(x: Nat): Nat = succ x\n";
        b.process_file(&a_uri, a_text, Some(1));
        b.process_file(
            &Url::parse("file:///b.typort").unwrap(),
            "import mylib._\n\ndef bar: Nat = foo zero\n",
            Some(1),
        );
        b.process_file(
            &Url::parse("file:///c.typort").unwrap(),
            "import mylib._\n\ndef baz: Nat = foo zero\n",
            Some(1),
        );

        // Cursor inside A's `foo` definition token.
        let def_off = a_text.find("foo").unwrap() + 1;
        let refs = b.cross_file_references(&a_uri, def_off).expect("references");
        let refs: Vec<String> = refs.iter()
            .map(|l| l.uri.to_string())
            .collect();
        assert!(refs.iter().any(|u| u.contains("a.typort")), "应含定义文件 A，refs: {:?}", refs);
        assert!(refs.iter().any(|u| u.contains("b.typort")), "应含引用文件 B，refs: {:?}", refs);
        assert!(refs.iter().any(|u| u.contains("c.typort")), "应含引用文件 C，refs: {:?}", refs);
    }

    #[test]
    fn rename_edits_def_and_all_uses_across_files() {
        let b = Arc::new(Backend::new(CliClient::new()));
        b.load_prelude_skip_hdl();
        let a_uri = Url::parse("file:///a.typort").unwrap();
        let a_text = "package mylib\n\ndef foo(x: Nat): Nat = succ x\n";
        b.process_file(&a_uri, a_text, Some(1));
        b.process_file(
            &Url::parse("file:///b.typort").unwrap(),
            "import mylib._\n\ndef bar: Nat = foo zero\n",
            Some(1),
        );
        let c_text = "import mylib._\n\ndef baz: Nat = mylib.foo zero\n";
        b.process_file(&Url::parse("file:///c.typort").unwrap(), c_text, Some(1));

        let def_off = a_text.find("foo").unwrap() + 1;
        let edit = b.rename_at(&a_uri, def_off, "barfoo").expect("rename edit");

        let changes = edit.changes.as_ref().expect("changes");
        assert!(changes.contains_key(&a_uri), "应含定义文件 A");
        let mut uris: Vec<&Url> = changes.keys().collect();
        uris.sort_by_key(|u| u.to_string());
        assert_eq!(uris.len(), 3, "应覆盖 A/B/C 三个文件，uris: {:?}", uris);

        // Every edit must insert the new name.
        for (u, edits) in changes.iter() {
            for e in edits {
                assert_eq!(e.new_text, "barfoo", "uri {} 的编辑应替换为 barfoo", u);
            }
        }

        // C's qualified use `mylib.foo` keeps the `mylib.` prefix.
        let c_uri = Url::parse("file:///c.typort").unwrap();
        let c_rope = Rope::from_str(c_text);
        let c_edit = &changes[&c_uri][0];
        let start = position_to_offset(c_edit.range.start, &c_rope).unwrap();
        assert_eq!(&c_rope.byte_slice(0..start).to_string(), "import mylib._\n\ndef baz: Nat = mylib.",
            "qualified use 应保留前缀，只替换最后一段");
    }
}
