#![cfg(feature = "l13-ref")]
// L13 Reference 已封印（2026-12-23）：本套件针对参考引擎/参考版 parity，默认不编译。
#![cfg(feature = "l13-twin")]
//! 孪生引擎在 examples 上的**判定层**门禁（2026-11-27 R15）。
//!
//! ## 为什么需要这个套件
//!
//! objective 的硬门禁之一是「examples 5/5 逐字节」。但 `typort check` **只走参考版**——
//! `src/bin/cli.rs:736` 明确写 `Backend::new_with_engine(Engine::Reference)`。
//!
//! ⇒ 那条门禁**从未验证过孪生引擎**，而孪生 2026-12-18 前是 **LSP 默认引擎**
//! （`src/lib.rs` 的 `Engine::lsp_default()` 曾默认返回 `Engine::Twin`）；现在默认是
//! L13a，孪生仍可由 `TYPORT_LSP_ENGINE=twin` 显式选择，仍是产品面的一部分。
//!
//! 本套件补上这一格：用 `Backend` 以**两个引擎**各跑一遍 `examples/*.typort`，
//! 断言 **error 级诊断数**一致。诊断**文本**允许不同——孪生的 Debug-Span 全零
//! 已登记（docs/l13-twin-example-diag-divergence-2026-11-27.md），不在本套件里强制。
//!
//! ## 覆盖边界（诚实声明）
//!
//! 只跑**能被两个引擎都跑完**的文件。`alu.typort` / `hdl_ops.typort` 在参考版就需要
//! 长跑（见 tools/l13_baseline_2026-11-17.tsv 的 REF-FAILED 行），故不在此列。

use std::sync::{Arc, Mutex};

use elaboration_zoo_lsp::client::ClientLike;
use elaboration_zoo_lsp::{Backend, Engine};
use lsp_types::{Diagnostic, DiagnosticSeverity, MessageType, Url};

#[derive(Default)]
struct CapturingClient {
    diagnostics: Mutex<Vec<(Url, Vec<Diagnostic>, Option<i32>)>>,
}

impl ClientLike for CapturingClient {
    fn publish_diagnostics(&self, uri: Url, diagnostics: Vec<Diagnostic>, version: Option<i32>) {
        self.diagnostics.lock().unwrap().push((uri, diagnostics, version));
    }
    fn show_message(&self, _t: MessageType, _m: String) {}
    fn log_message(&self, _t: MessageType, _m: String) {}
}

fn backend(engine: Engine) -> Arc<Backend<CapturingClient>> {
    let b = Backend::new_with_engine(CapturingClient::default(), engine);
    b.load_prelude_skip_hdl();
    b
}

fn error_count(b: &Arc<Backend<CapturingClient>>, uri: &Url) -> usize {
    b.client
        .diagnostics
        .lock()
        .unwrap()
        .iter()
        .filter(|(u, _, _)| u == uri)
        .flat_map(|(_, d, _)| d.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
        .count()
}

/// 两个引擎对同一 examples 的**判定**必须一致（core 组：无 HDL prelude）。
#[test]
fn twin_and_reference_agree_on_core_example_verdicts() {
    // 与 tests/engine_parity_report.rs 的 core 组同源（没设 ENGINE_PARITY_ONLY 时它就是全部 examples）。
    let names = ["adder_proof.typort", "theorem_proving.typort", "typeclass_complex.typort"];
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut checked = 0usize;
    for n in names {
        let p = root.join("examples").join(n);
        if !p.exists() {
            continue;
        }
        let text = std::fs::read_to_string(&p).expect("read example");
        let uri = Url::from_file_path(p.canonicalize().unwrap()).unwrap();

        let rb = backend(Engine::Reference);
        rb.process_file(&uri, &text, Some(1));
        let r = error_count(&rb, &uri);

        let tb = backend(Engine::Twin);
        tb.process_file(&uri, &text, Some(1));
        let t = error_count(&tb, &uri);

        assert_eq!(
            r, t,
            "{n}: 参考版 {r} 条 error 级诊断 vs 孪生 {t} 条 —— 孪生是可选 LSP 引擎\
             （lib.rs lsp_default 2026-12-18 前默认 Engine::Twin），判定必须一致。\
             诊断文本的分叉见 docs/l13-twin-example-diag-divergence-2026-11-27.md"
        );
        checked += 1;
    }
    assert!(checked > 0, "examples/ 里没找到任何被测文件");
}

/// **HDL 组**：24 个 examples/hdl/* 在参考版能跑完（见 tools/l13_baseline_2026-11-17.tsv
/// 里非 REF-FAILED/WATCHDOG 的行）。孪生必须给出同样的判定。
///
/// 这批是**产品面主体**（moduletree codegen / verilog 兼容 / FSM / 跨时钟），
/// 之前完全没有双引擎覆盖——R15 才发现 examples 门禁只走参考版。
///
/// 注意：需要 **HDL prelude**（`load_prelude()` 而非 skip），故用单独的 backend 构造。
#[test]
fn twin_and_reference_agree_on_hdl_example_verdicts() {
    fn backend_hdl(engine: Engine) -> Arc<Backend<CapturingClient>> {
        let b = Backend::new_with_engine(CapturingClient::default(), engine);
        b.load_prelude();
        b
    }

    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    // 只取 baseline 里「参考版能跑完」的 24 个（3 个 verilog-* 是 REF-FAILED，跳过）。
    let names: Vec<String> = (1..=27)
        .filter_map(|i| {
            let p = root.join("examples/hdl");
            let found = std::fs::read_dir(&p).ok()?.filter_map(|e| {
                let n = e.ok()?.file_name().into_string().ok()?;
                if n.starts_with(&format!("{i:02}-")) && n.ends_with(".typort") {
                    Some(n)
                } else {
                    None
                }
            });
            found.min()
        })
        .collect();
    let mut checked = 0usize;
    for n in names {
        // 已知参考版跑不完的 3 个（baseline 记 REF-FAILED）跳过。
        if n.starts_with("23-") || n.starts_with("24-") || n.starts_with("25-") {
            continue;
        }
        let p = root.join("examples/hdl").join(&n);
        if !p.exists() {
            continue;
        }
        let text = std::fs::read_to_string(&p).expect("read hdl example");
        let uri = Url::from_file_path(p.canonicalize().unwrap()).unwrap();

        let rb = backend_hdl(Engine::Reference);
        rb.process_file(&uri, &text, Some(1));
        let r = error_count(&rb, &uri);

        let tb = backend_hdl(Engine::Twin);
        tb.process_file(&uri, &text, Some(1));
        let t = error_count(&tb, &uri);

        assert_eq!(
            r, t,
            "examples/hdl/{n}: 参考版 {r} 条 error vs 孪生 {t} 条 —— \
             孪生是可选 LSP 引擎，HDL 产品面判定必须一致"
        );
        checked += 1;
    }
    assert!(checked >= 20, "HDL 组只跑到 {checked} 个（预期 ≥20）");
}
