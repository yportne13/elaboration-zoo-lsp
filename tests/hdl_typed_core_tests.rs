//! S1 typed-core prototype regression: `examples/hdl_typed_core.typort`.
//! Runs the example through L13a's full prelude runner and checks the proof
//! outputs, then checks both engines report no error diagnostics.

use std::sync::{Arc, Mutex};

use elaboration_zoo_lsp::client::ClientLike;
use elaboration_zoo_lsp::{Backend, Engine};
use lsp_types::{Diagnostic, DiagnosticSeverity, MessageType, Url};

#[derive(Default)]
struct CapturingClient {
    diagnostics: Mutex<Vec<(Url, Vec<Diagnostic>)>>,
}

impl ClientLike for CapturingClient {
    fn publish_diagnostics(&self, uri: Url, diagnostics: Vec<Diagnostic>, _version: Option<i32>) {
        self.diagnostics.lock().unwrap().push((uri, diagnostics));
    }
    fn show_message(&self, _t: MessageType, _m: String) {}
    fn log_message(&self, _t: MessageType, _m: String) {}
}

const SRC: &str = include_str!("../examples/hdl_typed_core.typort");
const MODULE_SRC: &str = include_str!("../examples/hdl_module_proof.typort");

#[test]
fn typed_core_prototype_normalizes_to_expected_proofs() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_typed_core.typort must elaborate under the full prelude");
    assert!(out.contains("Eq[Nat]::refl(2)"), "fullAdder1_ok proof missing: {out}");
    assert!(out.contains("Eq[Boolean]::refl(Boolean::false)"), "muxBool_ok proof missing: {out}");
    assert!(out.contains("Eq[Vec[Boolean]"), "mux2UInt8_ok proof missing: {out}");
}

#[test]
fn real_module_lowers_and_proves_full_adder_contract() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(MODULE_SRC, 0)
        .expect("examples/hdl_module_proof.typort must elaborate under the full prelude");
    // lower checks: fullAdder1_lowers + mux2_lowers + boolMux_lowers + boolMux_ok (true case)
    assert!(
        out.matches("Eq[Boolean]::refl(Boolean::true)").count() >= 10,
        "lower/when proof outputs missing: {out}"
    );
    assert!(out.contains("Eq[Nat]::refl(2)"), "fullAdder1_ok proof missing: {out}");
    assert!(out.matches("Eq[Vec[Boolean]").count() >= 10, "mux2/switchMux/arith8/slice8/cat8/resize8 proof missing: {out}");
}

#[test]
fn real_module_has_no_errors_on_both_engines() {
    fn backend(engine: Engine) -> Arc<Backend<CapturingClient>> {
        let b = Backend::new_with_engine(CapturingClient::default(), engine);
        b.load_prelude();
        b
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = root.join("examples").join("hdl_module_proof.typort");
    let text = std::fs::read_to_string(&path).expect("read example");
    let uri = Url::from_file_path(path.canonicalize().unwrap()).unwrap();
    for engine in [Engine::L13a, Engine::Reference] {
        let b = backend(engine);
        b.process_file(&uri, &text, Some(1));
        let diags = b.client.diagnostics.lock().unwrap();
        let errs: Vec<_> = diags
            .iter()
            .filter(|(u, _)| u == &uri)
            .flat_map(|(_, ds)| ds.iter())
            .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
            .collect();
        assert!(errs.is_empty(), "{engine:?} reported errors: {errs:?}");
    }
}
#[test]
fn typed_core_prototype_has_no_errors_on_both_engines() {
    fn backend(engine: Engine) -> Arc<Backend<CapturingClient>> {
        let b = Backend::new_with_engine(CapturingClient::default(), engine);
        b.load_prelude();
        b
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = root.join("examples").join("hdl_typed_core.typort");
    let text = std::fs::read_to_string(&path).expect("read example");
    let uri = Url::from_file_path(path.canonicalize().unwrap()).unwrap();
    for engine in [Engine::L13a, Engine::Reference] {
        let b = backend(engine);
        b.process_file(&uri, &text, Some(1));
        let diags = b.client.diagnostics.lock().unwrap();
        let errs: Vec<_> = diags
            .iter()
            .filter(|(u, _)| u == &uri)
            .flat_map(|(_, ds)| ds.iter())
            .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
            .collect();
        assert!(errs.is_empty(), "{engine:?} reported errors: {errs:?}");
    }
}

/// Regression for docs/hdl-typed-core-engine-issues.md issue B: UInt typed operators
/// (`+`, `<`) inside a parameterized-width module must not leak a neutral width
/// match into Expr data (Reference previously panicked with DanglingLevel).
#[test]
fn parameterized_width_uint_ops_do_not_dangle() {
    const PARAM_SRC: &str = r#"
module paramOps[w: Nat] {
    input a = UInt[w]
    input x = UInt[w]
    output y = UInt[w]
    output lt = Bool
    output b0 = Bool
    output bm = Bool
    output sl = UInt[4]
    y := a + x
    lt := a < x
    b0 := a.apply[0]
    bm := a.msb
    sl := a.slice[3, 0]
}
println(moduleTreeVL(paramOps.create[8].tree))
"#;
    // L13a full-prelude run: must elaborate and keep legacy Verilog shape.
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(PARAM_SRC, 0)
        .expect("parameterized-width UInt ops must elaborate under L13a");
    assert!(out.contains("assign y = (a + x);"), "param add output missing: {out}");
    assert!(out.contains("assign lt = (a < x);"), "param less output missing: {out}");
    assert!(out.contains("assign b0 = a[0];"), "param bit select missing: {out}");
    assert!(out.contains("assign bm = a[7];"), "param msb missing: {out}");
    assert!(out.contains("assign sl = a[3:0];"), "param slice missing: {out}");
    // Both engines: no error diagnostics (the old Reference path panicked).
    let uri = Url::parse("file:///param_ops_regression.typort").unwrap();
    for engine in [Engine::L13a, Engine::Reference] {
        let b = Backend::new_with_engine(CapturingClient::default(), engine);
        b.load_prelude();
        b.process_file(&uri, PARAM_SRC, Some(1));
        let diags = b.client.diagnostics.lock().unwrap();
        let errs: Vec<_> = diags
            .iter()
            .filter(|(u, _)| u == &uri)
            .flat_map(|(_, ds)| ds.iter())
            .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
            .collect();
        assert!(errs.is_empty(), "{engine:?} reported errors: {errs:?}");
    }
}
