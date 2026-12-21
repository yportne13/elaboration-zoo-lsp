//! S3e typed shift slice regression: `examples/hdl_shift_proof.typort`.
//! Runs the example through L13a's full prelude runner and checks the proof
//! outputs and codegen shapes, then checks L13a report no error
//! diagnostics. A parameterized-width shift module guards against the
//! natDecEq-width dangling-level failure (hdl-typed-core-engine-issues B).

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

const SRC: &str = include_str!("../examples/hdl_shift_proof.typort");

#[test]
fn typed_shift_proof_normalizes_to_expected_proofs() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_shift_proof.typort must elaborate under the full prelude");
    // shift8_lowers / shiftEdge8_lowers / bitsShift8_lowers / sintShift8_lowers
    // are true; the legacy fallback module is intentionally not lowered.
    assert!(
        out.matches("Eq[Boolean]::refl(Boolean::true)").count() >= 4,
        "shift lowering proofs missing: {out}"
    );
    assert!(
        out.contains("Eq[Boolean]::refl(Boolean::false)"),
        "legacy fallback non-lowering proof missing: {out}"
    );
    // 4 shift8 + 4 shiftEdge8 + 4 bitsShift8 + 6 sintShift8 output-equivalence rfl proofs.
    assert!(
        out.matches("Eq[Vec[Boolean]").count() >= 18,
        "shift semantics proofs missing: {out}"
    );
    // Legacy Verilog shapes are preserved for both constant and variable shifts.
    assert!(out.contains("assign yl = (a << 2);"), "const shl missing: {out}");
    // Unsigned logical right shifts pin `$unsigned(...)` on the operand: `>>`
    // itself always zero-fills, but the left operand's signedness decides
    // whether a context-widened operand is zero- or sign-extended (asUInt).
    assert!(out.contains("assign yr = ($unsigned(a) >> 2);"), "const shr missing: {out}");
    assert!(out.contains("assign vl = (a << sh);"), "var shl missing: {out}");
    assert!(out.contains("assign vr = ($unsigned(a) >> sh);"), "var shr missing: {out}");
    assert!(out.contains("assign yl = (b << 1);"), "Bits const shl missing: {out}");
    assert!(out.contains("assign yr = ($unsigned(b) >> 3);"), "Bits const shr missing: {out}");
    assert!(out.contains("assign vl = (b << sh);"), "Bits var shl missing: {out}");
    assert!(out.contains("assign vr = ($unsigned(b) >> sh);"), "Bits var shr missing: {out}");
    // SInt right shifts keep the legacy $signed(...) >>> ... arithmetic shape.
    assert!(out.contains("assign yl = (sa << 2);"), "SInt const shl missing: {out}");
    assert!(out.contains("assign yr = ($signed(sa) >>> 2);"), "SInt arith shr missing: {out}");
    assert!(out.contains("assign vl = (sa << sh);"), "SInt var shl missing: {out}");
    assert!(out.contains("assign vr = ($signed(sa) >>> sh);"), "SInt var arith shr missing: {out}");
    assert!(out.contains("assign y = ((sel ? a : b) << 1);"), "legacy fallback shape missing: {out}");
}

fn backend(engine: Engine) -> Arc<Backend<CapturingClient>> {
    let b = Backend::new_with_engine(CapturingClient::default(), engine);
    b.load_prelude();
    b
}

fn assert_no_errors(engine: Engine, uri: &Url, text: &str) {
    let b = backend(engine);
    b.process_file(uri, text, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags
        .iter()
        .filter(|(u, _)| u == uri)
        .flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
        .collect();
    assert!(errs.is_empty(), "{engine:?} reported errors: {errs:?}");
}

#[test]
fn typed_shift_proof_has_no_errors_on_l13a() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = root.join("examples").join("hdl_shift_proof.typort");
    let text = std::fs::read_to_string(&path).expect("read example");
    let uri = Url::from_file_path(path.canonicalize().unwrap()).unwrap();
    for engine in [Engine::L13a] {
        assert_no_errors(engine, &uri, &text);
    }
}

#[test]
fn parameterized_width_shifts_do_not_dangle() {
    const PARAM_SRC: &str = r#"
module paramShift[w: Nat] {
    input a = UInt[w]
    input sh = UInt[4]
    output yl = UInt[w]
    output yr = UInt[w]
    output vl = UInt[w]
    output vr = UInt[w]
    yl := a << 2
    yr := a >> 1
    vl := a |<< sh
    vr := a |>> sh
}
println(moduleTreeVL(paramShift.create[8].tree))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(PARAM_SRC, 0)
        .expect("parameterized-width shifts must elaborate under L13a");
    assert!(out.contains("assign yl = (a << 2);"), "param const shl missing: {out}");
    assert!(out.contains("assign yr = ($unsigned(a) >> 1);"), "param const shr missing: {out}");
    assert!(out.contains("assign vl = (a << sh);"), "param var shl missing: {out}");
    assert!(out.contains("assign vr = ($unsigned(a) >> sh);"), "param var shr missing: {out}");
    let uri = Url::parse("file:///param_shift_regression.typort").unwrap();
    for engine in [Engine::L13a] {
        assert_no_errors(engine, &uri, PARAM_SRC);
    }
}
