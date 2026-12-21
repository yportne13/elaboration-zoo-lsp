//! L13a regression for S4 parametric (forall w) adder slice: a pure
//! CombCore generator plus width-neutral behavior proofs (rfl modulo the
//! natDecEq-reflexivity wake), and concrete core validation.
use std::sync::Mutex;
use elaboration_zoo_lsp::client::ClientLike;
use elaboration_zoo_lsp::{Backend, Engine};
use lsp_types::{Diagnostic, DiagnosticSeverity, MessageType, Url};

#[derive(Default)]
struct CapturingClient { diagnostics: Mutex<Vec<(Url, Vec<Diagnostic>)>> }
impl ClientLike for CapturingClient {
    fn publish_diagnostics(&self, uri: Url, diagnostics: Vec<Diagnostic>, _version: Option<i32>) {
        self.diagnostics.lock().unwrap().push((uri, diagnostics));
    }
    fn show_message(&self, _t: MessageType, _m: String) {}
    fn log_message(&self, _t: MessageType, _m: String) {}
}

const SRC: &str = include_str!("../examples/hdl_param_adder.typort");

#[test]
fn param_adder_proofs_hold_on_l13a() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_param_adder.typort must elaborate under L13a");
    assert!(out.contains("param adder ok"), "marker missing: {out}");
    assert!(out.contains("mux2 param ok"), "mux2 marker missing: {out}");
    // adderSatisfies[4], adderLit_correct[4] and mux2Satisfies[4] finish as refl.
    let vec_proofs = out.lines().filter(|l| l.starts_with("Eq[Vec[Boolean]")).count();
    assert!(vec_proofs >= 3, "expected three Vec proof outputs, got {vec_proofs}: {out}");
    // adderCore8_valid and adderLit8_valid both reduce to refl true.
    assert!(out.contains("Eq[Boolean]::refl(Boolean::true)"), "validation proof missing: {out}");
    assert!(out.contains("8"), "numeric sanity output (13+11 mod 16 = 8) missing: {out}");
    assert!(!out.contains("ERROR"), "L13a output mentions ERROR: {out}");
}

#[test]
fn param_adder_reports_no_errors_on_l13a() {
    let uri = Url::parse("file:///hdl_param_adder.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags
        .iter()
        .filter(|(u, _)| u == &uri)
        .flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
        .collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}