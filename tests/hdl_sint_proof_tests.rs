//! SInt P0 behavior-level proof regression (L13a only): builder-lowered SInt
//! modules must normalize to their structural signed-semantics contracts.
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

const SRC: &str = include_str!("../examples/hdl_sint_proof.typort");

#[test]
fn sint_behavior_contracts_hold_on_l13a() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_sint_proof.typort must elaborate under L13a");
    assert!(out.contains("sint proof ok"), "marker missing: {out}");
    // 5 lowering proofs (3 original + 2 multiplication) and 2 true 4-bit compare
    // outputs (3<5: lt/le true) print Boolean true; gt/ge print false.
    assert!(
        out.matches("Eq[Boolean]::refl(Boolean::true)").count() >= 7,
        "bool proof outputs missing: {out}"
    );
    assert!(
        out.matches("Eq[Boolean]::refl(Boolean::false)").count() >= 2,
        "false compare proof outputs missing: {out}"
    );
    // 7 SInt[8] arithmetic rfl proofs + 2 resize proofs + 2 multiplication
    // proofs (SInt[8] * Nat, SInt[8] * SInt[8] -> SInt[16]) print Eq[Vec[Boolean]...]::refl.
    let vec_lines = out.lines().filter(|l| l.starts_with("Eq[Vec[Boolean]")).count();
    assert!(vec_lines >= 11, "SInt Vec proof outputs missing ({vec_lines}): {out}");
    let wide_mul_lines = out
        .lines()
        .filter(|l| l.starts_with("Eq[Vec[Boolean]") && l.contains("(16)]::refl"))
        .count();
    assert!(wide_mul_lines >= 1, "SInt[16] multiply proof output missing: {out}");
    let uri = Url::parse("file:///hdl_sint_proof.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags.iter().filter(|(u, _)| u == &uri).flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR)).collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}
