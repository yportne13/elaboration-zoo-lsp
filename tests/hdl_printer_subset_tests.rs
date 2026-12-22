//! L13a regression for the printer-subset denotation proof:
//! `examples/hdl_printer_subset_proof.typort` emits a typed VExpr from the
//! hBits+hBool subset of TExpr, evaluates it with the ANF-sealed `veval`, and
//! proves (rfl-clean) that the emitted tree's denotation equals the core's.
//!
//! This suite is deliberately self-contained: it only runs this example under
//! the full L13a prelude (no whole-crate test run).

use std::sync::Mutex;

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

const SRC: &str = include_str!("../examples/hdl_printer_subset_proof.typort");

#[test]
fn printer_subset_proofs_hold_on_l13a() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_printer_subset_proof.typort must elaborate under L13a");
    assert!(out.contains("printer subset proof ok"), "marker missing: {out}");

    // Every printed end-to-end / induction-instantiated proof normalises to refl.
    let proof_lines: Vec<&str> = out.lines().filter(|l| l.starts_with("Eq[Option[HVal(")).collect();
    assert!(
        proof_lines.len() >= 10,
        "expected at least 10 printed proof values, got {}: {out}",
        proof_lines.len()
    );
    for l in &proof_lines {
        assert!(l.contains("::refl"), "proof did not normalise to refl: {l}");
    }

    // The Bool example (eNot of a wire, sel = 0 -> true) is a real refl proof.
    assert!(
        out.contains("Eq[Option[HVal(HType::hBool)]]::refl"),
        "Bool proof refl missing: {out}"
    );
    assert!(out.contains("HVal::vBool(Boolean::true)"), "Bool value missing: {out}");

    // The emitted VExpr is a typed tree, not a string: add of two 4-bit literals.
    assert!(
        out.contains("VExpr::vUBin([4], UBinOp::ubAdd"),
        "emitted VExpr tree missing: {out}"
    );

    // Outside the subset the emitter honestly answers None (legacy fallback).
    assert!(
        out.contains("Option[VExpr(HType::hSInt(4))]::None"),
        "eSIntNeg must emit None: {out}"
    );
    assert!(
        out.contains("Option[VExpr(HType::hBits(4))]::None"),
        "eUDiv must emit None: {out}"
    );
    assert!(
        out.contains("Boolean::true"),
        "optIsSome (emitE closed add) must be true: {out}"
    );
    // 13 + 11 wraps to 8 at width 4 (bitsAdd is defined structural ripple).
    assert!(
        out.lines().any(|l| l.trim() == "8"),
        "numeric check 13 + 11 mod 16 = 8 missing: {out}"
    );
    assert!(!out.contains("ERROR"), "L13a output mentions ERROR: {out}");
}

#[test]
fn printer_subset_example_reports_no_errors_on_l13a() {
    let uri = Url::parse("file:///hdl_printer_subset_proof.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags
        .iter()
        .filter(|(u, _)| u == &uri)
        .flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
        .map(|d| d.message.clone())
        .collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}