//! L13a regression for the printer-subset denotation proof:
//! `examples/hdl_printer_subset_proof.typort` emits a typed VExpr from the
//! TExpr subset the product printer's coreVAnf renders, evaluates it with the
//! ANF-sealed `veval`, and proves (rfl-clean) that the emitted tree's
//! denotation equals the core's.
//!
//! The subset now covers 39 of the 40 TExpr constructors: hBits+hBool, eq/neq,
//! unsigned compare (4 ops), SInt literal/casts/not/neg/bin (6)/cmp (4)/
//! shifts (constant + variable, 8)/resize, unsigned and signed div/rem, plus
//! `eInstOut` (sealed `inst_port` env lookup).  Only `eUIntLit` (not rendered
//! by coreVAnf, so the product printer falls back too) still emits None.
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
        proof_lines.len() >= 40,
        "expected at least 40 printed proof values, got {}: {out}",
        proof_lines.len()
    );
    for l in &proof_lines {
        assert!(l.contains("::refl"), "proof did not normalise to refl: {l}");
    }

    // Signatures of the extended subset: SInt-valued proofs and the hBool
    // comparison proofs are new (the original hBits+hBool slice had none).
    assert!(
        out.contains("Eq[Option[HVal(HType::hSInt(4))]]::refl"),
        "SInt proof refl missing: {out}"
    );
    assert!(
        out.contains("Eq[Option[HVal(HType::hBool)]]::refl"),
        "Bool proof refl missing: {out}"
    );
    assert!(out.contains("HVal::vBool(Boolean::true)"), "Bool value missing: {out}");
    assert!(out.contains("HVal::vSInt(4"), "SInt values missing: {out}");

    // The emitted VExpr is a typed tree, not a string.  One marker per new
    // node family proves the emitter really built that node (not a fallback).
    assert!(
        out.contains("VExpr::vUBin([4], UBinOp::ubAdd"),
        "emitted hBits tree missing: {out}"
    );
    assert!(out.contains("VExpr::vEq([HType::hBits(4)]"), "eEq emission missing: {out}");
    assert!(
        out.contains("VExpr::vUCmp([4], UCmpOp::ucLt"),
        "eUCmp emission missing: {out}"
    );
    assert!(
        out.contains("VExpr::vSIntLit(4"),
        "eSIntLit emission missing: {out}"
    );
    assert!(out.contains("VExpr::vSIntNeg([4]"), "eSIntNeg emission missing: {out}");
    assert!(
        out.contains("VExpr::vSIntBin([4], SBinOp::sbAdd"),
        "eSIntBin emission missing: {out}"
    );
    assert!(
        out.contains("VExpr::vSIntCmp([4], SCmpOp::scLt"),
        "eSIntCmp emission missing: {out}"
    );
    assert!(
        out.contains("VExpr::vShlVar([4], [2]"),
        "eShlVar emission missing: {out}"
    );
    assert!(
        out.contains("VExpr::vSIntShlVar([4], [2]"),
        "eSIntShlVar emission missing: {out}"
    );
    assert!(out.contains("VExpr::vSIntDiv([4]"), "eSIntDiv emission missing: {out}");
    assert!(out.contains("VExpr::vSIntRem([4]"), "eSIntRem emission missing: {out}");
    assert!(out.contains("VExpr::vUDiv([4]"), "eUDiv emission missing: {out}");

    // Instance outputs now emit too: the sealed `inst_port` env lookup.
    assert!(
        out.contains("VExpr::vInstOut([HType::hBits(4)], u, y)"),
        "eInstOut emission missing: {out}"
    );

    // The single constructor outside the committed subset still answers None:
    // eUIntLit is not rendered by coreVAnf (the printer's own honest fallback).
    assert!(
        out.contains("Option[VExpr(HType::hUInt(4))]::None"),
        "eUIntLit must still emit None: {out}"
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
    // 13 / 2 = 6 and 13 % 2 = 1 through the same udivmodFuel the core uses.
    assert!(
        out.lines().any(|l| l.trim() == "6"),
        "numeric check udiv 13 / 2 = 6 missing: {out}"
    );
    assert!(
        out.lines().any(|l| l.trim() == "1"),
        "numeric check urem 13 % 2 = 1 missing: {out}"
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
