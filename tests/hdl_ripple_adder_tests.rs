//! L13a regression for the S5 bit-level ripple-carry adder: a width-recursive
//! TExpr generator (one full-adder column per bit, carry threaded through the
//! eXor/eAnd/eOr/eWord1/eConcat strategies) packaged as a pure CombCore, with
//! forall-w correctness (against both rippleGo and bitsAddWithCarry/bitsAdd),
//! plus concrete validation at widths 4 and 8.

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

const SRC: &str = include_str!("../examples/hdl_ripple_adder.typort");

#[test]
fn ripple_adder_proofs_hold_on_l13a() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_ripple_adder.typort must elaborate under L13a");
    assert!(out.contains("ripple adder ok"), "marker missing: {out}");
    // rippleSum_eq_bitsAdd[4] (twice, via ripple4_sum_ok), rippleSum_correct[4]
    // and the w=0 instance all finish as refl.
    let vec_proofs = out.lines().filter(|l| l.starts_with("Eq[Vec[Boolean]")).count();
    assert_eq!(vec_proofs, 3, "expected three Vec proof outputs, got {vec_proofs}: {out}");
    assert!(out.contains("Eq[Vec[Boolean]​(0)]::refl(Vec[Boolean]::nil)"), "w=0 proof missing: {out}");
    // rippleCarry_correct[4], ripple4_valid and ripple8_valid all reduce to refl true.
    let bool_refls = out.matches("Eq[Boolean]::refl(Boolean::true)").count();
    assert!(bool_refls >= 3, "expected at least three Boolean refl outputs, got {bool_refls}: {out}");
    // Concrete numeric sanity: 13 + 11 = 8 mod 16 with carry, 15 + 1 = 0 with
    // carry (a full carry chain), and 200 + 100 = 44 mod 256 with carry.
    let lines: Vec<&str> = out.lines().collect();
    assert!(lines.contains(&"8"), "13+11 sum output missing: {out}");
    assert!(lines.contains(&"0"), "15+1 sum output missing: {out}");
    assert!(lines.contains(&"44"), "200+100 sum output missing: {out}");
    // Numeric contract (bitsToNat): 13 + 11 = 24 and 15 + 1 = 16 at width 4.
    assert!(out.contains("ripple arithmetic ok"), "arithmetic marker missing: {out}");
    assert_eq!(out.matches("Eq[Nat]::refl(24)").count(), 3, "expected three 24-proofs: {out}");
    assert!(out.contains("Eq[Nat]::refl(16)"), "15+1 numeric proof missing: {out}");
    assert!(!out.contains("ERROR"), "L13a output mentions ERROR: {out}");
    // The example is bit-level: it never uses the word-level eUBin operator.
    assert!(!SRC.contains("eUBin"), "ripple adder must not use word-level eUBin");
    assert!(SRC.contains("eXor(eBool"), "full-adder gate expression missing");
}

#[test]
fn ripple_adder_reports_no_errors_on_l13a() {
    let uri = Url::parse("file:///hdl_ripple_adder.typort").unwrap();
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
