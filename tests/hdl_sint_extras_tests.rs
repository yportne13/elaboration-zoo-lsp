//! L13a regression for S4 explicit kind casts + remaining SInt operators:
//! asSInt/asBits/asUInt (incl. Bool), SInt msb/lsb/apply/slice, SInt Cat,
//! SInt.abs and Bits rotateLeft/rotateRight.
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

const SRC: &str = include_str!("../examples/hdl_sint_extras.typort");

#[test]
fn sint_extras_lower_and_prove_on_l13a() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_sint_extras.typort must elaborate under L13a");
    assert!(out.contains("sint extras ok"), "marker missing: {out}");
    assert!(out.contains("Eq[Boolean]::refl(Boolean::true)"), "lowering proof missing: {out}");
    assert!(
        out.matches("Eq[Vec[Boolean]").count() >= 19,
        "cast/view/cat/abs/rotate behavior proofs missing: {out}"
    );
}

#[test]
fn sint_extras_has_no_errors_on_l13a() {
    let uri = Url::parse("file:///hdl_sint_extras.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags.iter().filter(|(u, _)| u == &uri).flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR)).collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}

/// Parameterized-width regression: explicit kind casts and SInt bit views must
/// not leak a neutral natDecEq match into Expr data.
#[test]
fn parameterized_width_casts_and_views_do_not_dangle() {
    const PARAM_SRC: &str = r#"
module paramCast[w: Nat] {
    input a = UInt[w]
    input s = SInt[w]
    output sa = SInt[w]
    output sb = Bits[w]
    output su = UInt[w]
    output m = Bool
    output l = Bool
    sa := a.asSInt
    sb := s.asBits
    su := s.asUInt
    m := s.msb
    l := s.lsb
}
println(moduleTreeVL(paramCast.create[8].tree))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(PARAM_SRC, 0)
        .expect("parameterized-width casts must elaborate under L13a");
    assert!(out.contains("assign sa = $signed(a);"), "param asSInt missing: {out}");
    assert!(out.contains("assign sb = s;"), "param asBits missing: {out}");
    assert!(out.contains("assign su = s;"), "param asUInt missing: {out}");
    assert!(out.contains("assign m = s[7];"), "param msb missing: {out}");
    assert!(out.contains("assign l = s[0];"), "param lsb missing: {out}");
    let uri = Url::parse("file:///param_cast_regression.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, PARAM_SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags.iter().filter(|(u, _)| u == &uri).flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR)).collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}
