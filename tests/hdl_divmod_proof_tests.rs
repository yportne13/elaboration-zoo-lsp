//! L13a regression for the S4 P2 UInt/SInt division & remainder typed-core slice.
//! Exercises eUDiv/eURem/eSIntDiv/eSIntRem through lowering, contracts,
//! cirEval/coreEvalQuery, the new `$unsigned`/`$signed` printed shapes, and
//! parameterized-width operands (no neutral natDecEq).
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

const SRC: &str = include_str!("../examples/hdl_divmod_proof.typort");

#[test]
fn divmod_contracts_lower_and_print_on_l13a() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_divmod_proof.typort must elaborate under L13a");
    assert!(out.contains("divmod proof ok"), "marker missing: {out}");
    assert!(
        out.matches("Eq[Boolean]::refl(Boolean::true)").count() >= 1,
        "divMod4 lowering proof missing: {out}"
    );
    // All six hdl-ops impls lower to typed nodes with signedness pinned in text.
    for expected in [
        "assign q = ($unsigned(a) / $unsigned(b));",
        "assign r = ($unsigned(a) % $unsigned(b));",
        "assign sq = ($signed(sa) / $signed(sb));",
        "assign srm = ($signed(sa) % $signed(sb));",
        "assign qNat = ($unsigned(a) / $unsigned(2));",
        // printfix task-5: eSIntLit now prints a width-carrying signed literal.
        "assign sqNat = ($signed(sa) / $signed(4'sd2));",
    ] {
        assert!(out.contains(expected), "missing printed division shape {expected:?}: {out}");
    }
}

#[test]
fn divmod_proof_has_no_errors_on_l13a() {
    let uri = Url::parse("file:///hdl_divmod_proof.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags.iter().filter(|(u, _)| u == &uri).flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR)).collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}

/// Parameterized width must go through toCoreBitsOp/toCoreSIntOp[width], not a
/// neutral natDecEq that leaks a dangling match into Expr.tcore.
#[test]
fn parameterized_width_divmod_does_not_dangle() {
    const PARAM_SRC: &str = r#"
module paramDivMod[w: Nat] {
    input a = UInt[w]
    input b = UInt[w]
    input sa = SInt[w]
    input sb = SInt[w]
    output q = UInt[w]
    output r = UInt[w]
    output sq = SInt[w]
    output srm = SInt[w]
    q := a / b
    r := a % b
    sq := sa / sb
    srm := sa % sb
}
println(moduleTreeVL(paramDivMod.create[8].tree))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(PARAM_SRC, 0)
        .expect("parameterized-width divmod must elaborate under L13a");
    for expected in [
        "assign q = ($unsigned(a) / $unsigned(b));",
        "assign r = ($unsigned(a) % $unsigned(b));",
        "assign sq = ($signed(sa) / $signed(sb));",
        "assign srm = ($signed(sa) % $signed(sb));",
    ] {
        assert!(out.contains(expected), "param divmod missing {expected:?}: {out}");
    }
    let uri = Url::parse("file:///param_divmod_regression.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, PARAM_SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags.iter().filter(|(u, _)| u == &uri).flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR)).collect();
    assert!(errs.is_empty(), "param divmod L13a errors: {errs:?}");
}
