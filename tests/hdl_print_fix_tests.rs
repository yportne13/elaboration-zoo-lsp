//! L13a regression for the two typed-core printer holes:
//!   - eSIntLit(w,bits) prints a width-carrying signed literal (SInt[4] 9 = -7 is
//!     `4'sd9`, not the 32-bit +9 of `$signed(9)`);
//!   - eUCmp / eShr / eShrVar pin `$unsigned(...)` on their operands, so an
//!     explicit asUInt/asBits cast (eSIntToBits) cannot re-enter Verilog's
//!     signed interpretation through the still-signed wire name.
//! See docs/hdl-print-fix-report.md.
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

const SRC: &str = include_str!("../examples/hdl_print_fix.typort");

#[test]
fn print_fix_prints_sized_signed_literals_and_unsigned_operators() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_print_fix.typort must elaborate under L13a");
    // eSIntLit(4, 1001) is two's complement -7: the literal carries width+signedness.
    assert!(
        out.contains("assign lt0 = ($signed(s) < $signed(4'sd0));"),
        "sized signed zero literal missing: {out}"
    );
    assert!(
        out.contains("assign lt9 = ($signed(s) < $signed(4'sd9));"),
        "sized signed -7 literal missing: {out}"
    );
    // eUCmp / eShr / eShrVar operands are pinned unsigned after the asUInt cast.
    for expected in [
        "assign lt = ($unsigned(sa) < $unsigned(sb));",
        "assign ge = ($unsigned(sa) >= $unsigned(sb));",
        "assign shr = ($unsigned(sa) >> 1);",
        "assign shrv = ($unsigned(sa) >> sh);",
    ] {
        assert!(out.contains(expected), "missing unsigned print shape {expected:?}: {out}");
    }
    // The old bare forms would let the signed wire unsigned-sa steer Verilog: absent now.
    for old in [
        "$signed(s) < $signed(9)",
        "assign lt = (sa < sb);",
        "assign shr = (sa >> 1);",
        "assign shrv = (sa >> sh);",
    ] {
        assert!(!out.contains(old), "old signedness-leaking text {old:?} still present: {out}");
    }
    // cirCondVL drops the outer parens but must keep the $unsigned pin.
    assert!(
        out.contains("if ($unsigned(sa) < $unsigned(sb)) begin"),
        "when-condition eUCmp must stay unsigned-pinned: {out}"
    );
    assert!(!out.contains("if (sa < sb) begin"), "bare signed when-condition: {out}");
    // Two lowering proofs + literal-compare proofs (true and false branches) +
    // the four cast compare/shift rfl proofs.
    assert!(
        out.matches("Eq[Boolean]::refl(Boolean::true)").count() >= 5,
        "Boolean rfl proof outputs missing: {out}"
    );
    assert!(
        out.contains("Eq[Boolean]::refl(Boolean::false)"),
        "the 4-bit 9 literal must compare as -7 (s=9 is not < 9): {out}"
    );
    assert!(
        out.matches("Eq[Vec[Boolean]").count() >= 2,
        "shift result proofs missing: {out}"
    );
}

#[test]
fn print_fix_example_has_no_errors_on_l13a() {
    let uri = Url::parse("file:///hdl_print_fix.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags.iter().filter(|(u, _)| u == &uri).flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR)).collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}

/// Direct printer probe: the literal print is self-contained (no operator context).
#[test]
fn cirvl_prints_sized_signed_literals_for_high_bit_patterns() {
    const PROBE: &str = r#"
def lit9: TExpr (hSInt 4) = eSIntLit 4 (natToBits[4] 9)
def lit0: TExpr (hSInt 4) = eSIntLit 4 (natToBits[4] 0)
println(cirVL lit9)
println(cirVL lit0)
println(cirVL (eSIntCmp scLt lit9 lit0))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(PROBE, 0)
        .expect("direct cirVL literal probe must elaborate under L13a");
    assert!(out.contains("4'sd9"), "sized -7 literal text missing: {out}");
    assert!(out.contains("4'sd0"), "sized zero literal text missing: {out}");
    assert!(
        out.contains("($signed(4'sd9) < $signed(4'sd0))"),
        "eSIntCmp literal operands not wrapped in $signed: {out}"
    );
}
