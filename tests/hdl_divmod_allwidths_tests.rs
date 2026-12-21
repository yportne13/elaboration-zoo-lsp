//! L13a regression for the all-width (∀w) UInt/SInt division & remainder
//! theorems in `examples/hdl_divmod_allwidths.typort`.
//!
//! The example proves, by structural induction on the width `w`, that
//! `bitsCmp a b = cLt` implies `udivmodBits a b = (zeros w, a)` (quotient 0,
//! remainder a), plus all-width total divisor-zero laws and signed
//! non-negative agreement. If the prelude division semantics changes in a
//! way that breaks those proofs, the example stops elaborating and these
//! tests go red.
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

const SRC: &str = include_str!("../examples/hdl_divmod_allwidths.typort");

#[test]
fn allwidth_divmod_theorems_elaborate_on_l13a() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_divmod_allwidths.typort must elaborate under L13a");
    assert!(out.contains("hdl_divmod_allwidths ok"), "marker missing: {out}");
    // The 2-bit demo instantiation of the a<b theorem normalises to refl.
    assert!(out.contains("Eq[Vec[Boolean]"), "missing theorem demo output: {out}");
    // No escape hatch: the proof is a plain Typort term, nothing trusted.
    for line in SRC.lines() {
        let code = line.split("//").next().unwrap_or("");
        assert!(!code.contains("trusted") && !code.contains("axiom"), "escape hatch in code: {line}");
    }
    for theorem in [
        "def dmwUDivLt(",
        "def dmwUDivZero(",
        "def dmwSDivZero(",
        "def dmwSRemZero(",
        "def dmwSdivNonneg(",
        "def dmwSremNonneg(",
        "def dmwSDivLtNonneg(",
        "def dmwSRemLtNonneg(",
    ] {
        assert!(SRC.contains(theorem), "missing all-width theorem {theorem}");
    }
}

#[test]
fn allwidth_divmod_proof_has_no_errors_on_l13a() {
    let uri = Url::parse("file:///hdl_divmod_allwidths.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags.iter().filter(|(u, _)| u == &uri).flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR)).collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}

/// The theorems are quantified over an open width: applying them with `w` a
/// *variable* (not a literal) must elaborate, i.e. the statement really is
/// ∀w rather than a table of concrete widths.
#[test]
fn allwidth_theorems_apply_at_an_open_width() {
    const OPEN_WIDTH_USE: &str = r#"
def dmwOpenUW[w: Nat](a: Vec[Boolean] w, b: Vec[Boolean] w, h: Eq (bitsCmp a b) cLt): Eq (udivBits a b) (zeros[w]) = dmwUDivLtQ w a b h
def dmwOpenUR[w: Nat](a: Vec[Boolean] w, b: Vec[Boolean] w, h: Eq (bitsCmp a b) cLt): Eq (uremBits a b) a = dmwURemLtR w a b h
def dmwOpenSZ[w: Nat](x: Vec[Boolean] w): Eq (sdivBits x (zeros[w])) (zeros[w]) = dmwSDivZero w x
def dmwOpenSRemZ[w: Nat](x: Vec[Boolean] w): Eq (sremBits x (zeros[w])) (zeros[w]) = dmwSRemZero w x
"#;
    let mut src = String::from(SRC);
    src.push_str(OPEN_WIDTH_USE);
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(&src, 0)
        .expect("all-width theorems must apply at an open width on L13a");
    assert!(out.contains("hdl_divmod_allwidths ok"), "marker missing: {out}");
}