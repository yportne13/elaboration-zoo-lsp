//! L13a regression for S4 UInt arithmetic slice: +^/-^/cross-width */expand/Nat literals.
//! +^/-^ re-enabled after the L13a Nat-parameter freeze fix (they were legacy-blocked before).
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

const SRC: &str = include_str!("../examples/hdl_uint_more.typort");

#[test]
fn uint_more_ops_lower_on_l13a() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_uint_more.typort must elaborate under L13a");
    assert!(out.contains("uint more ok"), "marker missing: {out}");
    assert!(out.matches("Eq[Boolean]::refl(Boolean::true)").count() >= 1, "lower proof missing: {out}");
    assert!(out.contains("assign carry = ({1'b0, a} + {1'b0, b});"), "typed +^ shape missing: {out}");
    assert!(out.contains("assign borrow = ({1'b0, a} - {1'b0, b});"), "typed -^ shape missing: {out}");
    let uri = Url::parse("file:///hdl_uint_more.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags.iter().filter(|(u, _)| u == &uri).flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR)).collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}
