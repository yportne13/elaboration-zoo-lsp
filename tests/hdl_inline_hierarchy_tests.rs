//! L13a regression: inline-style module ports must produce real instance subSignal
//! handles (same connection shape as header-style modules).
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

const SRC: &str = include_str!("../examples/hdl_inline_hierarchy.typort");

#[test]
fn inline_style_child_ports_get_subsignal_handles_on_l13a() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("inline hierarchy example must elaborate under L13a");
    assert!(out.contains("inlineChild u (.a(a), .b(b), .sel(sel), .y(y));"), "proper instance connections missing: {out}");
    assert!(out.contains("inlineRegChild u (.a(a), .r(r));"), "output-reg instance connections missing: {out}");
    assert!(out.contains("inlineLatePortChild u (.a(a), .y(y));"), "non-leading port declarations should also get handles: {out}");
    assert!(!out.contains("HDL022"), "unconnected-port warning should be gone: {out}");
    assert!(!out.contains("HDL023"), "input driven warning should be gone: {out}");
    assert!(!out.contains("assign a = a;"), "self-assignment bug should be gone: {out}");

    let uri = Url::parse("file:///hdl_inline_hierarchy.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags.iter().filter(|(u, _)| u == &uri).flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR)).collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}
