//! S3-B hierarchy-core tests (L13a only): hand-built CombCore with insts /
//! CoreConn / eInstOut, denotation via coreInstEnvByName, and negative validations.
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

const SRC: &str = include_str!("../examples/hdl_hierarchy_core.typort");

#[test]
fn hierarchy_core_lowers_and_validates_negatives_on_l13a() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_hierarchy_core.typort must elaborate under L13a");
    assert!(out.contains("hierarchy core ok"), "marker missing: {out}");
    assert!(out.matches("Eq[Boolean]::refl(Boolean::true)").count() >= 2, "positive lower proofs missing: {out}");
    assert!(out.matches("Eq[Boolean]::refl(Boolean::false)").count() >= 4, "negative validation proofs missing: {out}");
    let uri = Url::parse("file:///hdl_hierarchy_core.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags.iter().filter(|(u, _)| u == &uri).flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR)).collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}
