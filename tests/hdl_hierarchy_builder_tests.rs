//! S3-C builder hierarchy test (L13a only): real source-level child module
//! flows through module macro hook -> parent CoreCtl.insts/CoreConn and
//! eInstOut contract composition; a missing connection must reject lowering.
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

const SRC: &str = include_str!("../examples/hdl_hierarchy_builder.typort");

#[test]
fn real_hierarchy_builder_lowers_and_composes_on_l13a() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_hierarchy_builder.typort must elaborate under L13a");
    assert!(out.contains("hierarchy builder ok"), "marker missing: {out}");
    assert!(out.matches("Eq[Boolean]::refl(Boolean::true)").count() >= 7, "positive lowering proofs missing: {out}");
    assert!(out.matches("Eq[Boolean]::refl(Boolean::false)").count() >= 4, "negative validation proofs missing: {out}");
    let uri = Url::parse("file:///hdl_hierarchy_builder.typort").unwrap();
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    b.process_file(&uri, SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags.iter().filter(|(u, _)| u == &uri).flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR)).collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}
