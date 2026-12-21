//! S4 instance-composition regression (L13a only): `examples/hdl_compose_proof.typort`.
//! A `Verified[spec]` child is lifted to its parent via `instLiftSpec` /
//! `composeVerified`, then reused for a two-level hierarchy and for child
//! outputs consumed in a `when` branch and as a typed UInt operator input.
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

const SRC: &str = include_str!("../examples/hdl_compose_proof.typort");

#[test]
fn compose_proof_elaborates_two_level_hierarchy_and_contexts_on_l13a() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_compose_proof.typort must elaborate under the full prelude");
    assert!(out.contains("compose proof ok"), "compose marker missing: {out}");
    // leaf / mid / top / when / op lower proofs are all Eq[Boolean] rfl true.
    assert!(
        out.matches("Eq[Boolean]::refl(Boolean::true)").count() >= 5,
        "compose lowering proofs missing: {out}"
    );

    let uri = Url::parse("file:///hdl_compose_proof.typort").unwrap();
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
