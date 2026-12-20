//! S3-A contract layer regression: `examples/hdl_contract_proof.typort`.
//! Verifies CoreEnv/CoreSpec/Satisfies/Verified compile and rfl-prove
//! contracts for mux2 and arith8 under L13a and Reference.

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

const SRC: &str = include_str!("../examples/hdl_contract_proof.typort");

#[test]
fn verified_contracts_elaborate_and_hold_on_both_engines() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_contract_proof.typort must elaborate under the full prelude");
    assert!(out.contains("contract: Verified mux2 + arith8"), "contract marker missing: {out}");
    assert!(out.matches("Eq[Boolean]::refl(Boolean::true)").count() >= 2, "lowering proofs missing: {out}");

    let uri = Url::parse("file:///hdl_contract_proof.typort").unwrap();
    for engine in [Engine::L13a, Engine::Reference] {
        let b = Backend::new_with_engine(CapturingClient::default(), engine);
        b.load_prelude();
        b.process_file(&uri, SRC, Some(1));
        let diags = b.client.diagnostics.lock().unwrap();
        let errs: Vec<_> = diags
            .iter()
            .filter(|(u, _)| u == &uri)
            .flat_map(|(_, ds)| ds.iter())
            .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
            .collect();
        assert!(errs.is_empty(), "{engine:?} reported errors: {errs:?}");
    }
}
