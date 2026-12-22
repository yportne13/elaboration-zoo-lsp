//! L13a examples gate: every typed-core proof example and every examples/hdl/*.typort
//! must be accepted by the L13a compiler (`Engine::L13a`, full HDL prelude).
//! This replaces the old Reference/Twin gate as the primary verification path.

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

#[test]
fn l13a_accepts_all_typed_core_and_hdl_examples() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut paths = vec![
        root.join("examples/hdl_typed_core.typort"),
        root.join("examples/hdl_module_proof.typort"),
        root.join("examples/hdl_shift_proof.typort"),
        root.join("examples/hdl_contract_proof.typort"),
        root.join("examples/hdl_hierarchy_core.typort"),
        root.join("examples/hdl_inline_hierarchy.typort"),
        root.join("examples/hdl_hierarchy_builder.typort"),
        root.join("examples/hdl_uint_more.typort"),
        root.join("examples/hdl_sint_ops.typort"),
        root.join("examples/hdl_sint_proof.typort"),
        root.join("examples/hdl_sint_extras.typort"),
        root.join("examples/hdl_compose_proof.typort"),
        root.join("examples/hdl_param_adder.typort"),
        root.join("examples/hdl_divmod_proof.typort"),
        root.join("examples/hdl_print_fix.typort"),
        root.join("examples/hdl_divmod_allwidths.typort"),
        root.join("examples/hdl_ripple_adder.typort"),
        root.join("examples/hdl_core_printer.typort"),
        root.join("examples/hdl_seq_core_probe.typort"),
        root.join("examples/hdl_printer_subset_proof.typort"),
        root.join("examples/hdl_seq_core.typort"),
    ];
    let hdl_dir = root.join("examples/hdl");
    let mut hdl_files: Vec<_> = std::fs::read_dir(&hdl_dir)
        .expect("read examples/hdl")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("typort"))
        .collect();
    hdl_files.sort();
    paths.extend(hdl_files);

    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    let mut failures = Vec::new();
    for path in &paths {
        let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
        let uri = Url::from_file_path(path.canonicalize().unwrap()).unwrap();
        b.process_file(&uri, &text, Some(1));
        let diags = b.client.diagnostics.lock().unwrap();
        let errs: Vec<_> = diags
            .iter()
            .filter(|(u, _)| u == &uri)
            .flat_map(|(_, ds)| ds.iter())
            .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
            .map(|d| d.message.clone())
            .collect();
        if !errs.is_empty() {
            failures.push(format!("{}: {errs:?}", path.file_name().unwrap().to_string_lossy()));
        }
    }
    assert!(paths.len() >= 49, "expected >= 49 examples, got {}", paths.len());
    assert!(failures.is_empty(), "L13a rejected examples:\n{}", failures.join("\n"));
}
