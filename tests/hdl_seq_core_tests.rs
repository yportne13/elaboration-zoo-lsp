//! Seq-0/Seq-1 sequential-core slice regression (docs/hdl-seq-core-design.md §5.1/§5.2).
//!
//! `examples/hdl_seq_core.typort` must lower its register modules through the
//! NEW `lowerSeqCore` / `seqVL` path and print the canonical sequential form:
//! one nonblocking assignment per register, the reset ternary INSIDE the
//! always block, the next-state body ANF'd OUTSIDE it, and the reset port only
//! when the domain carries an init value. Seq-1 folds `when`/`elsewhen`/
//! `otherwise` writes into ONE body: `foldl (en,v). eMux en v acc` over the
//! hold seed `eVar q`, later writes OUTER (Verilog last-wins). Modules outside
//! the slice must fall back to the legacy printer verbatim (no core temporaries
//! leak).

use std::sync::{Arc, Mutex};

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

const SRC: &str = include_str!("../examples/hdl_seq_core.typort");

fn output() -> String {
    elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_seq_core.typort must elaborate under the full prelude")
}

/// Text of one printed case, from its `=== ...` title up to the next title.
fn section(out: &str, title: &str) -> String {
    out.split(title)
        .nth(1)
        .unwrap_or_else(|| panic!("section {title:?} missing from output:\n{out}"))
        .split("=== seq-core:")
        .next()
        .unwrap()
        .to_string()
}

#[test]
fn seq_core_lowers_a_counter_to_the_canonical_always_form() {
    let out = output();
    let s = section(&out, "=== seq-core: seqCounter (init 3, r := r + 1) ===");
    assert!(s.contains("module seqCounter ("), "no sequential module header: {s}");
    // output reg port + synthesized clock/reset ports (the domain has an init).
    assert!(s.contains("  output reg [3:0] r,"), "reg port missing: {s}");
    assert!(s.contains("  input wire clk,"), "clock port missing: {s}");
    assert!(s.contains("  input wire reset\n);"), "reset port missing: {s}");
    // The self-referential body is ANF'd outside the always block...
    assert!(s.contains("  wire [3:0] cv0;"), "ANF temp decl missing: {s}");
    assert!(
        s.contains("  assign cv0 = ($unsigned(r) + $unsigned(4'd1));"),
        "ANF temp assign missing: {s}"
    );
    // ...while the reset ternary stays inside the event body, one nonblocking
    // assignment for the register.
    assert!(
        s.contains("  always @(posedge clk or posedge reset) begin\n"),
        "canonical always header missing: {s}"
    );
    assert!(
        s.contains("    r <= (reset ? 4'd3 : cv0);\n"),
        "reset ternary assignment missing: {s}"
    );
    // Canonical form has no legacy if/else reset structure.
    assert!(!s.contains("if (reset)"), "legacy reset branch leaked: {s}");
    assert_eq!(s.matches("r <=").count(), 1, "exactly one assignment per register: {s}");
}

#[test]
fn seq_core_anfs_the_body_outside_and_keeps_the_reset_ternary_inside() {
    let out = output();
    let s = section(&out, "=== seq-core: seqCounter (init 3, r := r + 1) ===");
    let anf = s.find("assign cv0 = ($unsigned(r) + $unsigned(4'd1));").expect("ANF assign missing");
    let block = s.find("always @(posedge clk or posedge reset)").expect("always block missing");
    let rst = s.find("r <= (reset ? 4'd3 : cv0);").expect("reset assignment missing");
    assert!(anf < block, "ANF must be emitted before the always block: {s}");
    assert!(block < rst, "reset ternary must be inside the always block: {s}");
    // The reset selection never becomes a continuous assignment (that would
    // race the async reset edge against the always block).
    assert_eq!(s.matches("reset ?").count(), 1, "reset ternary must appear exactly once: {s}");
    for line in s.lines() {
        if line.trim_start().starts_with("assign ") {
            assert!(!line.contains("reset ?"), "reset ternary ANF'd into a wire: {line}");
        }
    }
}

#[test]
fn seq_core_prints_a_data_register_next_to_combinational_anf() {
    let out = output();
    let s = section(&out, "=== seq-core: seqDataReg (init 7, q := a + b, comb sum) ===");
    assert!(s.contains("module seqDataReg ("), "header missing: {s}");
    assert!(s.contains("  output reg [7:0] q,"), "reg port missing: {s}");
    // The comb assign goes through the same CombCore/ANF path as the comb printer.
    assert!(
        s.contains("  assign cv0 = ($unsigned(a) + $unsigned(b));"),
        "comb ANF temp missing: {s}"
    );
    assert!(s.contains("  assign sum = cv0;"), "comb def assign missing: {s}");
    // The register's own body is ANF'd separately (cv1) and selected by reset.
    assert!(s.contains("  wire [7:0] cv1;"), "body ANF temp missing: {s}");
    assert!(
        s.contains("    q <= (reset ? 8'd7 : cv1);"),
        "sized-init reset ternary missing: {s}"
    );
    assert!(!s.contains("if (reset)"), "legacy reset branch leaked: {s}");
}

#[test]
fn seq_core_keeps_a_comb_only_module_on_the_existing_core_path() {
    let out = output();
    let s = section(&out, "=== seq-core: seqCombCtrl (comb only -> existing core path) ===");
    // No registers: lowerSeqCore returns None (the rfl proof in the example
    // pins it), so the module keeps the existing comb core printer.
    assert!(s.contains("module seqCombCtrl ("), "header missing: {s}");
    assert!(s.contains("  assign cv0 = (sel ? a : b);"), "mux ANF temp missing: {s}");
    assert!(s.contains("  assign cv1 = ($unsigned(a) < $unsigned(b));"), "cmp ANF temp missing: {s}");
    assert!(!s.contains("always @"), "comb-only module must not grow an always block: {s}");
}

// ---------------- Seq-1: when folding ----------------

#[test]
fn seq_core_folds_a_when_enable_into_a_hold_ternary() {
    let out = output();
    let s = section(&out, "=== seq-core: seqWhenReg (init 3, when en { r := a }) ===");
    assert!(s.contains("module seqWhenReg ("), "header missing: {s}");
    assert!(s.contains("  input wire en,"), "enable port missing: {s}");
    assert!(s.contains("  output reg [3:0] r,"), "reg port missing: {s}");
    // Seq-1 fold: body = eMux en a (eVar r); the false arm is the REGISTER
    // ITSELF, i.e. the explicit hold fallback, and it is ANF'd outside.
    assert!(s.contains("  wire [3:0] cv0;"), "fold ANF temp missing: {s}");
    assert!(
        s.contains("  assign cv0 = (en ? a : r);"),
        "enable/hold mux missing or fallback not the register: {s}"
    );
    // ... and the reset ternary stays in the event body, selecting the init.
    assert!(
        s.contains("  always @(posedge clk or posedge reset) begin\n"),
        "canonical always header missing: {s}"
    );
    assert!(
        s.contains("    r <= (reset ? 4'd3 : cv0);\n"),
        "reset ternary assignment missing: {s}"
    );
    assert_eq!(s.matches("r <=").count(), 1, "one assignment per register: {s}");
    assert!(!s.contains("if (reset)") && !s.contains("if (en)"), "legacy if leaked: {s}");
    assert_eq!(s.matches(" ? ").count(), 2, "enable mux + reset ternary only: {s}");
}

#[test]
fn seq_core_folds_when_otherwise_with_the_later_write_outer() {
    let out = output();
    let s = section(&out, "=== seq-core: seqWhenElse (when sel / otherwise) ===");
    assert!(s.contains("module seqWhenElse ("), "header missing: {s}");
    // The otherwise branch's flat condition is the negation of the when
    // condition (!sel), printed as its own temp.
    assert!(s.contains("  wire cv0;\n  assign cv0 = (!sel);"), "negated enable missing: {s}");
    // First (earlier) write: eMux sel a (eVar q) — fallback is q.
    assert!(s.contains("  assign cv1 = (sel ? a : q);"), "when mux missing: {s}");
    // Second (later) write is the OUTER mux over the first: eMux !sel b cv1.
    assert!(
        s.contains("  assign cv2 = (cv0 ? b : cv1);"),
        "otherwise mux must wrap the earlier write: {s}"
    );
    let earlier = s.find("assign cv1 = (sel ? a : q);").expect("when mux missing");
    let later = s.find("assign cv2 = (cv0 ? b : cv1);").expect("otherwise mux missing");
    assert!(earlier < later, "source order must be preserved in the fold: {s}");
    assert!(s.contains("    q <= (reset ? 4'd0 : cv2);"), "reset ternary missing: {s}");
    assert!(!s.contains("if (sel)"), "legacy if leaked: {s}");
}

#[test]
fn seq_core_folds_elsewhen_with_the_flat_condition_from_the_tree() {
    let out = output();
    let s = section(&out, "=== seq-core: seqWhenElseWhen (when en / elsewhen sel) ===");
    assert!(s.contains("module seqWhenElseWhen ("), "header missing: {s}");
    // The elsewhen enable is `sel && !en` (the when context folded the
    // previous branch into it); lowering must reuse it verbatim.
    assert!(s.contains("  wire cv0;\n  assign cv0 = (!en);"), "negated prev missing: {s}");
    assert!(s.contains("  assign cv1 = (sel && cv0);"), "flat elsewhen cond missing: {s}");
    // Earlier write (when en) then the later write (elsewhen sel) OUTER.
    assert!(s.contains("  assign cv2 = (en ? a : sw);"), "when mux missing: {s}");
    assert!(s.contains("  assign cv3 = (cv1 ? b : cv2);"), "elsewhen mux missing: {s}");
    assert!(s.contains("    sw <= (reset ? 4'd1 : cv3);"), "reset ternary missing: {s}");
}

#[test]
fn seq_core_falls_back_to_legacy_for_a_register_without_init() {
    let out = output();
    let s = section(&out, "=== seq-core: seqLegacyReg (no init -> legacy fallback) ===");
    // Seq-0 requires an init value: the module falls back verbatim, which also
    // means the domain has no reset port and no reset ternary.
    assert!(s.contains("module seqLegacyReg ("), "header missing: {s}");
    assert!(s.contains("  output reg [3:0] q,"), "legacy reg port missing: {s}");
    assert!(s.contains("  always @(posedge clk) begin\n"), "legacy clocked header missing: {s}");
    assert!(s.contains("    q <= d;\n"), "legacy assignment missing: {s}");
    assert!(!s.contains("or posedge reset"), "no-init domain must not gain a reset: {s}");
    assert!(!s.contains("input wire reset"), "no-init domain must not gain a reset port: {s}");
    // No core temporaries leak into the fallback text.
    assert!(!s.contains("cv0") && !s.contains("cv1"), "core temp leaked into fallback: {s}");
}

#[test]
fn seq_core_falls_back_when_a_when_body_reads_its_register() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqLegacyWhen (when body reads its register -> legacy fallback) ===",
    );
    // `q + 1` reads the register leaf; the typed converters reject reg leaves,
    // so toCore returns None and the module keeps the legacy printer (the
    // documented input-shape gap, docs/hdl-seq-core-impl.md §2.2/§7.2).
    assert!(s.contains("module seqLegacyWhen ("), "header missing: {s}");
    assert!(s.contains("if (reset) begin"), "legacy reset branch missing: {s}");
    assert!(s.contains("if (en) begin"), "legacy enable branch missing: {s}");
    assert!(s.contains("q <= (q + 1);"), "legacy body missing: {s}");
    assert!(!s.contains("cv0") && !s.contains("cv1"), "core temp leaked into fallback: {s}");
}

#[test]
fn seq_core_falls_back_when_a_when_cond_reads_its_register() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqLegacyCond (when cond reads its register -> legacy fallback) ===",
    );
    // The enable `q === 0` reads a register leaf, so seqCondOf cannot convert
    // it; the module falls back verbatim (same input-shape rule as the body).
    assert!(s.contains("module seqLegacyCond ("), "header missing: {s}");
    assert!(s.contains("if (reset) begin"), "legacy reset branch missing: {s}");
    assert!(s.contains("if (q == 0) begin"), "legacy enable branch missing: {s}");
    assert!(s.contains("q <= d;"), "legacy body missing: {s}");
    assert!(!s.contains("cv0") && !s.contains("cv1"), "core temp leaked into fallback: {s}");
}

#[test]
fn seq_core_example_has_no_errors_on_l13a() {
    fn backend() -> Arc<Backend<CapturingClient>> {
        Backend::new_with_engine(CapturingClient::default(), Engine::L13a)
    }
    let b = backend();
    b.load_prelude();
    let uri = Url::parse("file:///hdl_seq_core.typort").unwrap();
    b.process_file(&uri, SRC, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let errs: Vec<_> = diags
        .iter()
        .filter(|(u, _)| u == &uri)
        .flat_map(|(_, ds)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
        .map(|d| d.message.clone())
        .collect();
    assert!(errs.is_empty(), "L13a reported errors: {errs:?}");
}
