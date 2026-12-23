//! Seq-0/Seq-1/Seq-2 sequential-core slice regression (docs/hdl-seq-core-design.md §5.1/§5.2).
//!
//! `examples/hdl_seq_core.typort` must lower its register modules through the
//! NEW `lowerSeqCore` / `seqVL` path and print the canonical sequential form:
//! one nonblocking assignment per register, the reset ternary INSIDE the
//! always block, the next-state body ANF'd OUTSIDE it, and the reset port only
//! when the domain carries an init value. Seq-1 folds `when`/`elsewhen`/
//! `otherwise` writes into ONE body: `foldl (en,v). eMux en v acc` over the
//! hold seed `eVar q`, later writes OUTER (Verilog last-wins). Seq-2 adds static
//! partial writes (`r[0]` / `r.slice[hi,lo]` -> `{untouched-high, v, untouched-low}`)
//! and SInt registers (`reg signed` / `output reg signed`). Modules outside the
//! slice (no-init regs, dynamic indices, SInt partial writes) must fall back to
//! the legacy printer verbatim (no core temporaries leak). Register reads in a
//! when body / condition are combinational leaves: the typed converters
//! accept the declaration leaf, and SeqCore reads it in the PRE-STATE
//! environment (natural `q := q + 1` / `when q === 0 { ... }` lower).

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
fn seq_core_lowers_a_when_body_that_reads_its_register() {
    let out = output();
    let s = section(&out, "=== seq-core: seqWhenBodyRead (when body reads a reg -> lowered) ===");
    // `q + 1` reads the register leaf as a COMBINATIONAL value; SeqCore's body
    // runs in the PRE-STATE environment, so the read is the current-cycle value.
    assert!(s.contains("module seqWhenBodyRead ("), "header missing: {s}");
    assert!(s.contains("  wire [3:0] cv0;\n"), "body ANF temp missing: {s}");
    assert!(
        s.contains("  assign cv0 = ($unsigned(q) + $unsigned(4'd1));"),
        "typed register-read add missing: {s}"
    );
    // Seq-1 hold fallback: a disabled enable keeps the register itself.
    assert!(s.contains("  assign cv1 = (en ? cv0 : q);"), "hold mux missing: {s}");
    assert!(
        s.contains("    q <= (reset ? 4'd0 : cv1);\n"),
        "reset ternary missing: {s}"
    );
    assert!(!s.contains("if (en)"), "legacy enable branch leaked: {s}");
    assert_eq!(s.matches("q <=").count(), 1, "one assignment per register: {s}");
}

#[test]
fn seq_core_lowers_a_when_cond_that_reads_its_register() {
    let out = output();
    let s = section(&out, "=== seq-core: seqWhenCondRead (when cond reads a reg -> lowered) ===");
    // The enable `q === 0` reads the register leaf as a COMBINATIONAL value;
    // the condition is the PRE-STATE value, exactly what legacy `if (q == 0)`
    // tested.
    assert!(s.contains("module seqWhenCondRead ("), "header missing: {s}");
    assert!(
        s.contains("  wire cv0;\n  assign cv0 = ($unsigned(q) == $unsigned(4'd0));"),
        "typed register-read comparison missing: {s}"
    );
    assert!(s.contains("  assign cv1 = (cv0 ? d : q);"), "gated hold mux missing: {s}");
    assert!(
        s.contains("    q <= (reset ? 4'd0 : cv1);\n"),
        "reset ternary missing: {s}"
    );
    assert!(!s.contains("if (q == 0)"), "legacy cond branch leaked: {s}");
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

// ---------------- Seq-2: partial writes ----------------

#[test]
fn seq_core_lowers_static_partial_writes_to_a_bitswrite_concat() {
    let out = output();
    let s = section(&out, "=== seq-core: seqPart (r[0] := x; r.slice[2,1] := y) ===");
    assert!(s.contains("module seqPart ("), "header missing: {s}");
    assert!(s.contains("  input wire [1:0] y,"), "slice value port missing: {s}");
    assert!(s.contains("  output reg [3:0] r,"), "reg port missing: {s}");
    // First write (r[0] := x): bitsWrite(r,0,0,x) = {r[3:1], x} — the untouched
    // high slice plus the 1-bit value.
    assert!(s.contains("  assign cv0 = (r[3:1]);"), "untouched high slice missing: {s}");
    assert!(s.contains("  assign cv1 = (x);"), "word1 of the bit value missing: {s}");
    assert!(s.contains("  assign cv2 = {cv0, cv1};"), "bit-write concat missing: {s}");
    // Second write (r.slice[2,1] := y) folds on top of the FIRST write's value:
    // bitsWrite(cv2,2,1,y) = {cv2[3:3], y, cv2[0:0]}.
    assert!(s.contains("  assign cv3 = (cv2[3:3]);"), "high slice of the folded value missing: {s}");
    assert!(s.contains("  assign cv4 = {cv3, y};"), "slice-write value concat missing: {s}");
    assert!(s.contains("  assign cv9 = {cv4, cv8};"), "slice-write final concat missing: {s}");
    // One nonblocking assignment per register, reset ternary inside it.
    assert!(
        s.contains("  always @(posedge clk or posedge reset) begin\n"),
        "canonical always header missing: {s}"
    );
    assert!(s.contains("    r <= (reset ? 4'd0 : cv9);\n"), "reset ternary missing: {s}");
    assert_eq!(s.matches("r <=").count(), 1, "exactly one assignment per register: {s}");
    assert!(!s.contains("if (reset)"), "legacy reset branch leaked: {s}");
    assert!(!s.contains("r[0] <="), "partial writes must not stay raw assignments: {s}");
}

#[test]
fn seq_core_folds_a_partial_write_back_to_the_untouched_bits() {
    let out = output();
    let s = section(&out, "=== seq-core: seqPart (r[0] := x; r.slice[2,1] := y) ===");
    // The partial-write concat keeps the register's untouched slices: the first
    // write reads r[3:1], the final body mixes the written bit/slice with the
    // held low bit. No write drives the whole register unconditionally.
    assert!(s.contains("  assign cv0 = (r[3:1]);"), "untouched bits 3..1 missing: {s}");
    assert!(s.contains("  assign cv3 = (cv2[3:3]);"), "held bit 3 missing: {s}");
    assert!(s.contains("  assign cv8 = (cv7[0:0]);"), "held bit 0 missing: {s}");
    assert!(!s.contains("cv9 = y;"), "whole-register overwrite leaked: {s}");
    assert!(!s.contains("reset ? 4'd0 : y"), "whole-register overwrite leaked: {s}");
}

#[test]
fn seq_core_composes_a_gated_partial_write_with_the_hold_fallback() {
    let out = output();
    let s = section(&out, "=== seq-core: seqPartWhen (when en { r[0] := x }) ===");
    assert!(s.contains("module seqPartWhen ("), "header missing: {s}");
    // bitsWrite(r,0,0,x) = {r[3:1], x}; the Seq-1 fold wraps it in
    // eMux en (bitsWrite ...) (eVar r) — disabled writes HOLD the register.
    assert!(s.contains("  assign cv2 = {cv0, cv1};"), "bit-write concat missing: {s}");
    assert!(
        s.contains("  assign cv3 = (en ? cv2 : r);"),
        "gated partial write must fall back to eVar r: {s}"
    );
    assert!(s.contains("    r <= (reset ? 4'd0 : cv3);\n"), "reset ternary missing: {s}");
    assert_eq!(s.matches("r <=").count(), 1, "one assignment per register: {s}");
    assert!(!s.contains("if (en)"), "legacy enable branch leaked: {s}");
}

#[test]
fn seq_core_falls_back_for_a_non_literal_index() {
    let out = output();
    let s = section(&out, "=== seq-core: seqLegacyDynIdx (non-literal index -> legacy fallback) ===");
    // The LHS index is `~0`, not a ground literal: lowering must not guess a bit
    // position, so the whole module keeps the legacy printer text.
    assert!(s.contains("module seqLegacyDynIdx ("), "header missing: {s}");
    assert!(s.contains("if (reset) begin"), "legacy reset branch missing: {s}");
    assert!(s.contains("r[~0] <= x;"), "legacy partial assignment missing: {s}");
    assert!(!s.contains("assign cv"), "core temp leaked into fallback: {s}");
    assert!(!s.contains("reset ?"), "canonical reset ternary leaked into fallback: {s}");
}

#[test]
fn seq_core_falls_back_for_a_sint_partial_write() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqLegacySIntPart (SInt partial write -> legacy fallback) ===",
    );
    // Partial writes are modelled for hBits registers only; an SInt bit surgery
    // would need signed-aware slicing, so the module falls back verbatim.
    assert!(s.contains("module seqLegacySIntPart ("), "header missing: {s}");
    assert!(s.contains("output reg signed [3:0] s,"), "legacy signed reg port missing: {s}");
    assert!(s.contains("s[2:1] <= y;"), "legacy partial assignment missing: {s}");
    assert!(!s.contains("assign cv"), "core temp leaked into fallback: {s}");
}

// ---------------- Seq-2: SInt registers ----------------

#[test]
fn seq_core_lowers_a_sint_accumulator() {
    let out = output();
    let s = section(&out, "=== seq-core: seqSIntAcc (SInt acc + inc, init 0) ===");
    assert!(s.contains("module seqSIntAcc ("), "header missing: {s}");
    // Signed declarations exactly like the legacy printer.
    assert!(s.contains("  input wire signed [7:0] inc,"), "signed input port missing: {s}");
    assert!(s.contains("  output reg signed [7:0] acc,"), "signed out-reg port missing: {s}");
    // Typed signed addition, ANF'd outside the always block.
    assert!(s.contains("  wire signed [7:0] cv0;"), "signed ANF temp missing: {s}");
    assert!(s.contains("  assign cv0 = (acc + inc);"), "signed add missing: {s}");
    assert!(
        s.contains("  always @(posedge clk or posedge reset) begin\n"),
        "canonical always header missing: {s}"
    );
    assert!(s.contains("    acc <= (reset ? 8'd0 : cv0);\n"), "reset ternary missing: {s}");
    assert_eq!(s.matches("acc <=").count(), 1, "one assignment per register: {s}");
}

#[test]
fn seq_core_prints_an_internal_sint_register_without_losing_ports() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqSIntInner (internal reg signed + output wire reads state) ===",
    );
    assert!(s.contains("module seqSIntInner ("), "header missing: {s}");
    // Regression: when the previous port groups are empty, the synthesized
    // clock/reset ports must APPEND to the combinational port text, not replace
    // it (seqVAddPort(first=true) used to discard the accumulator).
    assert!(s.contains("  output wire signed [7:0] q,"), "comb output port lost: {s}");
    assert!(s.contains("  input wire signed [7:0] inc,"), "comb input port lost: {s}");
    // Internal signed register declaration + comb def reading its state.
    assert!(s.contains("  reg signed [7:0] acc;\n"), "internal reg signed missing: {s}");
    assert!(s.contains("  assign q = acc;\n"), "state read missing: {s}");
    assert!(s.contains("  assign cv0 = (acc + inc);"), "signed add missing: {s}");
    assert!(s.contains("    acc <= (reset ? 8'd2 : cv0);\n"), "reset ternary missing: {s}");
}

#[test]
fn seq_core_lowers_a_sint_literal_body() {
    let out = output();
    let s = section(&out, "=== seq-core: seqSIntBody (s := x + 3, init 5) ===");
    assert!(s.contains("module seqSIntBody ("), "header missing: {s}");
    assert!(s.contains("  output reg signed [7:0] s,"), "signed out-reg port missing: {s}");
    // The Nat literal enters the signed operand path as a sized (8-bit) literal.
    assert!(s.contains("  assign cv0 = (x + 8'd3);"), "sized signed literal add missing: {s}");
    assert!(s.contains("    s <= (reset ? 8'd5 : cv0);\n"), "sized init reset ternary missing: {s}");
    assert_eq!(s.matches("s <=").count(), 1, "one assignment per register: {s}");
}
