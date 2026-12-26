//! Seq-0/Seq-1/Seq-2/Seq-3 sequential-core slice regression
//! (docs/hdl-seq-core-design.md §5.1/§5.2).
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
//! slice (extra clock domains, mem, instances, compat user-clock modules,
//! dynamic indices, width-mismatched partial values, SInt partial writes) must
//! fall back to the legacy printer verbatim (no core temporaries leak).
//! SIMULATION ASSERTIONS (`assertExpr` / `assertExprCd`) are NOT outside the
//! slice: they are verification-only statements, so the seq core DROPS them from
//! the synthesized datapath and keeps the legacy reference printer as the
//! simulation-complete path (translate_off / $display / extra clock-domain
//! ports). Seq-3 adds init-less registers (with the PER-DOMAIN reset-port rule:
//! hold through reset when the domain has an init somewhere, no reset port at
//! all when it does not), the 1-bit Bool declarations (`reg flag;` /
//! `output reg flag`) and the init-less / 1-bit output-reg forms. Register reads in a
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
    let raw = out
        .split(title)
        .nth(1)
        .unwrap_or_else(|| panic!("section {title:?} missing from output:\n{out}"))
        .split("=== seq-core:")
        .next()
        .unwrap();
    // Elaboration check warnings (`[hdl][warning] ...` / `[typort][warning] ...`)
    // are diagnostics printed BEFORE the next case's title, not datapath text:
    // they must not become part of a pinned Verilog section (the coverage report
    // strips them the same way).
    raw.lines()
        .filter(|l| !l.starts_with("[hdl][warning]") && !l.starts_with("[typort][warning]"))
        .collect::<Vec<_>>()
        .join("\n")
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
fn seq_core_falls_back_to_legacy_for_an_extra_clock_domain() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqLegacyCdReg (extra clock domain -> legacy fallback) ===",
    );
    // A register declared on a second clock domain (bufferCCUIntCd's synced
    // register: createRegWidthCd + regAssignCd) is outside the single-domain
    // slice, so the module keeps the legacy text verbatim.
    assert!(s.contains("module seqLegacyCdReg ("), "header missing: {s}");
    assert!(s.contains("  reg [3:0] synced_sync;\n"), "legacy reg missing: {s}");
    assert!(
        s.contains("  always @(posedge clk2) begin\n"),
        "legacy extra-domain header missing: {s}"
    );
    assert!(s.contains("    synced_sync <= a;\n"), "legacy assignment missing: {s}");
    // The extra domain has no init in this module, so it has no reset port, and
    // the main domain contributes no clock port either (the legacy rule).
    assert!(!s.contains("reset"), "no-init domain must not gain a reset: {s}");
    // No core temporaries leak into the fallback text.
    assert!(!s.contains("assign cv"), "core temp leaked into fallback: {s}");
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
// ---------------- Seq-3: reset-port existence, Bool regs, out-regs ----------------

/// An init-less register in a domain that HAS an init keeps the domain's reset
/// port and holds through reset: `q <= (reset ? q : body);` (never cleared).
#[test]
fn seq_core_holds_an_init_less_register_through_the_domain_reset() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqNoInitHold (no-init reg, domain has an init) ===",
    );
    assert!(s.contains("module seqNoInitHold ("), "header missing: {s}");
    // The initialized sibling really emits the reset port...
    assert!(s.contains("  output reg [3:0] r,"), "init reg port missing: {s}");
    assert!(s.contains("  input wire clk,"), "clock port missing: {s}");
    assert!(s.contains("  input wire reset\n);"), "reset port missing: {s}");
    // ...and the init-less register is declared as an internal `reg`.
    assert!(s.contains("  reg [3:0] q;\n"), "init-less reg declaration missing: {s}");
    assert!(s.contains("  assign qCopy = q;\n"), "state read missing: {s}");
    assert!(
        s.contains("  always @(posedge clk or posedge reset) begin\n"),
        "canonical always header missing: {s}"
    );
    // The initialized register selects its literal...
    assert!(
        s.contains("    r <= (reset ? 4'd3 : d);\n"),
        "initialized register reset ternary missing/wrong: {s}"
    );
    // ...while the init-less one selects ITSELF (hold through reset), not zero.
    assert!(
        s.contains("    q <= (reset ? q : d);\n"),
        "init-less register must hold through reset: {s}"
    );
    assert!(!s.contains("q <= (reset ? 4'd0"), "init-less register must not be cleared: {s}");
    assert!(!s.contains("if (reset)"), "legacy reset branch leaked: {s}");
    assert_eq!(s.matches("q <=").count(), 1, "one assignment per register: {s}");
}

/// A domain with NO init anywhere emits no reset port and no reset selector:
/// the next state is just the body (legacy `always @(posedge clk)`).
#[test]
fn seq_core_prints_a_reset_less_domain_without_any_reset_port() {
    let out = output();
    let s = section(&out, "=== seq-core: seqNoInitBare (no-init reg, no reset in the domain) ===");
    assert!(s.contains("module seqNoInitBare ("), "header missing: {s}");
    assert!(s.contains("  output reg [3:0] q,"), "reg port missing: {s}");
    // Only the clock is synthesized; there is no reset port and no reset edge.
    assert!(s.contains("  input wire clk\n);"), "reset-less port list wrong: {s}");
    assert!(!s.contains("reset"), "reset leaked into a reset-less domain: {s}");
    assert!(
        s.contains("  always @(posedge clk) begin\n"),
        "reset-less always header missing: {s}"
    );
    // No reset selector at all: the body alone is the next state.
    assert!(s.contains("    q <= d;\n"), "plain next-state assignment missing: {s}");
    assert!(!s.contains(" ? "), "reset-less domain must not grow a ternary: {s}");
}

/// A 1-bit Bool register (`createReg`) is hBool state: declared as a width-less
/// `reg flag;`, next state a typed Bool expression, reset ternary when the
/// domain has an init (hold through reset here).
#[test]
fn seq_core_lowers_a_bool_register_with_the_width_less_declaration() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqBoolHold (Bool internal reg, hold through reset) ===",
    );
    assert!(s.contains("module seqBoolHold ("), "header missing: {s}");
    // Bool keeps the no-width spelling in both the declaration and the read.
    assert!(s.contains("  reg flag;\n"), "width-less Bool reg declaration missing: {s}");
    assert!(!s.contains("reg [0:0] flag;"), "Bool reg grew a width: {s}");
    assert!(s.contains("  output wire flagOut,"), "Bool output port missing: {s}");
    assert!(s.contains("  assign flagOut = flag;\n"), "state read missing: {s}");
    // The Bool next state is the gated mux over the register (hold fallback).
    assert!(
        s.contains("  assign cv1 = (en ? a : flag);"),
        "Bool enable/hold mux missing: {s}"
    );
    assert!(
        s.contains("    flag <= (reset ? flag : cv1);\n"),
        "Bool register must hold through reset: {s}"
    );
    assert!(s.contains("  input wire reset\n);"), "reset port missing: {s}");
    assert_eq!(s.matches("flag <=").count(), 1, "one assignment per register: {s}");
    assert!(!s.contains("if (reset)") && !s.contains("if (en)"), "legacy if leaked: {s}");
}

/// A Bool `output reg` (createOutReg): the port line itself is `output reg
/// flag` (no width), and a reset-less domain prints the body without a ternary.
#[test]
fn seq_core_lowers_a_bool_output_reg_without_a_reset() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqBoolOutBare (Bool output reg, no reset in the domain) ===",
    );
    assert!(s.contains("module seqBoolOutBare ("), "header missing: {s}");
    // The output-reg port line declares the register itself: no body `reg` line.
    assert!(s.contains("  output reg flag,"), "width-less output reg port missing: {s}");
    assert!(!s.contains("  reg flag;"), "duplicate internal reg declaration: {s}");
    assert!(s.contains("  input wire clk\n);"), "reset-less port list wrong: {s}");
    assert!(!s.contains("reset"), "reset leaked into a reset-less domain: {s}");
    assert!(
        s.contains("  always @(posedge clk) begin\n"),
        "reset-less always header missing: {s}"
    );
    assert!(s.contains("  assign cv0 = (en ? a : flag);"), "hold mux missing: {s}");
    assert!(s.contains("    flag <= cv0;\n"), "plain Bool next state missing: {s}");
}

/// An SInt `output reg` without an init (createSIntOutRegWidth): signed port,
/// no reset port, next state is the typed SInt body.
#[test]
fn seq_core_lowers_an_init_less_sint_output_reg() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqSIntNoInitOut (SInt out-reg without init, no reset) ===",
    );
    assert!(s.contains("module seqSIntNoInitOut ("), "header missing: {s}");
    assert!(s.contains("  input wire signed [7:0] inc,"), "signed input missing: {s}");
    assert!(
        s.contains("  output reg signed [7:0] acc,"),
        "signed init-less out-reg port missing: {s}"
    );
    assert!(s.contains("  wire signed [7:0] cv0;\n"), "signed ANF temp missing: {s}");
    assert!(s.contains("  assign cv0 = (acc + inc);"), "signed add missing: {s}");
    assert!(s.contains("  always @(posedge clk) begin\n"), "reset-less header missing: {s}");
    assert!(s.contains("    acc <= cv0;\n"), "plain next-state assignment missing: {s}");
    assert!(!s.contains("reset"), "reset leaked into a reset-less domain: {s}");
}

/// The 1-bit WIDTH declaration form (createOutRegWidthInit with w = 1) keeps the
/// width spelling (`output reg [0:0]`) and its sized reset literal; the port line
/// is the only declaration (no duplicate `reg` in the body).
#[test]
fn seq_core_lowers_a_one_bit_width_output_reg_with_init() {
    let out = output();
    let s = section(&out, "=== seq-core: seqWidth1OutReg (1-bit width out-reg with init) ===");
    assert!(s.contains("module seqWidth1OutReg ("), "header missing: {s}");
    assert!(s.contains("  input wire [0:0] d1,"), "1-bit input missing: {s}");
    assert!(s.contains("  output reg [0:0] q1,"), "1-bit out-reg port missing: {s}");
    assert!(s.contains("  input wire reset\n);"), "reset port missing: {s}");
    assert!(!s.contains("  reg [0:0] q1;"), "duplicate internal reg declaration: {s}");
    assert!(
        s.contains("    q1 <= (reset ? 1'd1 : d1);\n"),
        "sized 1-bit reset ternary missing: {s}"
    );
    assert_eq!(s.matches("q1 <=").count(), 1, "one assignment per register: {s}");
}

// --------------- Stage A: memory as registered state (design §4/§5) ---------------

/// Module BODY: the text after the header's `);` line. Used for the 12a
/// differential pin: the seq canonical header is a DIFFERENT (reversed
/// declaration) port order than legacy, so the two texts can never be equal
/// byte-for-byte; everything from `);` on must be byte-identical.
fn body_of(s: &str) -> &str {
    let i = s.find(");\n").expect("module header terminator missing");
    &s[i + 3..]
}

/// Stage A pins, all measured through the real elaborator:
///
/// POSITIVE (design §5): the 12a shape (memUInt(8, 64), clocked write, inline
/// sync read) lowers through lowerSeqCore (rfl-proven Some in the example) and
/// prints the legacy BODY verbatim: reg [7:0] rd;, reg [7:0] myRam [0:63];,
/// assign out = rd;, ONE always @(posedge clk) containing
/// if (en) begin / myRam[addr] <= d; / end then rd <= myRam[addr];. The
/// HEADER is the seq printer's canonical reversed-declaration order; legacy
/// source order is NOT reproduced (recorded in the design doc §9.2, lead
/// decision). The read is NOT hoisted: no ANF temp and no `assign rd = ...`
/// exists, so the nonblocking pre-edge sample stays inside the clock block.
///
/// RESET (the design's one SILENT risk, plus invariant I9): an init-less read
/// register in a domain whose reset port exists prints the hold ternary
/// rd <= (reset ? rd : mem[addr]);, and EVERY memory write in such a domain is
/// guarded by the reset complement (if ((!reset) && (en)) begin), because
/// legacy emits all clocked lines in the reset branch's else.
///
/// STAGE B (docs/hdl-core-memory-slice-design.md §5): a combinational (async)
/// read is a WHOLE-DEF expression in the module's comb part, and a when-wrapped
/// write keeps the wrapper as its own nested guard. Positive pins:
/// seqMemAsyncRead (flat write + async read, zero-register SeqCore) and
/// seqMemWhenWriteAsync (12d: `when en { ram.write(...) }`, nested `if` guards
/// byte-identical to legacy's always body).
///
/// NEGATIVE (verbatim legacy fallback, proven by rfl in the example): SInt cell
/// async read (seqLegacyMemSIntAsync), Bool w=1 cell (seqLegacyMemBoolAsync),
/// two memories (seqLegacyMemMultiAsync), unconvertible write address
/// (seqLegacyMemAddr), memory read inside an expression (seqLegacyMemInExpr),
/// and a reset-named write enable (seqLegacyMemRstEnable).
#[test]
fn seq_core_pins_the_memory_slice_and_its_legacy_fallbacks() {
    let out = output();

    // ---- positive: 12a shape, exact text + body byte-identical to legacy ----
    let s = section(&out, "=== seq-core: seqMemWriteRead (12a: clocked write + inline sync read) ===");
    let expected = r#"module seqMemWriteRead (
  output wire [7:0] out,
  input wire en,
  input wire [7:0] d,
  input wire [7:0] addr,
  input wire clk
);
  reg [7:0] rd;
  reg [7:0] myRam [0:63];
  assign out = rd;
  always @(posedge clk) begin
    if (en) begin
      myRam[addr] <= d;
    end
    rd <= myRam[addr];
  end
endmodule"#;
    assert_eq!(s.trim(), expected, "12a seq-core text changed: {s}");
    // Port/memory argument order comes from createMem(name, words, width) args
    // 2/3, i.e. memUInt(8, 64) -> `[0:63]` cells of 8 bits (I7 / trap T8); the
    // declaration slot sits between the register declarations and the assigns
    // (I2), and the write keeps its guard (I3 / trap T6).
    assert!(s.contains("  reg [7:0] myRam [0:63];\n"), "memory declaration shape changed: {s}");
    let reg_decl = s.find("  reg [7:0] rd;\n").expect("read register declaration missing");
    let mem_decl = s.find("  reg [7:0] myRam [0:63];\n").expect("memory declaration missing");
    let assign = s.find("  assign out = rd;\n").expect("comb assign missing");
    assert!(reg_decl < mem_decl && mem_decl < assign, "declaration order changed: {s}");
    assert!(s.contains("    if (en) begin\n      myRam[addr] <= d;\n    end\n"), "guarded write missing: {s}");
    // The sync read is INLINE in the always block: never an ANF temp, never a
    // continuous assign (traps T2/T4). "No cv temp" is the invariant as a test.
    assert!(s.contains("    rd <= myRam[addr];\n"), "inline sync read missing: {s}");
    assert_eq!(s.matches("always @").count(), 1, "exactly one always block: {s}");
    assert!(!s.contains("assign rd ="), "sync read printed as an async assign (trap T2): {s}");
    assert!(
        !s.lines().any(|l| l.trim_start().starts_with("wire ")),
        "a memory read must not allocate an ANF temp (trap T4): {s}"
    );
    let block = s.find("always @(posedge clk)").expect("always block missing");
    let read = s.find("rd <= myRam[addr];").expect("sync read missing");
    assert!(block < read, "sync read must stay inside the always block: {s}");
    // Body differential vs the legacy printer of the SAME tree: byte-identical.
    let legacy = section(&out, "=== seq-core: seqMemWriteRead (legacy reference text for the same tree) ===");
    assert_eq!(
        body_of(s.trim()).trim_end(),
        body_of(legacy.trim()).trim_end(),
        "12a BODY is no longer byte-identical to legacy:\nseq:\n{s}\nlegacy:\n{legacy}"
    );
    assert!(
        !body_of(s.trim()).contains("reset ?") && !body_of(s.trim()).contains("input wire reset"),
        "12a has no init register: no reset port / ternary may appear: {s}"
    );

    // ---- positive: reset domain, guarded write + hold-through-reset read ----
    let r = section(&out, "=== seq-core: seqMemResetRead (memory in a reset domain: guarded write + hold read) ===");
    let expected_rst = r#"module seqMemResetRead (
  output wire [3:0] out,
  input wire en,
  input wire [3:0] d,
  input wire [3:0] addr,
  output reg [3:0] q,
  input wire clk,
  input wire reset
);
  reg [3:0] rd;
  reg [3:0] ram [0:7];
  assign out = rd;
  wire [3:0] cv0;
  assign cv0 = ($unsigned(q) + $unsigned(4'd1));
  always @(posedge clk or posedge reset) begin
    if ((!reset) && (en)) begin
      ram[addr] <= d;
    end
    q <= (reset ? 4'd0 : cv0);
    rd <= (reset ? rd : ram[addr]);
  end
endmodule"#;
    assert_eq!(r.trim(), expected_rst, "reset-domain memory text changed: {r}");
    // I9: the write is gated by the reset COMPLEMENT (legacy puts every clocked
    // line in the reset else), and the init-less read register HOLDS through
    // reset instead of being cleared (the design's one silent risk).
    assert!(r.contains("    if ((!reset) && (en)) begin\n      ram[addr] <= d;\n    end\n"), "reset guard missing: {r}");
    assert_eq!(r.matches("rd <= (reset ? rd : ram[addr]);").count(), 1, "hold-through-reset read ternary missing: {r}");
    assert!(!r.contains("rd <= (reset ? 4'd0"), "the memory read register must never be cleared: {r}");
    assert_eq!(r.matches("or posedge reset").count(), 1, "reset edge must be in the sensitivity list: {r}");

    // ---- positive: write-only memory (no read register, no reset port) ----
    let w = section(&out, "=== seq-core: seqMemWriteOnly (write-only memory: decl + guardless write) ===");
    let expected_w = r#"module seqMemWriteOnly (
  input wire en,
  input wire [3:0] d,
  input wire [1:0] addr,
  output reg [3:0] q,
  input wire clk
);
  reg [3:0] ram [0:3];
  wire [3:0] cv0;
  assign cv0 = ($unsigned(q) + $unsigned(4'd1));
  always @(posedge clk) begin
    if (en) begin
      ram[addr] <= d;
    end
    q <= cv0;
  end
endmodule"#;
    assert_eq!(w.trim(), expected_w, "write-only memory text changed: {w}");
    assert!(!w.contains("or posedge reset"), "write-only domain has no init: no reset port: {w}");

    // ---- positive: literal-1 enable in a reset domain: guardless but reset-gated ----
    let g = section(&out, "=== seq-core: seqMemLitEnableRst (literal-1 enable in a reset domain: guardless write, reset-gated) ===");
    let expected_g = r#"module seqMemLitEnableRst (
  output wire [3:0] out,
  input wire [3:0] d,
  input wire [1:0] addr,
  output reg [3:0] q,
  input wire clk,
  input wire reset
);
  reg [3:0] rd;
  reg [3:0] ram [0:3];
  assign out = rd;
  wire [3:0] cv0;
  assign cv0 = ($unsigned(q) + $unsigned(4'd1));
  always @(posedge clk or posedge reset) begin
    if (!reset) begin
      ram[addr] <= d;
    end
    q <= (reset ? 4'd0 : cv0);
    rd <= (reset ? rd : ram[addr]);
  end
endmodule"#;
    assert_eq!(g.trim(), expected_g, "guardless reset-domain memory text changed: {g}");
    // The redundant `if (1'b1)` guard is dropped (legacy does the same), but the
    // reset gate REMAINS: an assert is never active while reset is asserted (I9).
    assert!(!g.contains("if (1'b1)"), "redundant literal guard must be dropped: {g}");
    assert!(g.contains("    if (!reset) begin\n      ram[addr] <= d;\n    end\n"), "reset complement guard missing: {g}");

    // ---- positive (Stage B): flat write + ASYNC read, zero-register SeqCore ----
    let s = section(&out, "=== seq-core: seqMemAsyncRead (Stage B: async read + clocked write, zero registers) ===");
    let expected_async = r#"module seqMemAsyncRead (
  output wire [3:0] out,
  input wire en,
  input wire [3:0] d,
  input wire [1:0] addr,
  input wire clk
);
  wire [3:0] rd;
  reg [3:0] ram [0:3];
  assign out = rd;
  assign rd = ram[addr];
  always @(posedge clk) begin
    if (en) begin
      ram[addr] <= d;
    end
  end
endmodule"#;
    assert_eq!(s.trim(), expected_async, "Stage-B async-read seq text changed: {s}");
    // The async read is a COMBINATIONAL def: declaration + plain array assign,
    // and it must NOT be turned into a clocked read register or an always body
    // line (traps T2/T3). The clocked write still owns the only always block.
    assert!(s.contains("  wire [3:0] rd;\n"), "read wire missing: {s}");
    assert!(s.contains("  reg [3:0] ram [0:3];\n"), "memory declaration missing: {s}");
    assert!(s.contains("  assign rd = ram[addr];\n"), "plain async read missing: {s}");
    assert_eq!(s.matches("always @").count(), 1, "exactly one always block: {s}");
    let always = s.find("always @(posedge clk)").expect("always block missing");
    let read = s.find("assign rd = ram[addr];").expect("async read missing");
    assert!(read < always, "async read must stay OUTSIDE the always block: {s}");
    assert!(s.contains("    if (en) begin\n      ram[addr] <= d;\n    end\n"), "clocked write missing: {s}");

    // ---- positive (Stage B, 12d): when-wrapped write, nested guards ----
    let ww = section(&out, "=== seq-core: seqMemWhenWriteAsync (Stage B 12d: when-gated write, nested guards) ===");
    let expected_when = r#"module seqMemWhenWriteAsync (
  output wire [3:0] out,
  input wire en,
  input wire [3:0] d,
  input wire [3:0] addr,
  input wire clk
);
  wire [3:0] rd;
  reg [3:0] ram [0:7];
  assign out = rd;
  assign rd = ram[addr];
  always @(posedge clk) begin
    if (en) begin
    if (en) begin
      ram[addr] <= d;
    end
    end
  end
endmodule"#;
    assert_eq!(ww.trim(), expected_when, "12d when-wrapped write text changed: {ww}");
    // The wrapper guard and the write enable are TWO real guards and are printed
    // NESTED, exactly like the legacy text (trap T6: never one folded `&&`).
    let wl = section(&out, "=== seq-core: seqMemWhenWriteAsync (legacy reference text for the same tree) ===");
    assert!(ww.contains("    if (en) begin\n    if (en) begin\n      ram[addr] <= d;\n    end\n    end\n"), "nested guards missing: {ww}");
    assert!(!ww.contains("(en && en)"), "guards must not be folded into one expression: {ww}");
    // The ALWAYS-BODY text is byte-identical to legacy (only the header port order
    // and the comb-def order are canonical): evaluate the clocked block as text.
    let always_of = |x: &str| {
        let i = x.find("  always @").expect("always block missing");
        x[i..].trim_end().to_string()
    };
    assert_eq!(always_of(ww.trim()), always_of(wl.trim()), "12d always-body text differs from legacy:\nseq:\n{ww}\nlegacy:\n{wl}");
    assert!(wl.contains("module seqMemWhenWriteAsync (") && wl.contains("  input wire [3:0] addr,\n  input wire [3:0] d,\n  input wire en,\n  output wire [3:0] out,\n  input wire clk\n);\n"), "legacy reference is not the legacy printer: {wl}");

    // ---- negative 2: unconvertible write address -> verbatim legacy ----
    let a = section(&out, "=== seq-core: seqLegacyMemAddr (unconvertible write address -> legacy fallback) ===");
    assert!(a.contains("module seqLegacyMemAddr ("), "header missing: {a}");
    // Legacy source-order header => the text really is the legacy printer.
    assert!(a.contains("  input wire [1:0] addr,\n  input wire [3:0] d,\n  input wire en,\n  output wire [3:0] out,\n"), "legacy header order missing (not a fallback): {a}");
    assert!(a.contains("      ram[(addr + 1)] <= d;\n"), "legacy write text missing: {a}");
    assert!(!a.contains("cv"), "core temp leaked into fallback: {a}");

    // ---- negative 3: memory read inside an expression -> verbatim legacy ----
    let e = section(&out, "=== seq-core: seqLegacyMemInExpr (memory read inside an expression -> legacy fallback) ===");
    assert!(e.contains("module seqLegacyMemInExpr ("), "header missing: {e}");
    assert!(e.contains("      q <= (ram[addr] + d);\n"), "legacy expression read missing: {e}");
    assert!(e.contains("    if (reset) begin\n      q <= 0;\n    end else begin\n"), "legacy reset branch missing: {e}");
    assert!(!e.contains("reset ?"), "canonical reset ternary leaked into fallback: {e}");
    assert!(!e.contains("cv"), "core temp leaked into fallback: {e}");

    // ---- negative 4: reset-named write enable -> verbatim legacy ----
    let z = section(&out, "=== seq-core: seqLegacyMemRstEnable (reset-named write enable -> legacy fallback) ===");
    assert!(z.contains("module seqLegacyMemRstEnable ("), "header missing: {z}");
    assert!(z.contains("      if (reset) begin\n        ram[addr] <= d;\n      end"), "legacy nested reset/enable guard missing: {z}");
    assert!(!z.contains("cv"), "core temp leaked into fallback: {z}");

    // ---- negative Stage-B cells: SInt / Bool(w=1) / multi-memory stay verbatim ----
    let si = section(&out, "=== seq-core: seqLegacyMemSIntAsync (SInt cell async read -> legacy fallback) ===");
    assert!(si.contains("module seqLegacyMemSIntAsync ("), "header missing: {si}");
    assert!(si.contains("  wire signed [3:0] rd;\n"), "legacy SInt read wire missing: {si}");
    assert!(si.contains("  assign rd = ram[addr];\n"), "legacy async read missing: {si}");
    assert!(!si.contains("cv"), "core temp leaked into fallback: {si}");
    let bl = section(&out, "=== seq-core: seqLegacyMemBoolAsync (Bool (w=1) cell async read -> legacy fallback) ===");
    assert!(bl.contains("module seqLegacyMemBoolAsync ("), "header missing: {bl}");
    assert!(bl.contains("  reg ram [0:3];\n"), "legacy 1-bit memory declaration (no range) missing: {bl}");
    assert!(bl.contains("  wire rd;\n"), "legacy Bool read wire missing: {bl}");
    assert!(!bl.contains("cv"), "core temp leaked into fallback: {bl}");
    let mu = section(&out, "=== seq-core: seqLegacyMemMultiAsync (two memories -> legacy fallback) ===");
    assert!(mu.contains("module seqLegacyMemMultiAsync ("), "header missing: {mu}");
    assert!(mu.contains("  reg [3:0] ramA [0:3];\n  reg [3:0] ramB [0:3];\n"), "legacy two-memory declarations missing: {mu}");
    assert!(mu.contains("  assign ra = ramA[addr];\n") && mu.contains("  assign rb = ramB[addr];\n"), "legacy async reads missing: {mu}");
    assert!(!mu.contains("cv"), "core temp leaked into fallback: {mu}");
}

/// A partial-write value whose width does not match the addressed range is
/// rejected (never truncated/guessed), so the module falls back verbatim.
#[test]
fn seq_core_falls_back_for_a_width_mismatched_partial_value() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqLegacyPartWide (width-mismatched partial value -> legacy fallback) ===",
    );
    assert!(s.contains("module seqLegacyPartWide ("), "header missing: {s}");
    assert!(s.contains("  input wire [2:0] y,"), "3-bit value port missing: {s}");
    assert!(s.contains("if (reset) begin"), "legacy reset branch missing: {s}");
    assert!(s.contains("r[2:1] <= y;\n"), "legacy partial assignment missing: {s}");
    assert!(!s.contains("assign cv"), "core temp leaked into fallback: {s}");
    assert!(!s.contains("reset ?"), "canonical reset ternary leaked into fallback: {s}");
}

/// Simulation assertions are VERIFICATION-ONLY, not datapath: the seq core DROPS
/// a clocked `assert` (assertExpr) from the SYNTHESIZED datapath — the module
/// still lowers, the next-state equation is unchanged, and NO assert artefact
/// (`// synthesis translate_off`, `$display`, `TYPORT_ASSERT_`) appears. The
/// legacy reference printer of the SAME tree still emits the assertion block:
/// that is the simulation-complete reference path, so the checks are not lost.
#[test]
fn seq_core_drops_a_clocked_assert_from_the_datapath() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqAssertDropped (assert dropped from the synthesized datapath) ===",
    );
    assert!(s.contains("module seqAssertDropped ("), "header missing: {s}");
    assert!(s.contains("  input wire [3:0] d,"), "input port missing: {s}");
    assert!(s.contains("  output reg [3:0] q,"), "reg port missing: {s}");
    assert!(s.contains("  input wire clk,"), "clock port missing: {s}");
    assert!(s.contains("  input wire reset\n);"), "reset port missing: {s}");
    assert!(
        s.contains("    q <= (reset ? 4'd1 : d);\n"),
        "canonical next-state equation missing: {s}"
    );
    assert_eq!(s.matches("q <=").count(), 1, "one assignment per register: {s}");
    assert!(!s.contains("if (reset) begin"), "legacy reset branch leaked: {s}");
    // The dropped assertion must leave no artefact of any kind in the core text.
    assert!(!s.contains("translate_off"), "assertion block leaked into the core print: {s}");
    assert!(!s.contains("$display"), "assertion display leaked into the core print: {s}");
    assert!(!s.contains("TYPORT_ASSERT_"), "assertion marker leaked into the core print: {s}");
    // Reference evidence: the legacy printer for the same tree keeps the check.
    let legacy = section(
        &out,
        "=== seq-core: seqAssertDroppedLegacy (legacy reference, assertion kept in translate_off) ===",
    );
    assert!(legacy.contains("module seqAssertDropped ("), "legacy header missing: {legacy}");
    assert!(
        legacy.contains("// synthesis translate_off"),
        "legacy assertion block missing: {legacy}"
    );
    assert!(
        legacy.contains("    if (!($unsigned(d) < $unsigned(8))) begin\n"),
        "legacy assertion condition missing: {legacy}"
    );
    assert!(
        legacy.contains("      $display(\"TYPORT_ASSERT_ERROR %0t %m: too big\", $time);\n"),
        "legacy assertion body missing: {legacy}"
    );
    assert!(legacy.contains("if (reset) begin"), "legacy reset branch missing: {legacy}");
}

/// A sub-module instance is outside the slice: the whole module keeps the legacy
/// text including the instance line.
#[test]
fn seq_core_falls_back_to_legacy_for_an_instance() {
    let out = output();
    let s = section(&out, "=== seq-core: seqLegacyInst (instance -> legacy fallback) ===");
    assert!(s.contains("module seqLegacyInst ("), "header missing: {s}");
    assert!(s.contains("    r <= c;\n"), "legacy clocked assignment missing: {s}");
    assert!(
        s.contains("  seqLegacyInstChild u (.a(a), .y(c));\n"),
        "legacy instance line missing: {s}"
    );
    assert!(!s.contains("assign cv"), "core temp leaked into fallback: {s}");
}

/// A module that declares its own clk as a real dIn port is DEDUPED, not
/// rejected: the compat fold emits clk/rst_n that way and the legacy emitter
/// gives an explicit same-named port precedence over the synthesized one. The
/// clock port must appear exactly ONCE (no second input wire clk) and the
/// implicit reset port (reset, no declaration init-less domain) still exists.
#[test]
fn seq_core_dedupes_an_explicit_clock_port() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqUserClkPort (explicit dIn clk port -> dedupe, no fallback) ===",
    );
    assert!(s.contains("module seqUserClkPort ("), "header missing: {s}");
    assert_eq!(
        s.matches("input wire clk").count(),
        1,
        "explicit clock port must be declared exactly once: {s}"
    );
    assert!(s.contains("  output reg [3:0] q,"), "reg port missing: {s}");
    assert!(s.contains("  input wire reset\n);"), "implicit reset port missing: {s}");
    assert!(
        s.contains("  always @(posedge clk or posedge reset) begin\n"),
        "canonical async-reset header missing: {s}"
    );
    assert!(s.contains("    q <= (reset ? 4'd1 : d);\n"), "reset ternary missing: {s}");
    assert!(!s.contains("if (reset)"), "legacy if leaked: {s}");
}

/// The reserved-name rule still REJECTS a same-named signal that is NOT a real
/// input (output clk): the explicit output is not the clock wire, so the
/// implicit clock would collide with it. V6 rejects -> legacy fallback verbatim.
#[test]
fn seq_core_falls_back_for_a_non_din_reserved_name() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqLegacyOutClk (non-dIn reserved name -> V6 reject) ===",
    );
    assert!(s.contains("module seqLegacyOutClk ("), "header missing: {s}");
    assert!(s.contains("output wire [3:0] clk"), "output clk port missing: {s}");
    assert!(s.contains("if (reset) begin"), "legacy reset branch missing: {s}");
    assert!(!s.contains("assign cv"), "core temp leaked into fallback: {s}");
    assert!(!s.contains("reset ?"), "canonical reset ternary leaked into fallback: {s}");
}

// ---------------- CHECK: the 07-registers shapes (coverage follow-up) ----------------

/// `07-registers` `regBasic`: an init-less `output reg` in a domain with no
/// initialised register. Seq-3 already accepted the declaration; the coverage
/// report used to call it FALLBACK only because the canonical body needs no
/// compound node (`r <= a;` => zero `cvN`), not because lowering failed.
/// This case pins lowering + the reset-less canonical text.
#[test]
fn seq_core_lowers_an_init_less_out_reg_in_a_reset_less_domain() {
    let out = output();
    let s = section(&out, "=== seq-core: seqOutRegBare (07: no-init out reg, no reset) ===");
    assert!(s.contains("module seqOutRegBare ("), "header missing: {s}");
    // `output reg` port row IS the declaration; the domain has no init, so no
    // reset value and therefore no reset port / reset edge / reset ternary.
    assert!(s.contains("  output reg [7:0] r,"), "reg port missing: {s}");
    assert!(s.contains("  input wire clk\n);"), "reset-less port list wrong: {s}");
    assert!(!s.contains("reset"), "reset leaked into a reset-less domain: {s}");
    assert!(
        s.contains("  always @(posedge clk) begin\n"),
        "canonical reset-less always header missing: {s}"
    );
    assert!(s.contains("    r <= a;\n"), "plain next-state assignment missing: {s}");
    assert_eq!(s.matches("r <=").count(), 1, "one assignment per register: {s}");
    // The fully core-printed body needs no compound node: no ANF temp at all.
    assert!(!s.contains("assign cv"), "no compound node => no ANF temp expected: {s}");
    assert!(!s.contains("if ("), "legacy if leaked: {s}");
}

/// `07-registers` `regInWhen` shape: a `when`-driven init-less out-reg in a
/// reset-less domain. Seq-1 still folds the enable into the explicit hold mux
/// (`en ? a : r`), but with no reset there is no reset ternary.
#[test]
fn seq_core_lowers_a_gated_init_less_out_reg_with_the_hold_mux() {
    let out = output();
    let s = section(&out, "=== seq-core: seqOutRegWhenBare (07f: gated no-init out reg, no reset) ===");
    assert!(s.contains("module seqOutRegWhenBare ("), "header missing: {s}");
    assert!(s.contains("  output reg [7:0] r,"), "reg port missing: {s}");
    assert!(!s.contains("reset"), "reset leaked into a reset-less domain: {s}");
    // The false arm of the enable mux is the register itself (hold fallback).
    assert!(s.contains("  wire [7:0] cv0;\n"), "fold ANF temp missing: {s}");
    assert!(s.contains("  assign cv0 = (en ? a : r);"), "hold mux missing: {s}");
    assert!(s.contains("    r <= cv0;\n"), "plain next-state assignment missing: {s}");
    assert!(!s.contains("if (en)"), "legacy enable branch leaked: {s}");
    assert_eq!(s.matches("r <=").count(), 1, "one assignment per register: {s}");
}

// ---------------- compat async reset branch -> SeqReset (blockers 25) ----------------

/// The Verilog-compat async active-low reset (the 25-verilog-reset vCntAsync
/// shape) is recognised as a RESET BRANCH, not folded into a mux: the emitted
/// always keeps the asynchronous reset edge in its sensitivity list and the
/// reset ternary prints the effective ActiveLow predicate !rst_n. This is the
/// semantic pin: anything that folded the reset into a synchronous always block
/// would lose negedge rst_n here.
#[test]
fn seq_core_lowers_a_compat_async_active_low_reset_to_seq_reset() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqAsyncRstLow (compat async active-low reset -> SeqReset, negedge in sensitivity) ===",
    );
    assert!(s.contains("module seqAsyncRstLow ("), "header missing: {s}");
    // Port dedupe: clk/rst_n are real dIn sigs from the compat fold, so each
    // must be declared exactly once (the implicit SeqCore ports are suppressed).
    assert_eq!(s.matches("input wire clk").count(), 1, "clock declared twice: {s}");
    assert!(s.contains("  input wire rst_n,\n"), "reset port missing: {s}");
    // The async reset edge MUST be in the sensitivity list.
    assert!(
        s.contains("  always @(posedge clk or negedge rst_n) begin\n"),
        "async reset edge is missing from the sensitivity list: {s}"
    );
    assert_eq!(s.matches("always @").count(), 1, "exactly one always block: {s}");
    // Reset arm: the effective ActiveLow predicate is the selector.
    assert!(s.contains("  wire [7:0] cv0;\n"), "ANF temp missing: {s}");
    assert!(
        s.contains("  assign cv0 = ($unsigned(d) + $unsigned(8'd1));\n"),
        "next-state body not ANF'd: {s}"
    );
    assert!(
        s.contains("    q <= (!rst_n ? 8'd0 : cv0);\n"),
        "reset ternary with the ActiveLow predicate missing: {s}"
    );
    assert!(!s.contains("if (!rst_n)"), "legacy reset branch leaked: {s}");
}

/// A reset-gated write whose value is NOT a closed literal cannot be a reset
/// value: the recognition rejects the module and the legacy printer keeps the
/// text verbatim (never a guessed reset, never a silent synchronous fold).
#[test]
fn seq_core_falls_back_for_a_non_literal_reset_value() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqAsyncRstNonLit (non-literal reset value -> legacy fallback) ===",
    );
    assert!(s.contains("module seqAsyncRstNonLit ("), "header missing: {s}");
    assert!(s.contains("if (!rst_n) begin"), "legacy reset branch missing: {s}");
    assert!(s.contains("      q <= d;\n"), "legacy reset value missing: {s}");
    assert!(!s.contains("assign cv"), "core temp leaked into fallback: {s}");
    assert!(!s.contains(" ? "), "canonical ternary leaked into fallback: {s}");
}

/// A partial reset write (q[3:0] <= 4'h0) is not a whole-register reset value:
/// rejected -> legacy fallback (the legacy printer keeps the bit write).
#[test]
fn seq_core_falls_back_for_a_partial_reset_value() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqAsyncRstPartial (reset branch is a partial write -> legacy fallback) ===",
    );
    assert!(s.contains("module seqAsyncRstPartial ("), "header missing: {s}");
    assert!(s.contains("      q[3:0] <= 4'd0;\n"), "legacy bit write missing: {s}");
    assert!(!s.contains("assign cv"), "core temp leaked into fallback: {s}");
}

/// Two reset branches for ONE register are two competing reset values: rejected
/// -> legacy fallback. (No always block may carry an unmodelled async reset.)
#[test]
fn seq_core_falls_back_for_two_reset_branches_on_one_register() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqAsyncRstTwo (two reset branches for one register -> legacy fallback) ===",
    );
    assert!(s.contains("module seqAsyncRstTwo ("), "header missing: {s}");
    assert!(s.contains("      q <= 8'd0;\n"), "legacy first reset missing: {s}");
    assert!(s.contains("      q <= 8'd1;\n"), "legacy second reset missing: {s}");
    assert!(!s.contains("assign cv"), "core temp leaked into fallback: {s}");
}

/// A SYNCHRONOUS reset (plain rst input, clocked always) must keep its
/// synchronous behaviour: the recognition only fires for an enable that is
/// EXACTLY the domain reset predicate, and this module's domain has no computed
/// reset port at all. The core prints always @(posedge clk) with the reset
/// folded as ordinary muxes - no async reset edge, no reset ternary.
#[test]
fn seq_core_keeps_a_synchronous_reset_synchronous() {
    let out = output();
    let s = section(
        &out,
        "=== seq-core: seqSyncRstPlain (synchronous reset stays a synchronous always) ===",
    );
    assert!(s.contains("module seqSyncRstPlain ("), "header missing: {s}");
    assert!(
        s.contains("  always @(posedge clk) begin\n"),
        "synchronous always header missing: {s}"
    );
    assert!(!s.contains("negedge"), "synchronous reset grew an async edge: {s}");
    assert!(!s.contains("or posedge"), "synchronous reset grew a reset edge: {s}");
    // The reset selector (a ternary INSIDE the always block) is what a SeqReset
    // prints; a synchronous reset must stay a plain next-state assignment over
    // combinational muxes.
    assert!(s.contains("    q <= cv2;\n"), "plain next-state assignment missing: {s}");
    assert!(!s.contains("    q <= ("), "reset ternary appeared inside the always block: {s}");
    assert!(s.contains("  assign cv1 = (rst ? 8'd0 : q);\n"), "rst mux missing: {s}");
}
