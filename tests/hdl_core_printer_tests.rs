//! Core-first Verilog printer (slice 1) regression:
//! `examples/hdl_core_printer.typort` must print lowering-able combinational
//! modules through the ANF typed-core path and fall back to the legacy text
//! for sequential ones.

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

const SRC: &str = include_str!("../examples/hdl_core_printer.typort");

#[test]
fn core_printer_emits_anf_for_combinational_modules() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    // Slice-1 ANF shape: every compound node gets its own same-width temp wire,
    // and the temporary names only exist on the core path.
    assert!(out.contains("wire cv0;"), "ANF temp declaration missing: {out}");
    assert!(
        out.contains("assign cv0 = ($unsigned(a) < $unsigned(b));"),
        "unsigned comparison temp missing: {out}"
    );
    assert!(
        out.contains("assign cv2 = ($unsigned(a) + $unsigned(b));"),
        "add temp missing: {out}"
    );
    assert!(out.contains("assign cv3 = (sel ? cv2 : a);"), "mux temp missing: {out}");
    // Slice/concat/resize: concat keeps both operand temps, resize of an
    // equal-width operand is an explicit low-part select (never a bare wire).
    assert!(out.contains("assign cv4 = {cv2, cv3};"), "concat temp missing: {out}");
    assert!(out.contains("assign cv5 = (cv4[7:0]);"), "resize select missing: {out}");
    // Sized literals: no unsized decimal is emitted on the core path.
    assert!(out.contains("$unsigned(4'd5)"), "sized literal missing: {out}");
}

#[test]
fn core_printer_handles_signed_arith_compare_and_sign_extension() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    // SInt wires are declared signed, so `+`/`<` come out signed with no casts.
    assert!(out.contains("wire signed [3:0] cv2;"), "signed temp decl missing: {out}");
    assert!(out.contains("assign cv2 = (sa + sb);"), "signed add missing: {out}");
    assert!(out.contains("assign cv1 = (sa < sb);"), "signed compare missing: {out}");
    // SInt.resize[8] from SInt[4] is a sign extension, printed as a replication
    // of the sign bit (never a bare re-assignment).
    assert!(out.contains("assign cv0 = {{4{sa[3]}, sa}};"), "sign extension missing: {out}");
}

#[test]
fn core_printer_emits_hierarchy_with_child_module() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    // The child is printed through the core path too (it has the ANF temps),
    // and the parent drives the child output into a `<inst>_<port>` net.
    assert!(out.contains("assign cv1 = (en ? cv0 : a);"), "child mux temp missing: {out}");
    assert!(out.contains("wire [3:0] u_sum;"), "instance output net missing: {out}");
    assert!(out.contains("cvChild u (.sum(u_sum), .en(en), .b(b), .a(a));"), "instance line missing: {out}");
    assert!(out.contains("assign y = u_sum;"), "instance readback missing: {out}");
}

#[test]
fn core_printer_renders_expression_instance_inputs_through_parent_anf() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    let section = out
        .split("=== core printer: cvTopExpr (expression-valued instance inputs) ===")
        .nth(1)
        .expect("expression-instance section missing")
        .split("=== core printer:")
        .next()
        .unwrap();
    // The parent's own def temp (cv0) is followed by one ANF temp per
    // expression-valued input; the counter keeps climbing (cv1..cv3).
    assert!(section.contains("assign cv0 = (sel && flag);"), "parent def temp missing: {section}");
    assert!(section.contains("assign t = cv0;"), "parent def target missing: {section}");
    assert!(section.contains("assign cv1 = (t ^ sel);"), "xor temp missing: {section}");
    assert!(section.contains("assign cv2 = (sel ? a : b);"), "mux temp missing: {section}");
    assert!(
        section.contains("assign cv3 = ($unsigned(a) + $unsigned(b));"),
        "add temp missing: {section}"
    );
    // The instance takes the rendered temp wires, not the raw expressions.
    let call = "cvChild u (.sum(u_sum), .en(cv1), .b(cv2), .a(cv3));";
    assert!(section.contains(call), "instance line missing: {section}");
    // Each input temp is introduced before the instance line that consumes it.
    let add_at = section.find("assign cv3 = ($unsigned(a) + $unsigned(b));").unwrap();
    let call_at = section.find(call).unwrap();
    assert!(add_at < call_at, "temp must be declared before its use: {section}");
    assert!(section.contains("assign y = u_sum;"), "instance readback missing: {section}");
    // The whole design went through the core path (no legacy fallback).
    assert!(section.contains("module cvTopExpr ("), "core module header missing: {section}");
}

#[test]
fn core_printer_threads_the_temp_counter_across_instances() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    let section = out
        .split("=== core printer: cvTop2Expr (temp counter threaded across instances) ===")
        .nth(1)
        .expect("two-expression-instances section missing")
        .split("=== core printer:")
        .next()
        .unwrap();
    let parent = section
        .split("module cvTop2Expr (")
        .nth(1)
        .expect("cvTop2Expr module body missing");
    // Two instances whose inputs are expressions: the second instance's temp is
    // cv1, not a second cv0 (reusing it would silently short the two sums).
    assert!(parent.contains("assign cv0 = ($unsigned(a) + $unsigned(b));"), "first sum missing: {parent}");
    assert!(parent.contains("assign cv1 = ($unsigned(b) + $unsigned(a));"), "second sum missing: {parent}");
    assert!(parent.contains("cvChild p (.sum(p_sum), .en(1'b1), .b(a), .a(cv0));"), "first instance line missing: {parent}");
    assert!(parent.contains("cvChild q (.sum(q_sum), .en(1'b0), .b(b), .a(cv1));"), "second instance line missing: {parent}");
    // Exactly one declaration per temp name in the parent module.
    assert_eq!(parent.matches("wire [3:0] cv0;").count(), 1, "duplicate cv0 declaration: {parent}");
    assert_eq!(parent.matches("wire [3:0] cv1;").count(), 1, "duplicate cv1 declaration: {parent}");
}

#[test]
fn core_printer_guards_division_against_a_zero_divisor() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    // The core defines division by zero as 0 while Verilog yields x, so every
    // division is predicated on a nonzero divisor (unsigned and signed forms).
    assert!(
        out.contains("assign cv1 = (($unsigned(b) == 4'd0) ? 4'd0 : ($unsigned(a) / $unsigned(b)));"),
        "unsigned division guard missing: {out}"
    );
    assert!(
        out.contains("assign cv0 = (($unsigned(b) == 4'd0) ? 4'd0 : ($unsigned(a) % $unsigned(b)));"),
        "unsigned remainder guard missing: {out}"
    );
    assert!(
        out.contains("assign cv1 = ((sb == 4'd0) ? 4'd0 : (sa / sb));"),
        "signed division guard missing: {out}"
    );
    assert!(
        out.contains("assign cv0 = ((sb == 4'd0) ? 4'd0 : (sa % sb));"),
        "signed remainder guard missing: {out}"
    );
}

#[test]
fn core_printer_emits_reductions_with_explicit_width() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    let section = out
        .split("=== core printer: cvRed8 (reductions) ===")
        .nth(1)
        .expect("reduction section missing");
    // Every reduction is a typed eRed node: its operand is sealed into an
    // explicitly-widthed ANF temp, and the reduction lands in its own 1-bit temp.
    // Bits / UInt reduce their raw hBits carrier directly.
    assert!(section.contains("assign cv2 = (&b);"), "UInt andR temp missing: {section}");
    assert!(section.contains("assign cv3 = (^a);"), "Bits xorR temp missing: {section}");
    assert!(section.contains("assign cv4 = (|b);"), "UInt orR temp missing: {section}");
    assert!(section.contains("assign cv5 = (&a);"), "Bits andR temp missing: {section}");
    // The SInt reduction reduces the bit pattern: $unsigned(c) is sealed first,
    // then the parity reduction runs over that explicit-width atom.
    assert!(section.contains("assign cv0 = $unsigned(c);"), "SInt bit view missing: {section}");
    assert!(section.contains("assign cv1 = (^cv0);"), "SInt xorR temp missing: {section}");
    // hBool results are declared as 1-bit wires, never width-carrying ones.
    assert!(section.contains("wire cv1;"), "1-bit reduction result not declared as Bool: {section}");
    // The outputs read the reduction temps: the core path, not the legacy
    // `assign allOnes = &a;` fallback text.
    assert!(section.contains("assign allOnes = cv5;"), "andR result wiring missing: {section}");
    assert!(section.contains("assign sParity = cv1;"), "xorR result wiring missing: {section}");
    assert!(!section.contains("assign allOnes = &a;"), "reduction fell back to legacy: {section}");
}

#[test]
fn core_printer_emits_three_levels_and_dedupes_a_repeated_child() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    // cvTop3 -> cvMid -> cvLeaf, plus a second cvLeaf instance in the top. The
    // module text must appear once per NAME, with one instance line per use.
    let section = out
        .split("=== core printer: cvTop3 (three levels, deduped child) ===")
        .nth(1)
        .expect("three-level section missing");
    let leaf_defs = section.matches("module cvLeaf (").count();
    assert_eq!(leaf_defs, 1, "cvLeaf must be printed exactly once: {section}");
    assert_eq!(section.matches("module cvMid (").count(), 1, "{section}");
    assert_eq!(section.matches("cvLeaf l2 (.o(l2_o), .a(a));").count(), 1, "{section}");
    assert_eq!(section.matches("cvMid m1 (.o(m1_o), .a(a));").count(), 1, "{section}");
    assert!(section.contains("wire [3:0] m1_o;"), "top-level instance net missing: {section}");
}

#[test]
fn core_printer_falls_back_when_one_name_has_two_parameterizations() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    // cvParamAdd[8] and cvParamAdd[16] share a module name but bake different
    // port widths: printing the first definition for both would be silently
    // wrong, so the whole design falls back to the legacy text.
    let section = out
        .split("=== core printer: cvParamTop (same name, two widths -> legacy fallback) ===")
        .nth(1)
        .expect("parameterization section missing")
        .split("=== core printer:")
        .next()
        .unwrap();
    assert!(
        section.contains("cvParamAdd u8 (.a(a8), .b(b8), .o(o8));"),
        "legacy instance line missing: {section}"
    );
    assert!(
        !section.contains("cv0"),
        "core temps leaked into the fallback section: {section}"
    );
}

#[test]
fn core_printer_falls_back_to_legacy_for_sequential_modules() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    assert!(
        out.contains("always @(posedge clk) begin\n    q <= d;\n  end"),
        "reg module must keep the legacy clocked text: {out}"
    );
    // The fallback text has no ANF temporaries of its own. Bound the section at
    // the next title: later sections legitimately contain core temps.
    let fallback = out
        .split("=== core printer: cvReg4 (legacy fallback) ===")
        .nth(1)
        .expect("reg section missing")
        .split("=== core printer:")
        .next()
        .expect("reg section boundary missing");
    assert!(!fallback.contains("cv0"), "fallback leaked core temps: {fallback}");
}

/// A declaration-only inout port lowers through the core: the comb core accepts
/// it (no def required), the port header prints `inout wire`, and reads stay
/// ordinary `eVar` atoms.
#[test]
fn core_printer_lowers_a_declaration_only_inout_module() {
    let src = r#"
module cvInOutProbe {
    input a = UInt[8]
    inout io = UInt[8]
    inout bi = Bool
    inout si = SInt[8]
    output y = UInt[8]
    output fb = Bool
    output sy = SInt[8]
    y := io
    fb := bi
    sy := si
}
def boolToStrInout(b: Boolean): String = match b {
    case true => "1"
    case false => "0"
}
def lowerOkInout(t: ModuleTree): Boolean = match lowerCombCore (headModuleDef t.data) {
    case None => false
    case Some(_) => true
}
println("INOUT_LOWER|")
println(boolToStrInout(lowerOkInout(cvInOutProbe.create.tree)))
println("INOUT_TEXT|")
println(moduleTreeVLFromCore(cvInOutProbe.create.tree))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
        .expect("declaration-only inout probe must elaborate");
    let flag = out
        .split("INOUT_LOWER|")
        .nth(1)
        .expect("lowering flag missing")
        .trim_start()
        .lines()
        .next()
        .unwrap_or("")
        .trim();
    assert_eq!(flag, "1", "declaration-only inout must lower through the comb core: {out}");
    let text = out.split("INOUT_TEXT|").nth(1).expect("printed text missing");
    assert!(text.contains("module cvInOutProbe ("), "core module header missing: {text}");
    assert!(text.contains("  inout wire [7:0] io,"), "UInt inout port text missing: {text}");
    assert!(text.contains("  inout wire bi,"), "Bool inout port text missing: {text}");
    assert!(text.contains("  inout wire signed [7:0] si,"), "SInt inout port text missing: {text}");
    // An inout is a port, never an internal wire declaration.
    assert!(!text.contains("wire [7:0] io;"), "inout leaked into an internal wire decl: {text}");
    assert!(!text.contains("wire bi;"), "Bool inout leaked into an internal wire decl: {text}");
    // Reads are plain atoms, so each output equation is a single assign.
    assert!(text.contains("assign y = io;"), "inout read missing: {text}");
    assert!(text.contains("assign fb = bi;"), "Bool inout read missing: {text}");
    assert!(text.contains("assign sy = si;"), "SInt inout read missing: {text}");
}

/// Driving an inout from inside the module stays outside the core slice: the
/// builder must flip supported=false (lowerCombCore None) and the printer falls
/// back to the legacy text instead of emitting a guessed continuous assign.
#[test]
fn core_printer_falls_back_when_the_module_drives_its_inout() {
    let src = r#"
module cvInOutDriveProbe {
    input a = UInt[8]
    inout io = UInt[8]
    output y = UInt[8]
    io := a
    y := io
}
def boolToStrInoutDrive(b: Boolean): String = match b {
    case true => "1"
    case false => "0"
}
def lowerOkInoutDrive(t: ModuleTree): Boolean = match lowerCombCore (headModuleDef t.data) {
    case None => false
    case Some(_) => true
}
println("INOUT_DRIVE_LOWER|")
println(boolToStrInoutDrive(lowerOkInoutDrive(cvInOutDriveProbe.create.tree)))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
        .expect("inout-drive probe must elaborate");
    let flag = out
        .split("INOUT_DRIVE_LOWER|")
        .nth(1)
        .expect("lowering flag missing")
        .trim_start()
        .lines()
        .next()
        .unwrap_or("")
        .trim();
    assert_eq!(flag, "0", "an inout drive must keep supported=false (fallback): {out}");
}

/// The example file itself must print its declaration-only inout module through
/// the core path: the section carries the `inout wire` port header and the
/// plain-atom assign statements.
#[test]
fn core_printer_example_prints_declaration_only_inout_ports() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    let section = out
        .split("=== core printer: cvInOut8 (declaration-only inout ports) ===")
        .nth(1)
        .expect("cvInOut8 section missing")
        .split("=== core printer:")
        .next()
        .unwrap();
    assert!(section.contains("module cvInOut8 ("), "core module header missing: {section}");
    // io is the last port of this module (no trailing comma).
    assert!(section.contains("  inout wire [7:0] io\n"), "UInt inout port text missing: {section}");
    assert!(section.contains("  inout wire bi,"), "Bool inout port text missing: {section}");
    assert!(section.contains("  inout wire signed [7:0] si,"), "SInt inout port text missing: {section}");
    assert!(!section.contains("wire [7:0] io;"), "inout leaked into an internal wire decl: {section}");
    assert!(section.contains("assign y = io;"), "inout read missing: {section}");
    assert!(section.contains("assign fb = bi;"), "Bool inout read missing: {section}");
    assert!(section.contains("assign sy = si;"), "SInt inout read missing: {section}");
}

#[test]
fn core_printer_example_has_no_errors_on_l13a() {
    fn backend() -> Arc<Backend<CapturingClient>> {
                Backend::new_with_engine(CapturingClient::default(), Engine::L13a)
    }
    let b = backend();
    b.load_prelude();
    let uri = Url::parse("file:///hdl_core_printer.typort").unwrap();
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

/// Bundle bulk assignment (`master := slave` / `slave := master`) had a core-gate
/// blocker that is NOT semantic: the Bundle factory records a plain wire for every
/// field (`X.create`) and then rebuilds the same-named fields as directed ports
/// (`asMaster` / `asSlave`). The legacy Verilog emitter keeps only the PORT
/// (collectPortNames / wiresVL drop the shadowed wire lines); the typed core must
/// adopt that same precedence in its declaration funnel (coreAddSig), or the stale
/// dInternal wire entry leaves the port with no def and coreSigsWellFormed rejects
/// the module (`core == legacy` fallback, exactly what 10-bundle.typort hit).
/// This test pins the core-printed text, whose port order is the core printer's
/// reversed declaration order - text the legacy printer cannot produce.
#[test]
fn core_printer_prints_bundle_bulk_assignment_with_port_shadowing() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    let section = out
        .split("=== core printer: cvBundle (Bundle bulk assignment -> core path, 0 temps) ===")
        .nth(1)
        .expect("cvBundle section missing")
        .split("=== core printer:")
        .next()
        .unwrap();
    let expected = "\
module cvBundle (
  output wire slave_ready,
  input wire slave_valid,
  input wire [7:0] slave_addr,
  input wire master_ready,
  output wire master_valid,
  output wire [7:0] master_addr
);
  assign slave_ready = master_ready;
  assign master_valid = slave_valid;
  assign master_addr = slave_addr;
endmodule";
    let got = section.trim();
    assert_eq!(got, expected, "bundle bulk assignment core text changed: {section}");
    // Every leaf is a bare wire copy: zero ANF temporaries, and no stale internal
    // wire declarations (the shadowed `X.create` wires must not leak into the body).
    assert!(!section.contains("cv0"), "unexpected ANF temp on a copy-only bundle: {section}");
    assert!(!section.contains("wire [7:0] master_addr;"), "shadowed wire leaked: {section}");
    assert!(!section.contains("wire [7:0] slave_addr;"), "shadowed wire leaked: {section}");
    assert!(!section.contains("wire master_ready;"), "shadowed wire leaked: {section}");
}

/// The same port-shadowing rule under recursion: a nested Bundle flattens to
/// `<bundle>_<path>` leaf ports, each rebuilt as a directed port after its plain
/// wire, and the bulk assignments drive exactly one side per leaf.
#[test]
fn core_printer_prints_a_nested_bundle_through_the_core() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    let section = out
        .split("=== core printer: cvBundleNested (nested Bundle -> core path) ===")
        .nth(1)
        .expect("cvBundleNested section missing")
        .split("=== core printer:")
        .next()
        .unwrap();
    let expected = "\
module cvBundleNested (
  output wire slave_ready,
  input wire slave_ch_last,
  input wire [3:0] slave_ch_data,
  input wire master_ready,
  output wire master_ch_last,
  output wire [3:0] master_ch_data
);
  assign slave_ready = master_ready;
  assign master_ch_last = slave_ch_last;
  assign master_ch_data = slave_ch_data;
endmodule";
    assert_eq!(section.trim(), expected, "nested bundle core text changed: {section}");
}

/// The positive half of the shadowing rule (a same-named port declaration
/// supersedes the earlier wire declaration) must NOT be confused with a genuinely
/// contradictory declaration: two PORT declarations of one name with different
/// directions stay outside the slice (the legacy emitter would print two
/// contradictory lines), so lowering must return None instead of guessing one.
#[test]
fn core_printer_rejects_conflicting_port_directions_for_one_name() {
    let src = r#"
module cvPortShadowProbe {
    input a = UInt[8]
    output y = UInt[8]
    let d = newUIntNamed("dup", 8)
    let p = out_u(d)
    p := a
    y := a
}
module cvPortConflictProbe {
    input a = UInt[8]
    output y = UInt[8]
    let d = newUIntNamed("dup", 8)
    let _ = out_u(d)
    let _ = in_u(d)
    y := a
}
def boolToStrShadow(b: Boolean): String = match b {
    case true => "1"
    case false => "0"
}
def lowerOkShadow(t: ModuleTree): Boolean = match lowerCombCore (headModuleDef t.data) {
    case None => false
    case Some(_) => true
}
println("SHADOW_LOWER|")
println(boolToStrShadow(lowerOkShadow(cvPortShadowProbe.create.tree)))
println("CONFLICT_LOWER|")
println(boolToStrShadow(lowerOkShadow(cvPortConflictProbe.create.tree)))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
        .expect("port shadow / conflict probes must elaborate");
    let shadow = out
        .split("SHADOW_LOWER|")
        .nth(1)
        .expect("shadow flag missing")
        .trim_start()
        .lines()
        .next()
        .unwrap_or("")
        .trim();
    assert_eq!(shadow, "1", "port-after-wire must lower (port wins): {out}");
    let conflict = out
        .split("CONFLICT_LOWER|")
        .nth(1)
        .expect("conflict flag missing")
        .trim_start()
        .lines()
        .next()
        .unwrap_or("")
        .trim();
    assert_eq!(conflict, "0", "conflicting port directions must stay a fallback: {out}");
}

/// `examples/hdl_core_printer.typort` prints the same datapath text for a
/// sequential module with simulation assertions as for its assert-free twin:
/// the seq reader DROPS `assert` statements (verification-only, legacy keeps
/// them inside `// synthesis translate_off`), so the module text must carry NO
/// assert artefact of any kind.
#[test]
fn core_printer_drops_assertions_from_the_seq_datapath() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    let s = section(&out, "=== core printer: cvAssertSeq (asserts dropped from the synthesized datapath) ===");
    let twin = section(&out, "=== core printer: cvAssertSeqTwin (same datapath, no assertions) ===");
    assert!(s.contains("module cvAssertSeq ("), "core module header missing: {s}");
    assert!(s.contains("  input wire en,"), "enable port missing: {s}");
    assert!(s.contains("  output reg [7:0] count,"), "reg port missing: {s}");
    assert!(s.contains("  input wire clk,"), "clock port missing: {s}");
    assert!(s.contains("  input wire reset\n);"), "reset port missing: {s}");
    assert!(s.contains("  assign cv0 = ($unsigned(count) + $unsigned(8'd1));"), "add ANF temp missing: {s}");
    assert!(s.contains("  assign cv1 = (en ? cv0 : count);"), "hold mux missing: {s}");
    assert!(s.contains("    count <= (reset ? 8'd0 : cv1);\n"), "next-state equation missing: {s}");
    assert_eq!(s.matches("count <=").count(), 1, "one assignment per register: {s}");
    // No assertion artefact may survive: not the translate_off wrapper, not a
    // $display line, not the TYPORT_ASSERT_ marker, not the word `assert'.
    assert!(!s.contains("translate_off"), "assertion block leaked: {s}");
    assert!(!s.contains("$display"), "assertion display leaked: {s}");
    assert!(!s.contains("TYPORT_ASSERT_"), "assertion marker leaked: {s}");
    assert!(!s.contains("$finish"), "fatal-assert artefact leaked: {s}");
    // The dropped statements left the datapath untouched: the two module texts
    // are byte-identical after normalizing the module name.
    assert_eq!(
        s.trim().replacen("module cvAssertSeq (", "module cvAssertSeqTwin (", 1),
        twin.trim(),
        "assert-free twin datapath differs: {out}"
    );
}

/// `assertCd` targets an EXTRA clock domain; the legacy printer synthesizes its
/// clock (and reset) port. Dropping the assertion from the core datapath must
/// not leave the extra-domain clock port behind: the core text equals the twin's.
#[test]
fn core_printer_drops_assert_cd_without_adding_its_clock_port() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    let s = section(&out, "=== core printer: cvAssertSeqCd (assertCd dropped, cd clock port gone) ===");
    let twin = section(&out, "=== core printer: cvAssertSeqTwin (same datapath, no assertions) ===");
    assert!(s.contains("module cvAssertSeqCd ("), "core module header missing: {s}");
    assert!(!s.contains("clk2"), "extra-domain clock port leaked: {s}");
    assert!(!s.contains("reset2"), "extra-domain reset port leaked: {s}");
    assert!(
        !s.contains("translate_off") && !s.contains("$display") && !s.contains("TYPORT_ASSERT_"),
        "assertion artefact leaked: {s}"
    );
    assert_eq!(
        s.trim().replacen("module cvAssertSeqCd (", "module cvAssertSeqTwin (", 1),
        twin.trim(),
        "assert-cd module datapath differs from the twin: {out}"
    );
}

/// The three assertion statement shapes (`assertExpr`, the when-wrapped
/// `when(cond, assertExpr, None)`, and `assertExprCd`) must each lower through
/// the seq reader (they used to make the whole module fall back). A comb when
/// (body is an `assign`, NOT an assertion) must keep falling back: the drop
/// predicate is exactly the assertion forms, never any `when` node.
#[test]
fn core_printer_accepts_the_three_assert_shapes_and_only_those() {
    let src = r#"
module cvAssertTopProbe {
    input en = Bool
    output reg count = UInt[8] init 0
    when en { count := count + 1 }
    assert(count < 100, "top")
}
module cvAssertWhenProbe {
    input en = Bool
    output reg count = UInt[8] init 0
    when en { count := count + 1 }
    when (count >= 50) { assert(count < 100, "when") }
}
module cvAssertCdProbe {
    input en = Bool
    output reg count = UInt[8] init 0
    when en { count := count + 1 }
    assertCd(count < 100, "cd", ClockDomain.mk "clk2" "reset2" Async RisingEdge ActiveHigh)
}
module cvCombWhenProbe {
    input sel = Bool
    input a = UInt[8]
    output y = UInt[8]
    output reg count = UInt[8] init 0
    when sel { y := a }
    when sel { count := count + 1 }
    when (count >= 50) { assert(count < 100, "when") }
}
def cvAssertB2s(b: Boolean): String = match b {
    case true => "1"
    case false => "0"
}
def cvAssertComb(t: ModuleTree): Boolean = match lowerCombCore (headModuleDef t.data) {
    case None => false
    case Some(_) => true
}
def cvAssertSeq(t: ModuleTree): Boolean = match lowerSeqCore (headModuleDef t.data) {
    case None => false
    case Some(_) => true
}
println("SHAPES|")
println(cvAssertB2s(cvAssertSeq(cvAssertTopProbe.create.tree)))
println(cvAssertB2s(cvAssertSeq(cvAssertWhenProbe.create.tree)))
println(cvAssertB2s(cvAssertSeq(cvAssertCdProbe.create.tree)))
println(cvAssertB2s(cvAssertSeq(cvCombWhenProbe.create.tree)))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
        .expect("assert-shape probe must elaborate");
    let flags: Vec<&str> = out
        .split("SHAPES|")
        .nth(1)
        .expect("shape flags missing")
        .trim()
        .lines()
        .collect();
    assert_eq!(flags.first().copied(), Some("1"), "assertExpr must lower: {out}");
    assert_eq!(flags.get(1).copied(), Some("1"), "when-wrapped assert must lower: {out}");
    assert_eq!(flags.get(2).copied(), Some("1"), "assertExprCd must lower: {out}");
    assert_eq!(
        flags.get(3).copied(),
        Some("0"),
        "a comb when (non-assert body) must STILL fall back: {out}"
    );
}

/// A module whose ONLY content is an assertion has no datapath to print: it must
/// NOT be silently rendered as an empty module. Both core printers fall back to
/// the legacy text (verbatim), so the assertion block and its synthesized clock
/// port survive.
#[test]
fn core_printer_falls_back_for_an_assert_only_module() {
    let src = r#"
module cvAssertOnlyProbe {
    input a = Bool
    assertInfo(a, "a is high")
}
def cvAssertOnlyB2s(b: Boolean): String = match b {
    case true => "1"
    case false => "0"
}
def cvAssertOnlyComb(t: ModuleTree): Boolean = match lowerCombCore (headModuleDef t.data) {
    case None => false
    case Some(_) => true
}
def cvAssertOnlySeq(t: ModuleTree): Boolean = match lowerSeqCore (headModuleDef t.data) {
    case None => false
    case Some(_) => true
}
println("ONLY_FLAGS|")
println(cvAssertOnlyB2s(cvAssertOnlyComb(cvAssertOnlyProbe.create.tree)))
println(cvAssertOnlyB2s(cvAssertOnlySeq(cvAssertOnlyProbe.create.tree)))
println("ONLY_LEGACY|")
println(moduleTreeVL(cvAssertOnlyProbe.create.tree))
println("ONLY_CORE|")
println(moduleTreeVLFromCore(cvAssertOnlyProbe.create.tree))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
        .expect("assert-only probe must elaborate");
    let flags = out
        .split("ONLY_FLAGS|")
        .nth(1)
        .expect("assert-only flags missing")
        .trim_start();
    assert!(
        flags.lines().next().map(|l| l.trim()) == Some("0"),
        "comb core must not claim it: {out}"
    );
    assert!(
        flags.lines().nth(1).map(|l| l.trim()) == Some("0"),
        "seq core must not claim it: {out}"
    );
    let legacy = out
        .split("ONLY_LEGACY|")
        .nth(1)
        .expect("legacy text missing")
        .split("ONLY_CORE|")
        .next()
        .expect("legacy/core boundary missing");
    let core = out.split("ONLY_CORE|").nth(1).expect("core text missing");
    // Fallback contract: the core printer returns the legacy text verbatim.
    assert_eq!(core.trim(), legacy.trim(), "assert-only module is not a verbatim fallback: {out}");
    assert!(core.contains("module cvAssertOnlyProbe ("), "module header missing: {core}");
    assert!(core.contains("// synthesis translate_off"), "assertion block dropped: {core}");
    assert!(
        core.contains("$display(\"TYPORT_ASSERT_INFO %0t %m: a is high\", $time);"),
        "assertion body missing: {core}"
    );
    assert!(core.contains("input wire clk\n);"), "synthesized clock port missing: {core}");
}

/// Text of one `=== core printer: ... ===` section, up to the next section title.
fn section<'a>(out: &'a str, title: &'a str) -> &'a str {
    out.split(title)
        .nth(1)
        .unwrap_or_else(|| panic!("section {title:?} missing from output:\n{out}"))
        .split("=== core printer:")
        .next()
        .unwrap()
}

/* ====================================================================
 * Quick-win gap (a): 22-widthadapter — the vec-index mux condition.
 *
 * `vecAtUIntHelp` used to build the LEGACY comparison node
 * `binary(idx.zz_expr, "==", literal(depth))`, which `toCoreBool` rejects
 * (no legacy-operator arm), so the whole mux tree fell back to the legacy
 * printer. The helper now emits the typed `UInt === Nat` comparator (the
 * same `tcoreCmp[hBits iw] eEq` node every other hdl-ops comparison uses),
 * and the comb core lowers all four levels of the tree.
 * ==================================================================== */
#[test]
fn core_printer_prints_a_vec_index_mux_tree_with_a_typed_condition() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    let s = section(&out, "=== core printer: cvVecIndex (Vec hardware index -> typed mux condition) ===");
    // Exact core text: a typed compare per index (sized 2-bit literals) and one
    // mux temp per level, innermost (index 3) first. The legacy printer cannot
    // produce this text (it would inline `(sel == 0) ? ... ` as one nested assign
    // with unsized decimal literals), so this pins BOTH the lowering and the
    // typed-`===` producer-side fix.
    let expected = r#"module cvVecIndex (
  output wire [7:0] out,
  input wire [1:0] sel,
  input wire [7:0] a3,
  input wire [7:0] a2,
  input wire [7:0] a1,
  input wire [7:0] a0
);
  wire [7:0] picked;
  assign out = picked;
  wire cv0;
  assign cv0 = ($unsigned(sel) == $unsigned(2'd0));
  wire cv1;
  assign cv1 = ($unsigned(sel) == $unsigned(2'd1));
  wire cv2;
  assign cv2 = ($unsigned(sel) == $unsigned(2'd2));
  wire cv3;
  assign cv3 = ($unsigned(sel) == $unsigned(2'd3));
  wire [7:0] cv4;
  assign cv4 = (cv3 ? a3 : 8'd0);
  wire [7:0] cv5;
  assign cv5 = (cv2 ? a2 : cv4);
  wire [7:0] cv6;
  assign cv6 = (cv1 ? a1 : cv5);
  wire [7:0] cv7;
  assign cv7 = (cv0 ? a0 : cv6);
  assign picked = cv7;
endmodule"#;
    assert_eq!(s.trim(), expected, "vec-index core text changed: {s}");
    // The four compare literals were grounded at elaboration (`2'd0`..`2'd3`);
    // an unsized decimal would mean the natToBits grounding regressed.
    assert_eq!(s.matches("$unsigned(2'd").count(), 4, "sized compare literals missing: {s}");
}

/* ====================================================================
 * Quick-win gap (b): 19-stream — legacy Bool trees + Bool<->Bits[1].
 *
 * `streamM2sPipeUInt` / `streamS2mPipeUInt` build legacy Bool operator
 * trees (`outReady || !rValid`), and a Bool port is written into the 1-bit
 * Bool register (`p1_valid <= push_valid`). Both were rejected by the typed
 * converter (`toCoreBool` had no legacy operator arms; `toCore[hBits 1]` had
 * no Bool-leaf lift), so the module fell back. Now `toCoreBool` bridges the
 * whitelisted operators to the existing eOr/eAnd/eXor/eEq/eNeq/eNot nodes
 * and `toCoreBits[1]` lifts a Bool leaf through `eWord1`.
 * ==================================================================== */
#[test]
fn core_printer_prints_a_stream_pipe_through_the_seq_core() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    let s = section(&out, "=== core printer: cvStreamPipe (Stream pipe -> seq core; legacy Bool ops + Bool->Bits[1]) ===");
    // Exact seq-core text. The inner `wise` wires are the legacy Bool operator
    // trees (eNot / eOr temp per node), `cv5 = (push_valid)` is the eWord1
    // Bool->Bits[1] lift, and the four registers are printed with their reset
    // selectors (init-less registers hold through reset).
    let expected = r#"module cvStreamPipe (
  output wire [7:0] outData,
  output wire outValid,
  input wire p2_ready,
  input wire [7:0] push_data,
  output wire push_ready,
  input wire push_valid,
  input wire clk,
  input wire reset
);
  wire p1_ready;
  reg [0:0] p1_valid;
  reg [7:0] p1_data;
  reg [0:0] p2_validN;
  reg [7:0] p2_data;
  wire [7:0] cv0;
  assign cv0 = (p2_validN ? p1_data : p2_data);
  assign outData = cv0;
  wire cv1;
  assign cv1 = (!p2_validN);
  wire cv2;
  assign cv2 = (p1_valid || cv1);
  assign outValid = cv2;
  assign p1_ready = p2_validN;
  wire cv3;
  assign cv3 = (!p1_valid);
  wire cv4;
  assign cv4 = (p1_ready || cv3);
  assign push_ready = cv4;
  wire [0:0] cv5;
  assign cv5 = (push_valid);
  wire [0:0] cv6;
  assign cv6 = (push_ready ? cv5 : p1_valid);
  wire [7:0] cv7;
  assign cv7 = (push_ready ? push_data : p1_data);
  wire [0:0] cv8;
  assign cv8 = (p1_valid ? 1'd0 : p2_validN);
  wire [0:0] cv9;
  assign cv9 = (p2_ready ? 1'd1 : cv8);
  wire [7:0] cv10;
  assign cv10 = (p2_validN ? p1_data : p2_data);
  always @(posedge clk or posedge reset) begin
    p1_valid <= (reset ? 1'd0 : cv6);
    p1_data <= (reset ? p1_data : cv7);
    p2_validN <= (reset ? 1'd1 : cv9);
    p2_data <= (reset ? p2_data : cv10);
  end
endmodule"#;
    assert_eq!(s.trim(), expected, "stream pipe seq-core text changed: {s}");
    // The legacy Bool tree became typed nodes: `!` -> eNot, `||` -> eOr.
    assert!(s.contains("assign cv1 = (!p2_validN);"), "eNot bridge missing: {s}");
    assert!(s.contains("assign cv4 = (p1_ready || cv3);"), "eOr bridge missing: {s}");
    // The Bool->Bits[1] bridge is the `(push_valid)` lift into `cv5`.
    assert!(s.contains("assign cv5 = (push_valid);"), "eWord1 bridge missing: {s}");
}

/* ====================================================================
 * Converter boundaries: the legacy Bool operator whitelist and the
 * Bool->Bits[1] bridge are EXACT, measured on hand-built legacy Exprs.
 * ==================================================================== */
#[test]
fn core_bool_and_bits1_converters_are_exact() {
    let src = r#"def cwConvB2s(b: Boolean): String = match b {
    case true => "1"
    case false => "0"
}
def cwConvBool(e: Expr): Boolean = match toCoreBool e {
    case None => false
    case Some(_) => true
}
def cwConvBits1(e: Expr): Boolean = match toCore[hBits 1] e {
    case None => false
    case Some(_) => true
}
def cwConvBits2(e: Expr): Boolean = match toCore[hBits 2] e {
    case None => false
    case Some(_) => true
}
def cwConvRow(name: String, ok: Boolean): String = string_concat(name, string_concat("=", cwConvB2s(ok)))
println("CWCONV|")
println(cwConvRow("bool_or", cwConvBool(binary(createIn("a"), "||", createOut("b")))))
println(cwConvRow("bool_and", cwConvBool(binary(createIn("a"), "&&", createOut("b")))))
println(cwConvRow("bool_xor", cwConvBool(binary(createIn("a"), "^", createOut("b")))))
println(cwConvRow("bool_eq", cwConvBool(binary(createIn("a"), "==", createOut("b")))))
println(cwConvRow("bool_neq", cwConvBool(binary(createIn("a"), "!=", createOut("b")))))
println(cwConvRow("bool_not", cwConvBool(unary("!", createIn("a")))))
println(cwConvRow("bool_bitand_outside", cwConvBool(binary(createIn("a"), "&", createOut("b")))))
println(cwConvRow("bool_bitor_outside", cwConvBool(binary(createIn("a"), "|", createOut("b")))))
println(cwConvRow("bool_tilde_outside", cwConvBool(unary("~", createIn("a")))))
println(cwConvRow("bool_eq_nonbool_ops", cwConvBool(binary(createInWidth("x", 2), "==", literal(0)))))
println(cwConvRow("bits1_bool_leaf", cwConvBits1(createIn("a"))))
println(cwConvRow("bits1_bool_reg1", cwConvBits1(createRegWidthInit("r", 1, literal(0)))))
println(cwConvRow("bits2_bool_leaf", cwConvBits2(createIn("a"))))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
        .expect("converter micro-probe must elaborate");
    let rows = out
        .split("CWCONV|")
        .nth(1)
        .expect("CWCONV rows missing")
        .trim()
        .to_string();
    let expected = [
        "bool_or=1",
        "bool_and=1",
        "bool_xor=1",
        "bool_eq=1",
        "bool_neq=1",
        "bool_not=1",
        "bool_bitand_outside=0",
        "bool_bitor_outside=0",
        "bool_tilde_outside=0",
        "bool_eq_nonbool_ops=0",
        "bits1_bool_leaf=1",
        "bits1_bool_reg1=1",
        "bits2_bool_leaf=0",
    ]
    .join("\n");
    assert_eq!(rows, expected, "converter whitelist/bridge drifted: {out}");
}

/* ====================================================================
 * Negative pin: a Bool operator OUTSIDE the whitelist must still fall back.
 * ==================================================================== */
#[test]
fn core_printer_falls_back_for_a_bool_operator_outside_the_whitelist() {
    let src = r#"module cvBoolWhitelistProbe {
    input a = Bool
    input b = Bool
    output y = Bool
    output z = Bool
    y := Bool.mk(None, binary(a.zz_expr, "||", unary("!", b.zz_expr)))
    z := Bool.mk(None, binary(a.zz_expr, "&", b.zz_expr))
}
def cwFlagB2s(b: Boolean): String = match b {
    case true => "1"
    case false => "0"
}
def cwFlagComb(t: ModuleTree): Boolean = match lowerCombCore (headModuleDef t.data) {
    case None => false
    case Some(_) => true
}
println("CWNEGFLAGS|")
println(cwFlagB2s(cwFlagComb(cvBoolWhitelistProbe.create.tree)))
println("CWNEGLEGACY|")
println(moduleTreeVL(cvBoolWhitelistProbe.create.tree))
println("CWNEGCORE|")
println(moduleTreeVLFromCore(cvBoolWhitelistProbe.create.tree))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
        .expect("Bool-whitelist probe must elaborate");
    let flag = out
        .split("CWNEGFLAGS|")
        .nth(1)
        .expect("flag missing")
        .trim_start()
        .lines()
        .next()
        .unwrap_or("")
        .trim();
    assert_eq!(
        flag, "0",
        "an unwhitelisted `&` on Bools must keep the module a fallback: {out}"
    );
    let legacy = warning_free(out.split("CWNEGLEGACY|").nth(1).expect("legacy text missing").split("CWNEGCORE|").next().unwrap());
    let core = warning_free(out.split("CWNEGCORE|").nth(1).expect("core text missing"));
    // Fallback contract: the core printer returned the legacy text verbatim
    // (it never guesses a typed node for an unwhitelisted operator).
    assert_eq!(core.trim(), legacy.trim(), "unwhitelisted Bool op must fall back verbatim: {out}");
}

/// Strip the elaboration check warnings so two printed sections can be compared.
fn warning_free(s: &str) -> String {
    s.lines()
        .filter(|l| !l.starts_with("[hdl][warning]") && !l.starts_with("[typort][warning]"))
        .collect::<Vec<_>>()
        .join("\n")
}
