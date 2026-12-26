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
    // ---- Stage A memory twin (docs/hdl-core-memory-slice-design.md §5) ----
    // The 12a shape (memUInt(8, 64), clocked write, inline sync read) prints
    // through moduleTreeVLFromSeqCore with ZERO cv temporaries: the sync read
    // stays INSIDE the always body as a nonblocking pre-edge sample, the
    // declaration sits between the registers and the assigns, and the write
    // keeps its guard. Turning "the read is not hoisted" into a text pin.
    let mem = section(
        &out,
        "=== core printer: cvMem (12-memory memWriteRead -> seq core; inline sync read, 0 temps) ===",
    );
    let expected_mem = r#"module cvMem (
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
    assert_eq!(mem.trim(), expected_mem, "cvMem seq-core text changed: {mem}");
    // Traps T2/T4: no ANF temp, no continuous read assign - the nonblocking
    // array read must not leave the clock block.
    assert!(!mem.contains("cv0"), "a memory read created a cv ANF temp (trap T4): {mem}");
    assert!(
        !mem.lines().any(|l| l.trim_start().starts_with("wire ")),
        "a memory read must not declare an ANF wire (trap T4): {mem}"
    );
    assert!(!mem.contains("assign rd ="), "sync read printed as an async assign (trap T2): {mem}");
    assert!(mem.contains("  reg [7:0] myRam [0:63];\n"), "memory declaration shape changed: {mem}");
    // I7/T8: memUInt(8, 64) -> 64 words of 8 bits (arg 2 = words, arg 3 = width).
    assert!(!mem.contains("[0:7];"), "word/width arguments swapped (trap T8): {mem}");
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

/// The full prelude elaborates on a deep recursion stack; run the probe on a
/// 512 MiB thread (like `with_big_stack_legacy` in the L13 lib tests) so the
/// test does not depend on the ambient `RUST_MIN_STACK`.
fn with_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    match std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(f)
        .expect("spawn big-stack probe thread")
        .join()
    {
        Ok(v) => v,
        Err(e) => std::panic::resume_unwind(e),
    }
}
/* ====================================================================
 * Gap (c): 18-utils — the reverse / propagateOnes producers.
 *
 * `reverseBitsExpr` built a legacy `binary("##")` bit tree from `catBits` and
 * `propagateOnes` built `binary("|")` / `unary("!", literal(1))` trees from
 * `orFrom`; no `toCore*` converter has a `binary` / `bitsel` / `unary` arm, so
 * `r := reverse(a)` flipped the comb builder's sticky `supported=false` at its
 * FIRST assignment and the whole file fell back
 * (docs/hdl-core-fallback-blockers.md section 18). The helpers now emit the SAME
 * tree shape through the typed nodes (`eBitSel` / `eWord1` / `eUBin(ubOr)` /
 * `eConcat`) whenever the OPERAND converts (`toCoreBitsOp`), keeping the legacy
 * builders as the fallback. The OR node is the one-bit BITWISE node (not hBool
 * `eOr`) so the legacy (`moduleTreeVL`) TEXT stays byte-identical - see
 * `core_utils_producers_keep_the_legacy_printer_text_byte_identical`. The typed accumulator width is a plain VALUE parameter and
 * the next width is the definitional `1 + k` — exactly `eConcat`'s `l + r`
 * index — so the packed CoreBox HType is the exact declared width; the `k + 1`
 * spelling was measured to fail (`nat_add k 1` reduces to `succ k`, `1 + k`
 * does not).
 * ==================================================================== */
#[test]
fn core_printer_prints_utils_reverse_through_typed_producers() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    let s = section(&out, "=== core printer: cvUtilsRev (reverse -> typed eConcat/eBitSel/eWord1) ===");
    // Exact core text: `reverse` lowers through eBitSel -> eWord1 -> eConcat
    // (right-nested, so the shape is `{a[0], {a[1], ...}}` exactly like the
    // legacy catBits tree) for BOTH a Bits and a UInt operand. Every word lift
    // is an explicit `[0:0]` wire; the concatenation widths grow 1->2->3->4 by
    // construction (the definitional `1 + k` accumulator index).
    let expected = r#"module cvUtilsRev (
  output wire [3:0] ru,
  output wire [3:0] r,
  input wire [3:0] u,
  input wire [3:0] a
);
  wire cv0;
  assign cv0 = (u[0]);
  wire [0:0] cv1;
  assign cv1 = (cv0);
  wire cv2;
  assign cv2 = (u[1]);
  wire [0:0] cv3;
  assign cv3 = (cv2);
  wire cv4;
  assign cv4 = (u[2]);
  wire [0:0] cv5;
  assign cv5 = (cv4);
  wire cv6;
  assign cv6 = (u[3]);
  wire [0:0] cv7;
  assign cv7 = (cv6);
  wire [1:0] cv8;
  assign cv8 = {cv5, cv7};
  wire [2:0] cv9;
  assign cv9 = {cv3, cv8};
  wire [3:0] cv10;
  assign cv10 = {cv1, cv9};
  assign ru = cv10;
  wire cv11;
  assign cv11 = (a[0]);
  wire [0:0] cv12;
  assign cv12 = (cv11);
  wire cv13;
  assign cv13 = (a[1]);
  wire [0:0] cv14;
  assign cv14 = (cv13);
  wire cv15;
  assign cv15 = (a[2]);
  wire [0:0] cv16;
  assign cv16 = (cv15);
  wire cv17;
  assign cv17 = (a[3]);
  wire [0:0] cv18;
  assign cv18 = (cv17);
  wire [1:0] cv19;
  assign cv19 = {cv16, cv18};
  wire [2:0] cv20;
  assign cv20 = {cv14, cv19};
  wire [3:0] cv21;
  assign cv21 = {cv12, cv20};
  assign r = cv21;
endmodule

"#;
    assert_eq!(s.trim(), expected.trim(), "reverse core text changed: {s}");
    // The typed producer path was taken: the module is NOT the legacy fallback
    // (`assign r = {a[0], {a[1], ...` is what the legacy printer emits).
    assert!(!s.contains("assign r = {a[0]"), "reverse fell back to the legacy bit tree: {s}");
    // The `eWord1` lifts are their own 1-bit wires (never a bare bit select).
    assert!(s.contains("  wire [0:0] cv1;"), "eWord1 lift wire missing: {s}");
    assert!(s.contains("  assign cv1 = (cv0);"), "eWord1 lift missing: {s}");
}

#[test]
fn core_printer_prints_utils_propagate_ones_through_typed_producers() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");
    let s = section(&out, "=== core printer: cvUtilsProp (propagateOnes -> typed 1-bit bitwise-OR chains + eConcat) ===");
    // Exact core text: the prefix-OR chains are typed `eUBin(ubOr)` trees over
    // `eWord1`-lifted `eBitSel` atoms (one-bit BITWISE OR, NOT the hBool eOr: the
    // legacy `moduleTreeVL` text keeps its historical `|` and must stay
    // byte-identical), each 1-bit word concatenated right-nested for toLsb / toMsb.
    let expected = r#"
module cvUtilsProp (
  output wire [3:0] p2,
  output wire [3:0] p,
  input wire [3:0] a
);
  wire cv0;
  assign cv0 = (a[0]);
  wire [0:0] cv1;
  assign cv1 = (cv0);
  wire cv2;
  assign cv2 = (a[1]);
  wire [0:0] cv3;
  assign cv3 = (cv2);
  wire cv4;
  assign cv4 = (a[2]);
  wire [0:0] cv5;
  assign cv5 = (cv4);
  wire cv6;
  assign cv6 = (a[3]);
  wire [0:0] cv7;
  assign cv7 = (cv6);
  wire [0:0] cv8;
  assign cv8 = ($unsigned(cv5) | $unsigned(cv7));
  wire [0:0] cv9;
  assign cv9 = ($unsigned(cv3) | $unsigned(cv8));
  wire [0:0] cv10;
  assign cv10 = ($unsigned(cv1) | $unsigned(cv9));
  wire cv11;
  assign cv11 = (a[0]);
  wire [0:0] cv12;
  assign cv12 = (cv11);
  wire cv13;
  assign cv13 = (a[1]);
  wire [0:0] cv14;
  assign cv14 = (cv13);
  wire cv15;
  assign cv15 = (a[2]);
  wire [0:0] cv16;
  assign cv16 = (cv15);
  wire [0:0] cv17;
  assign cv17 = ($unsigned(cv14) | $unsigned(cv16));
  wire [0:0] cv18;
  assign cv18 = ($unsigned(cv12) | $unsigned(cv17));
  wire cv19;
  assign cv19 = (a[0]);
  wire [0:0] cv20;
  assign cv20 = (cv19);
  wire cv21;
  assign cv21 = (a[1]);
  wire [0:0] cv22;
  assign cv22 = (cv21);
  wire [0:0] cv23;
  assign cv23 = ($unsigned(cv20) | $unsigned(cv22));
  wire cv24;
  assign cv24 = (a[0]);
  wire [0:0] cv25;
  assign cv25 = (cv24);
  wire [1:0] cv26;
  assign cv26 = {cv23, cv25};
  wire [2:0] cv27;
  assign cv27 = {cv18, cv26};
  wire [3:0] cv28;
  assign cv28 = {cv10, cv27};
  assign p2 = cv28;
  wire cv29;
  assign cv29 = (a[3]);
  wire [0:0] cv30;
  assign cv30 = (cv29);
  wire cv31;
  assign cv31 = (a[2]);
  wire [0:0] cv32;
  assign cv32 = (cv31);
  wire cv33;
  assign cv33 = (a[3]);
  wire [0:0] cv34;
  assign cv34 = (cv33);
  wire [0:0] cv35;
  assign cv35 = ($unsigned(cv32) | $unsigned(cv34));
  wire cv36;
  assign cv36 = (a[1]);
  wire [0:0] cv37;
  assign cv37 = (cv36);
  wire cv38;
  assign cv38 = (a[2]);
  wire [0:0] cv39;
  assign cv39 = (cv38);
  wire cv40;
  assign cv40 = (a[3]);
  wire [0:0] cv41;
  assign cv41 = (cv40);
  wire [0:0] cv42;
  assign cv42 = ($unsigned(cv39) | $unsigned(cv41));
  wire [0:0] cv43;
  assign cv43 = ($unsigned(cv37) | $unsigned(cv42));
  wire cv44;
  assign cv44 = (a[0]);
  wire [0:0] cv45;
  assign cv45 = (cv44);
  wire cv46;
  assign cv46 = (a[1]);
  wire [0:0] cv47;
  assign cv47 = (cv46);
  wire cv48;
  assign cv48 = (a[2]);
  wire [0:0] cv49;
  assign cv49 = (cv48);
  wire cv50;
  assign cv50 = (a[3]);
  wire [0:0] cv51;
  assign cv51 = (cv50);
  wire [0:0] cv52;
  assign cv52 = ($unsigned(cv49) | $unsigned(cv51));
  wire [0:0] cv53;
  assign cv53 = ($unsigned(cv47) | $unsigned(cv52));
  wire [0:0] cv54;
  assign cv54 = ($unsigned(cv45) | $unsigned(cv53));
  wire [1:0] cv55;
  assign cv55 = {cv43, cv54};
  wire [2:0] cv56;
  assign cv56 = {cv35, cv55};
  wire [3:0] cv57;
  assign cv57 = {cv30, cv56};
  assign p = cv57;
endmodule
"#;
    assert_eq!(s.trim(), expected.trim(), "propagateOnes core text changed: {s}");
    // The typed path was taken, and it uses the BITWISE node: the reference
    // legacy text keeps `(a[6] | a[7])` (never `||`), pinned separately by
    // `core_utils_producers_keep_the_legacy_printer_text_byte_identical`.
    assert!(s.contains("  assign cv8 = ($unsigned(cv5) | $unsigned(cv7));"), "1-bit bitwise-OR temp missing: {s}");
    assert!(!s.contains("||"), "propagateOnes must not print the logical `||`: {s}");
    // toLsb starts at the top bit (or(w-1..w-1) as the LSB element) while toMsb
    // starts at bit 0: both orientations are pinned in the same exact text.
    assert!(s.contains("  assign p = cv57;"), "toLsb result wiring missing: {s}");
    assert!(s.contains("  assign p2 = cv28;"), "toMsb result wiring missing: {s}");
}

/// Measured producer-level pin: the typed helpers are CONDITIONAL on the operand.
/// A convertible operand (`createInWidth`, the fixture-factory leaf shape of a
/// Bits/UInt port or wire) yields a `tcore` box whose HType width is the exact
/// declared width; a legacy operator tree (outside the `toCoreBitsOp` whitelist)
/// keeps the legacy builder. The width rows pin the accumulator's index
/// arithmetic (`1 + k` per step reduces to the declared width, never a guess).
#[test]
fn core_utils_producers_are_typed_only_for_convertible_operands() {
    with_big_stack(|| {
    let src = r#"
def cwUTB2s(b: Boolean): String = match b {
    case true => "1"
    case false => "0"
}
def cwUTTcore(e: Expr): Boolean = match e {
    case tcore(_) => true
    case _ => false
}
def cwUTWidth(e: Expr): Nat = match e {
    case tcore(box) => match box.ty {
        case hBits(w) => w
        case _ => 9999
    }
    case _ => 9999
}
def cwUTRow(name: String, e: Expr): String =
    let t = string_concat(" tcore=", cwUTB2s(cwUTTcore(e)));
    let w = string_concat(" w=", nat_to_dec(cwUTWidth(e)));
    string_concat(name, string_concat(t, w))

println("CWUTIL|")
println(cwUTRow("rev_leaf", reverseBitsExpr(4, createInWidth("a", 4))))
println(cwUTRow("rev_legacy", reverseBitsExpr(4, binary(createInWidth("a", 4), "+", literal(1)))))
println(cwUTRow("lsb_leaf", propagateOnesToLsbExpr(4, createInWidth("a", 4))))
println(cwUTRow("lsb_legacy", propagateOnesToLsbExpr(4, binary(createInWidth("a", 4), "&", createInWidth("b", 4)))))
println(cwUTRow("msb_leaf", propagateOnesToMsbExpr(4, createInWidth("a", 4))))
println(cwUTRow("msb_bool", propagateOnesToMsbExpr(4, createIn("flag"))))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
        .expect("utils producer micro-probe must elaborate");
    let rows = out
        .split("CWUTIL|")
        .nth(1)
        .expect("CWUTIL rows missing")
        .trim()
        .to_string();
    let expected = [
        "rev_leaf tcore=1 w=4",
        "rev_legacy tcore=0 w=9999",
        "lsb_leaf tcore=1 w=4",
        "lsb_legacy tcore=0 w=9999",
        "msb_leaf tcore=1 w=4",
        "msb_bool tcore=0 w=9999",
    ]
    .join("\n");
    assert_eq!(rows, expected, "utils producer dispatch/width drifted: {out}");
    })
}

/// Negative pin for the residual shapes of the producer-side fix. `reverse` /
/// `propagateOnes` on an SInt operand cannot convert: `toCoreBitsOp` has no
/// `createSIntInWidth` arm (the SInt leaf carries hSInt, not hBits, and the
/// SInt wrapper's assignment converter would reject an hBits box anyway), and a
/// `propagateOnes` whose operand is a legacy operator tree (`toCoreBitsOp`
/// rejects it) keeps the legacy builders. Both modules must therefore stay
/// `lowerCombCore = None` and return the legacy text VERBATIM - never a guessed
/// typed node.
#[test]
fn core_printer_falls_back_for_utils_shapes_outside_the_typed_producers() {
    let src = r#"
module cvUtilsRevSInt {
    input s = SInt[8]
    output rs = SInt[8]
    rs := reverse(s)
}
module cvUtilsPropLegacyOperand {
    input a = Bits[4]
    input b = Bits[4]
    output p = Bits[4]
    p := propagateOnes(Bits.mk(None, binary(a.zz_expr, "&", b.zz_expr)), false)
}
def cwUNB2s(b: Boolean): String = match b {
    case true => "1"
    case false => "0"
}
def cwUNComb(t: ModuleTree): Boolean = match lowerCombCore (headModuleDef t.data) {
    case None => false
    case Some(_) => true
}
println("CWNEGFLAGS|")
println(cwUNB2s(cwUNComb(cvUtilsRevSInt.create.tree)))
println(cwUNB2s(cwUNComb(cvUtilsPropLegacyOperand.create.tree)))
println("CWNEGLEGACY1|")
println(moduleTreeVL(cvUtilsRevSInt.create.tree))
println("CWNEGCORE1|")
println(moduleTreeVLFromCore(cvUtilsRevSInt.create.tree))
println("CWNEGLEGACY2|")
println(moduleTreeVL(cvUtilsPropLegacyOperand.create.tree))
println("CWNEGCORE2|")
println(moduleTreeVLFromCore(cvUtilsPropLegacyOperand.create.tree))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
        .expect("utils fallback probe must elaborate");
    let flags = out
        .split("CWNEGFLAGS|")
        .nth(1)
        .expect("negative-pin flags missing")
        .trim_start();
    assert!(flags.lines().next().map(|l| l.trim()) == Some("0"), "SInt reverse must stay a fallback: {out}");
    assert!(flags.lines().nth(1).map(|l| l.trim()) == Some("0"), "legacy-operand propagateOnes must stay a fallback: {out}");
    // Fallback contract: the core printer returns the legacy text verbatim,
    // including the legacy `|` bit-tree and the `{s[0], {s[1], ...` reversal.
    let legacy1 = warning_free(out.split("CWNEGLEGACY1|").nth(1).expect("legacy1 text missing").split("CWNEGCORE1|").next().unwrap());
    let core1 = warning_free(out.split("CWNEGCORE1|").nth(1).expect("core1 text missing").split("CWNEGLEGACY2|").next().unwrap());
    let legacy2 = warning_free(out.split("CWNEGLEGACY2|").nth(1).expect("legacy2 text missing").split("CWNEGCORE2|").next().unwrap());
    let core2 = warning_free(out.split("CWNEGCORE2|").nth(1).expect("core2 text missing"));
    assert_eq!(core1.trim(), legacy1.trim(), "SInt reverse must fall back verbatim: {out}");
    assert_eq!(core2.trim(), legacy2.trim(), "legacy-operand propagateOnes must fall back verbatim: {out}");
    assert!(legacy1.contains("{s[0], {s[1], "), "legacy reverse shape missing: {out}");
    assert!(legacy2.contains("(a & b)[2] | "), "legacy OR shape missing: {out}");
}

/* ====================================================================
 * Reference-printer contract (zero text churn).
 *
 * The producer-side typed rewrite must NOT change the legacy
 * (`moduleTreeVL`) text for any user of these helpers: that printer is the
 * reference output, while the core printer is the new one. The typed nodes
 * are chosen so their rendering IS the historical bit-tree text
 * (`eBitSel` -> `a[3]`, `eWord1` -> the bare bit, `eUBin(ubOr)` ->
 * `(a[6] | a[7])` - NOT the hBool `eOr`, which renders `||` - and `eConcat`
 * -> `{x, y}`). This test proves it at the helper level: a module using
 * `reverse` / `propagateOnes` prints byte-identically to its twin built from
 * the ORIGINAL legacy builders (`catBits` / `propLsbAt` / `propMsbAt`) on the
 * same operand, modulo the module name.
 * ==================================================================== */
#[test]
fn core_utils_producers_keep_the_legacy_printer_text_byte_identical() {
    let src = r#"
module cvUtilsChurnTyped {
    input a = Bits[4]
    output r = Bits[4]
    output p = Bits[4]
    output p2 = Bits[4]
    r := reverse(a)
    p := propagateOnes(a, false)
    p2 := propagateOnes(a, true)
}
module cvUtilsChurnLegacy {
    input a = Bits[4]
    output r = Bits[4]
    output p = Bits[4]
    output p2 = Bits[4]
    r := Bits.mk(None, catBits(0, 4, a.zz_expr))
    p := Bits.mk(None, propLsbAt(3, 4, a.zz_expr))
    p2 := Bits.mk(None, propMsbAt(3, 4, a.zz_expr))
}
println("CHURN_TYPED|")
println(moduleTreeVL(cvUtilsChurnTyped.create.tree))
println("CHURN_LEGACY|")
println(moduleTreeVL(cvUtilsChurnLegacy.create.tree))
println("CHURN_END|")
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
        .expect("zero-churn probe must elaborate");
    let typed = warning_free(
        out.split("CHURN_TYPED|")
            .nth(1)
            .expect("typed text missing")
            .split("CHURN_LEGACY|")
            .next()
            .unwrap(),
    );
    let legacy = warning_free(
        out.split("CHURN_LEGACY|")
            .nth(1)
            .expect("legacy text missing")
            .split("CHURN_END|")
            .next()
            .unwrap(),
    );
    // The ONLY allowed difference is the module name.
    let typed_normalized = typed.trim().replacen(
        "module cvUtilsChurnTyped (",
        "module cvUtilsChurnLegacy (",
        1,
    );
    assert_eq!(
        typed_normalized,
        legacy.trim(),
        "the typed producers changed the legacy printer text: {out}"
    );
    // The historical operators/shapes are preserved in the reference text:
    // one-bit `|` (not `||`), the same right-nested concat and OR chains.
    assert!(typed.contains("(a[2] | a[3])"), "legacy bitwise `|` text lost: {out}");
    assert!(!typed.contains("||"), "the typed producer leaked `||` into the legacy text: {out}");
    assert!(
        typed.contains("assign r = {a[0], {a[1], {a[2], a[3]}}}"),
        "reverse text changed: {out}"
    );
    assert!(
        typed.contains("assign p2 = {(a[0] | (a[1] | (a[2] | a[3]))), {"),
        "toMsb text changed: {out}"
    );
}

/* ====================================================================
 * Gap (d): 16-counter — the `counter` / `counterInc` helpers.
 *
 * `counter` used to build the increment and the overflow flag with the RAW
 * legacy constructors (`binary(v, "+", literal 1)` /
 * `binary(unary("~", v), "==", literal 0)` / `binary(en, "&&", ...)`), which no
 * `toCore*` converter accepts: `counterFree` therefore always fell back
 * (docs/hdl-core-fallback-blockers.md section 16 / docs/hdl-seq-core-impl.md
 * section 10.2). The helper now goes through the TYPED surface operators
 * (`v + 1` / `v.not === 0` / `enable && ...`); the fallback inside
 * `tcoreUBin` / `tcoreCmp` / `tboolBin` keeps the EXACT legacy node whenever an
 * operand does not convert, so the legacy printer text stays byte-identical
 * (see `hdl_counter_keeps_the_legacy_printer_text_byte_identical`).
 * ==================================================================== */

/// Probe tail appended to the example: lowering flags plus the LEGACY
/// (`moduleTreeVL`) texts of the typed counters and of the twin built from the
/// ORIGINAL legacy builders (`cvCounterLegacyBody` in the example).
const COUNTER_PROBE_TAIL: &str = r#"
def cfB2s(b: Boolean): String = match b {
    case true => "1"
    case false => "0"
}
def cfComb(t: ModuleTree): Boolean = match lowerCombCore (headModuleDef t.data) {
    case None => false
    case Some(_) => true
}
def cfSeq(t: ModuleTree): Boolean = match lowerSeqCore (headModuleDef t.data) {
    case None => false
    case Some(_) => true
}
println("CFLAGS|")
println(cfB2s(cfComb(cvCounter.create.tree)) + cfB2s(cfSeq(cvCounter.create.tree)) + cfB2s(cfComb(cvCounterGated.create.tree)) + cfB2s(cfSeq(cvCounterGated.create.tree)) + cfB2s(cfComb(cvCounterLegacyBody.create.tree)) + cfB2s(cfSeq(cvCounterLegacyBody.create.tree)))
println("CFREE_LEGACY|")
println(moduleTreeVL(cvCounter.create.tree))
println("CGATED_LEGACY|")
println(moduleTreeVL(cvCounterGated.create.tree))
println("CLEGACYBODY_LEGACY|")
println(moduleTreeVL(cvCounterLegacyBody.create.tree))
println("CLEGACYBODY_SEQ|")
println(moduleTreeVLFromSeqCore(cvCounterLegacyBody.create.tree))
println("CEND|")
"#;

/// The example plus the counter probe tail.
fn counter_probe_output() -> String {
    let src = format!("{SRC}\n{COUNTER_PROBE_TAIL}");
    elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(&src, 0)
        .expect("counter probe must elaborate under the full prelude")
}

/// Exact core text of `counter(4)`: the typed increment/compare/not become
/// `eUBin` / `eEq` / `eUNot` ANF temps OUTSIDE the always block, the register is
/// the init-less no-reset form (the whole domain has no init), and the legacy
/// text (`cnt <= (cnt + 1);` / inline `(~cnt == 0)`) is gone.
#[test]
fn core_printer_prints_a_typed_counter_through_the_seq_core() {
    let out = counter_probe_output();
    let s = section(&out, "=== core printer: cvCounter (counter(4) -> typed ops -> seq core) ===");
    let expected = r#"module cvCounter (
  output wire [3:0] value,
  output wire wrap,
  input wire clk
);
  reg [3:0] cnt;
  assign value = cnt;
  wire [3:0] cv0;
  assign cv0 = (~cnt);
  wire cv1;
  assign cv1 = ($unsigned(cv0) == $unsigned(4'd0));
  assign wrap = cv1;
  wire [3:0] cv2;
  assign cv2 = ($unsigned(cnt) + $unsigned(4'd1));
  always @(posedge clk) begin
    cnt <= cv2;
  end
endmodule"#;
    assert_eq!(s.trim(), expected, "typed counter core text changed: {s}");
    // Seq core, not the legacy fallback: no inline legacy operator / no
    // legacy clocked body line survive.
    assert!(!s.contains("assign wrap = (~cnt == 0);"), "counter overflow fell back to legacy: {s}");
    assert!(!s.contains("cnt <= (cnt + 1);"), "counter increment fell back to legacy: {s}");
    // Init-less register in an init-less domain: NO reset port / no ternary.
    assert!(!s.contains("reset"), "init-less counter domain must have no reset: {s}");
    assert_eq!(s.matches("cnt <=").count(), 1, "one assignment per register: {s}");
}

/// Exact core text of `counterInc(4, en)`: the enable gates the increment AND
/// the overflow flag (`(en && (~cnt == 0))`), and the hold fallback
/// `(en ? cv3 : cnt)` is the Seq-1 mux — still no reset (init-less domain).
#[test]
fn core_printer_prints_a_gated_typed_counter_with_the_hold_mux() {
    let out = counter_probe_output();
    let s = section(
        &out,
        "=== core printer: cvCounterGated (counterInc(4, en) -> typed ops -> seq core) ===",
    );
    let expected = r#"module cvCounterGated (
  output wire [3:0] value,
  output wire wrap,
  input wire en,
  input wire clk
);
  reg [3:0] cnt;
  assign value = cnt;
  wire [3:0] cv0;
  assign cv0 = (~cnt);
  wire cv1;
  assign cv1 = ($unsigned(cv0) == $unsigned(4'd0));
  wire cv2;
  assign cv2 = (en && cv1);
  assign wrap = cv2;
  wire [3:0] cv3;
  assign cv3 = ($unsigned(cnt) + $unsigned(4'd1));
  wire [3:0] cv4;
  assign cv4 = (en ? cv3 : cnt);
  always @(posedge clk) begin
    cnt <= cv4;
  end
endmodule"#;
    assert_eq!(s.trim(), expected, "gated typed counter core text changed: {s}");
    assert!(!s.contains("assign wrap = (en && (~cnt == 0));"), "gated overflow fell back: {s}");
    assert!(!s.contains("if (en) begin"), "gated write fell back to the legacy if: {s}");
    assert!(!s.contains("reset"), "init-less counter domain must have no reset: {s}");
}

/* ====================================================================
 * Reference-printer contract (zero text churn) for the counter helper.
 *
 * `moduleTreeVL` is the REFERENCE output for every consumer of `counter`, so the
 * typed rewrite must not change its text. The example carries
 * `cvCounterLegacyBody`: the SAME datapath built from the ORIGINAL raw legacy
 * constructors (i.e. the pre-fix `counter` body) and the same register/port
 * names. The typed module reference text must equal that twin text
 * byte-for-byte modulo the module name.
 * ==================================================================== */
#[test]
fn hdl_counter_keeps_the_legacy_printer_text_byte_identical() {
    let out = counter_probe_output();
    let typed_free = warning_free(
        out.split("CFREE_LEGACY|")
            .nth(1)
            .expect("cvCounter legacy text missing")
            .split("CGATED_LEGACY|")
            .next()
            .unwrap(),
    );
    let typed_gated = warning_free(
        out.split("CGATED_LEGACY|")
            .nth(1)
            .expect("cvCounterGated legacy text missing")
            .split("CLEGACYBODY_LEGACY|")
            .next()
            .unwrap(),
    );
    let twin = warning_free(
        out.split("CLEGACYBODY_LEGACY|")
            .nth(1)
            .expect("legacy twin text missing")
            .split("CLEGACYBODY_SEQ|")
            .next()
            .unwrap(),
    );
    let typed_free_normalized = typed_free.trim().replacen(
        "module cvCounter (",
        "module cvCounterLegacyBody (",
        1,
    );
    assert_eq!(
        typed_free_normalized,
        twin.trim(),
        "the typed counter changed the legacy printer text: {out}"
    );
    // The gated twin shapes are the historical text: one-bit NOT, `==`,
    // logical `&&`, and the legacy `if (en)` clocked write.
    assert!(typed_gated.contains("assign wrap = (en && (~cnt == 0));"), "gated overflow legacy text lost: {typed_gated}");
    assert!(typed_gated.contains("if (en) begin"), "gated write legacy text lost: {typed_gated}");
    assert!(typed_free.contains("assign wrap = (~cnt == 0);"), "overflow legacy text lost: {typed_free}");
    assert!(typed_free.contains("cnt <= (cnt + 1);"), "increment legacy text lost: {typed_free}");
}

/* ====================================================================
 * Negative pin: the fix is PRODUCER-SIDE. The same module built from the raw
 * legacy constructors (`cvCounterLegacyBody`) must STILL fall back: no
 * `toCore*` arm guesses a typed node for `binary`/`unary`, so
 * `lowerSeqCore` = None and the core printer returns the legacy text VERBATIM
 * with zero ANF temporaries.
 * ==================================================================== */
#[test]
fn core_printer_falls_back_for_the_raw_legacy_counter_body() {
    let out = counter_probe_output();
    let flags = out
        .split("CFLAGS|")
        .nth(1)
        .expect("counter flags missing")
        .trim_start()
        .lines()
        .next()
        .unwrap_or("")
        .trim()
        .to_string();
    // comb/seq per module: cvCounter 0/1, cvCounterGated 0/1, legacy body 0/0.
    assert_eq!(flags, "010100", "counter lowering flags drifted: {out}");
    let legacy = warning_free(
        out.split("CLEGACYBODY_LEGACY|")
            .nth(1)
            .expect("legacy twin text missing")
            .split("CLEGACYBODY_SEQ|")
            .next()
            .unwrap(),
    );
    let seq = warning_free(
        out.split("CLEGACYBODY_SEQ|")
            .nth(1)
            .expect("legacy twin seq text missing")
            .split("CEND|")
            .next()
            .unwrap(),
    );
    assert_eq!(
        seq.trim(),
        legacy.trim(),
        "the raw legacy counter body must fall back verbatim: {out}"
    );
    assert!(!seq.contains("cv0"), "core temps leaked into the fallback: {seq}");
    assert!(seq.contains("assign wrap = (~cnt == 0);"), "legacy overflow shape lost: {seq}");
    assert!(seq.contains("cnt <= (cnt + 1);"), "legacy increment shape lost: {seq}");
}

/* ====================================================================
 * sizedLiteral bridge: `lw'dv` fits the expected width exactly when
 * `lw <= w` (zero extension). A literal WIDER than the expected carry stays
 * None - truncation is a resize the typed node does not model. This is the
 * RHS shape the compat desugar produces (`q <= 8'd0`).
 * ==================================================================== */
#[test]
fn core_sized_literal_bridge_is_exact() {
    let src = r#"def csB2s(b: Boolean): String = match b {
    case true => "1"
    case false => "0"
}
def csBits8(e: Expr): Boolean = match toCore[hBits 8] e {
    case None => false
    case Some(_) => true
}
def csBits8Op(e: Expr): Boolean = match toCoreBitsOp[8] e {
    case None => false
    case Some(_) => true
}
def csUInt8(e: Expr): Boolean = match toCore[hUInt 8] e {
    case None => false
    case Some(_) => true
}
def csRow(name: String, ok: Boolean): String = string_concat(name, string_concat("=", csB2s(ok)))
println("CSLIT|")
println(csRow("bits_exact", csBits8(sizedLiteral(0, 8))))
println(csRow("bits_narrow", csBits8(sizedLiteral(3, 4))))
println(csRow("bits_wider", csBits8(sizedLiteral(3, 16))))
println(csRow("bitsop_narrow", csBits8Op(sizedLiteral(3, 4))))
println(csRow("bitsop_wider", csBits8Op(sizedLiteral(3, 16))))
println(csRow("uint_narrow", csUInt8(sizedLiteral(3, 4))))
println(csRow("uint_wider", csUInt8(sizedLiteral(3, 16))))
"#;
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
        .expect("sized-literal micro-probe must elaborate");
    let rows = out
        .split("CSLIT|")
        .nth(1)
        .expect("CSLIT rows missing")
        .trim()
        .to_string();
    let expected = [
        "bits_exact=1",
        "bits_narrow=1",
        "bits_wider=0",
        "bitsop_narrow=1",
        "bitsop_wider=0",
        "uint_narrow=1",
        "uint_wider=0",
    ]
    .join("\n");
    assert_eq!(rows, expected, "sized-literal bridge drifted: {out}");
}

/* ====================================================================
 * Stage B (docs/hdl-core-memory-slice-design.md §5): ASYNC memory reads.
 *
 * `readAsync` is a VALUE (`mem[addr]`), so the comb core gained a memory
 * declaration slot plus a typed `eMemRead` node. The printed text keeps the legacy
 * declaration slot (wire decls, then `reg [w-1:0] mem [0:words-1]`, then assigns)
 * and renders the read as one plain continuous assign - never an ANF temp, never a
 * clocked line (traps T2/T3/T4). 12d (`when en { ram.write(...) }` + async read)
 * prints through a zero-register SeqCore; its two real guards stay NESTED exactly
 * like legacy. Shapes the slice refuses stay on the legacy printer: SInt cells,
 * Bool (w=1) cells (createMem carries only a width, trap T10), and modules with
 * more than one memory.
 */
#[test]
fn core_printer_prints_async_memory_reads_and_nested_when_writes() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("examples/hdl_core_printer.typort must elaborate under the full prelude");

    // ---- 12b shape: exact text, one memory declaration, zero temps ----
    let a = section(&out, "=== core printer: cvMemAsync (12b async read -> comb core, 0 temps) ===");
    let expected_a = r#"module cvMemAsync (
  output wire [7:0] out,
  input wire [7:0] addr
);
  wire [7:0] rd;
  reg [7:0] myRam [0:31];
  assign out = rd;
  assign rd = myRam[addr];
endmodule"#;
    assert_eq!(a.trim(), expected_a, "12b async-read core text changed: {a}");
    // Declaration slot: memory AFTER the wire declaration and BEFORE the assigns
    // (legacy wire_decls + mem_decls + assigns order, invariant I2).
    let wire_decl = a.find("  wire [7:0] rd;\n").expect("read wire declaration missing");
    let mem_decl = a.find("  reg [7:0] myRam [0:31];\n").expect("memory declaration missing");
    let assign = a.find("  assign out = rd;\n").expect("comb assign missing");
    assert!(wire_decl < mem_decl && mem_decl < assign, "memory declaration slot changed: {a}");
    // I7/T8: createMem args 2/3 (words/width) -> [0:31] cells of 8 bits.
    assert!(a.contains("[0:31]"), "createMem word-count arg order changed: {a}");
    assert!(a.contains("assign rd = myRam[addr];"), "plain async array read missing: {a}");
    // The read is COMBINATIONAL: no ANF temp, no clocked port, no always block.
    assert!(!a.contains("wire cv"), "async read must not allocate an ANF temp (trap T4): {a}");
    assert!(!a.contains("always @"), "async-read module has no clocked block: {a}");
    assert!(!a.contains("input wire clk"), "async-read module has no clock port: {a}");

    // ---- 12d shape: when-wrapped write + async read -> zero-register SeqCore ----
    let w = section(&out, "=== core printer: cvMemInWhen (12d when-wrapped write + async read -> seq core) ===");
    let expected_w = r#"module cvMemInWhen (
  output wire [7:0] out,
  input wire en,
  input wire [7:0] d,
  input wire [7:0] addr,
  input wire clk
);
  wire [7:0] rd;
  reg [7:0] myRam [0:15];
  assign out = rd;
  assign rd = myRam[addr];
  always @(posedge clk) begin
    if (en) begin
    if (en) begin
      myRam[addr] <= d;
    end
    end
  end
endmodule"#;
    assert_eq!(w.trim(), expected_w, "12d when-wrapped write text changed: {w}");
    // The wrapper condition and the write enable are TWO real guards printed
    // NESTED, exactly like legacy (trap T6: never folded into one `&&`).
    assert!(w.contains("    if (en) begin\n    if (en) begin\n      myRam[addr] <= d;\n    end\n    end\n"), "nested when/enable guards missing: {w}");
    assert!(!w.contains("(en && en)"), "two real guards folded into one expression: {w}");
    // The async read stays in the comb part (continuous assign), the clocked write
    // stays in the only always block; no ANF temp is created for either.
    let always = w.find("always @(posedge clk)").expect("clocked block missing");
    let read = w.find("assign rd = myRam[addr];").expect("async read missing");
    assert!(read < always, "async read hoisted into the clocked block: {w}");
    assert_eq!(w.matches("always @").count(), 1, "exactly one always block: {w}");
    assert!(!w.contains("wire cv"), "12d canonical text must stay temp-free: {w}");
    // Zero-register SeqCore still owns the synthesized clock port: the write port is
    // the module's clocked content (the circuited counter is not invented).
    assert!(w.contains("  input wire clk\n);\n"), "synthesized clock port missing: {w}");
    assert!(!w.contains("or posedge reset"), "no init register: no reset port may appear: {w}");

    // ---- negative pins: shapes outside Stage B keep the LEGACY text verbatim ----
    // SInt cell: cell kind is not carried by createMem, an hSInt target is refused.
    let si = section(&out, "=== core printer: cvMemSIntAsync (SInt cell async read -> legacy fallback) ===");
    assert!(si.contains("module cvMemSIntAsync ("), "header missing: {si}");
    assert!(si.contains("  wire signed [7:0] rd;\n"), "legacy SInt read wire missing: {si}");
    assert!(si.contains("  assign rd = ram[addr];\n"), "legacy async read missing: {si}");
    assert!(!si.contains("wire cv") && !si.contains("assign cv"), "core ANF temp leaked into fallback: {si}");
    // Bool (w=1) cell: createMem carries only a width, Bool and Bits[1] are
    // indistinguishable at the node (trap T10), so the declaration shape is not
    // guessed: the legacy `reg ram [0:7]` (no range) line stays.
    let bl = section(&out, "=== core printer: cvMemBoolAsync (Bool w=1 cell async read -> legacy fallback) ===");
    assert!(bl.contains("module cvMemBoolAsync ("), "header missing: {bl}");
    assert!(bl.contains("  reg ram [0:7];\n"), "legacy 1-bit memory declaration (no range) missing: {bl}");
    assert!(bl.contains("  wire rd;\n"), "legacy Bool read wire missing: {bl}");
    assert!(!bl.contains("wire cv") && !bl.contains("assign cv"), "core ANF temp leaked into fallback: {bl}");
    // Two memories: the comb slice accepts at most one declaration, never a
    // guessed multi-memory declaration section.
    let mu = section(&out, "=== core printer: cvMemMultiAsync (two memories -> legacy fallback) ===");
    assert!(mu.contains("module cvMemMultiAsync ("), "header missing: {mu}");
    assert!(mu.contains("  reg [7:0] ramA [0:7];\n  reg [7:0] ramB [0:7];\n"), "legacy two-memory declarations missing: {mu}");
    assert!(mu.contains("  assign ra = ramA[addr];\n") && mu.contains("  assign rb = ramB[addr];\n"), "legacy async reads missing: {mu}");
    assert!(!mu.contains("wire cv") && !mu.contains("assign cv"), "core ANF temp leaked into fallback: {mu}");
}
