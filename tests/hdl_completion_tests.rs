#![cfg(feature = "l13-ref")]
// L13 Reference 已封印（2026-12-23）：本套件针对参考引擎/参考版 parity，默认不编译。
//! HDL prelude completion regressions (2026-12-17).
//!
//! Three real gaps of the HDL typort prelude were closed:
//!   * `SInt * SInt`   (hdl-ops.typort)  — width `w1 + w2`, same rule as UInt;
//!   * multi-digit `bcdAdd` (hdl-misc-io.typort) — structurally recursive on
//!     `d: Nat`, one `bcdAddDigit` per nibble with a ripple carry (it used to be
//!     the stub `= a`);
//!   * Vec (HVec) fill factories + same-spec assignment (hdl-utils.typort) —
//!     `vecFillUInt/Bits/Bool`, `VecAssign` (`w := v`, same Vec spec), and
//!     `Vec.foreach` (`v.foreach(x => x := value)` for a scalar fill).
//!
//! The structure tests drive the reference prelude path (`run_with_prelude`,
//! full HDL prelude). `hdl_completion_features_on_l13a_full_prelude` drives the
//! same source through the L13a backend (`Engine::L13a`, `load_prelude()`) so
//! the features are known to load there too. The optional Verilator test
//! simulates the emitted Verilog and checks decimal-correct BCD sums and signed
//! products (skipped, like tests/sim_tests.rs, when verilator is not found).

use std::sync::{Arc, Mutex};

use elaboration_zoo_lsp::client::ClientLike;
use elaboration_zoo_lsp::L13_namespace::run_with_prelude;
use elaboration_zoo_lsp::{Backend, Engine};
use lsp_types::{Diagnostic, DiagnosticSeverity, MessageType, Url};

fn run(src: &str) -> String {
    match run_with_prelude(src) {
        Ok(out) => out,
        Err(e) => panic!("prelude evaluation failed: {} @ {}:{}", e.0.data, e.0.path_id, e.0.start_offset),
    }
}

// ---------------------------------------------------------------------------
// SInt * SInt
// ---------------------------------------------------------------------------

#[test]
fn sint_times_sint_has_sum_of_operand_widths() {
    let out = run(r####"
module mulTop4 {
    input a = SInt[4]
    input b = SInt[4]
    output p = SInt[8]
    p := a * b
}
module mulTop35 {
    input a = SInt[3]
    input b = SInt[5]
    output p = SInt[8]
    p := a * b
}
println(moduleTreeVL(mulTop4.create.tree))
println(moduleTreeVL(mulTop35.create.tree))
"####);
    // 4 x 4 -> 8 signed bits; the product is a plain signed `*` (both operands
    // are signed, and the result type carries w1 + w2 bits).
    assert!(out.contains("input wire signed [3:0] a,"), "{out}");
    assert!(out.contains("input wire signed [3:0] b,"), "{out}");
    assert!(out.contains("output wire signed [7:0] p"), "{out}");
    assert!(out.contains("assign p = ($signed(a) * $signed(b));"), "{out}");
    // Width rule is w1 + w2, not max(w1, w2): 3 x 5 -> 8.
    assert!(out.contains("input wire signed [2:0] a,"), "{out}");
    assert!(out.contains("input wire signed [4:0] b,"), "{out}");
    assert_eq!(out.matches("output wire signed [7:0] p").count(), 2, "{out}");
}

#[test]
fn sint_times_sint_rejects_a_result_width_other_than_w1_plus_w2() {
    let bad = r####"
module mulBad {
    input a = SInt[4]
    input b = SInt[4]
    output p = SInt[4]
    p := a * b
}
"####;
    assert!(
        run_with_prelude(bad).is_err(),
        "a SInt[4]*SInt[4] product is SInt[8], not SInt[4]"
    );
}

// ---------------------------------------------------------------------------
// multi-digit bcdAdd
// ---------------------------------------------------------------------------

#[test]
fn bcd_add_two_digits_ripples_through_bcd_add_digit() {
    let out = run(r####"
module bcd2 {
    input a = Bits[8]
    input b = Bits[8]
    output s = Bits[8]
    let sum = bcdAdd(Bcd.mk[2](a), Bcd.mk[2](b))
    s := sum.digits
}
println(moduleTreeVL(bcd2.create.tree))
"####);
    // One 4-bit wire per digit (4-bit self-determined primaries, NOT the raw
    // 5-bit correction arithmetic, which would shift the concatenation).
    assert!(out.contains("wire [3:0] sum_bcd0;"), "{out}");
    assert!(out.contains("wire [3:0] sum_bcd1;"), "{out}");
    assert!(out.contains("assign s = {sum_bcd1, sum_bcd0};"), "{out}");
    // Each digit is selected directly from the original operands by absolute
    // nibble: no nested part-select such as `a[7:4][3:0]` (illegal Verilog).
    assert!(out.contains("a[3:0]"), "{out}");
    assert!(out.contains("a[7:4]"), "{out}");
    assert!(!out.contains("[3:0]["), "nested part-select emitted:\n{out}");
    assert!(!out.contains("[7:4]["), "nested part-select emitted:\n{out}");
    // The high digit is fed by the low digit's decimal carry: the high-digit
    // bcdAddDigit expression mentions the low digit's `> 9` comparison.
    let hi_line = out.lines().find(|l| l.contains("assign sum_bcd1 =")).expect("sum_bcd1 assign");
    assert!(hi_line.contains("> 9"), "carry not threaded into digit 1: {hi_line}");
}

#[test]
fn bcd_add_single_and_four_digits() {
    let out = run(r####"
module bcd1 {
    input a = Bits[4]
    input b = Bits[4]
    output s = Bits[4]
    let sum = bcdAdd(Bcd.mk[1](a), Bcd.mk[1](b))
    s := sum.digits
}
module bcd4 {
    input a = Bits[16]
    input b = Bits[16]
    output s = Bits[16]
    let sum = bcdAdd(Bcd.mk[4](a), Bcd.mk[4](b))
    s := sum.digits
}
println(moduleTreeVL(bcd1.create.tree))
println(moduleTreeVL(bcd4.create.tree))
"####);
    // d = 1 is exactly one bcdAddDigit behind a 4-bit wire, no concat.
    assert!(out.contains("wire [3:0] sum_bcd0;"), "{out}");
    assert!(out.contains("assign s = sum_bcd0;"), "{out}");
    // d = 4: digits 0..3 in order, low digit in the low nibble.
    for i in 0..4 {
        assert!(out.contains(&format!("wire [3:0] sum_bcd{i};")), "missing digit wire {i}:\n{out}");
    }
    assert!(out.contains("a[15:12]"), "{out}");
    let s_line = out.lines().find(|l| l.contains("assign s = ") && l.contains("sum_bcd3")).expect("bcd4 s assign");
    assert!(s_line.contains("sum_bcd3") && s_line.contains("sum_bcd2") && s_line.contains("sum_bcd1") && s_line.contains("sum_bcd0"), "{s_line}");
    // The final nibble sits at the LSB end of the concatenation.
    assert!(s_line.ends_with("sum_bcd0};"), "low digit must be last (low nibble): {s_line}");
}

#[test]
fn bcd_add_wire_names_come_from_distinct_let_bindings() {
    let out = run(r####"
module bcdTwoCalls {
    input a = Bits[8]
    input b = Bits[8]
    output s = Bits[8]
    let sumA = bcdAdd(Bcd.mk[2](a), Bcd.mk[2](b))
    let sumB = bcdAdd(Bcd.mk[2](b), Bcd.mk[2](a))
    s := sumA.digits
}
println(moduleTreeVL(bcdTwoCalls.create.tree))
"####);
    for n in ["sumA_bcd0", "sumA_bcd1", "sumB_bcd0", "sumB_bcd1"] {
        assert!(out.contains(&format!("wire [3:0] {n};")), "missing {n}:\n{out}");
    }
}

// ---------------------------------------------------------------------------
// Vec (HVec): fill factories, same-spec `:=`, `foreach`
// ---------------------------------------------------------------------------

#[test]
fn vec_fill_same_spec_assignment_and_foreach() {
    let out = run(r####"
module vecTop {
    input a = UInt[8]
    output s = UInt[8]
    output t = UInt[8]
    let v = vecFillUInt[8](3)
    v.foreach(x => x := a)
    t := v.at(2, a)
    let w = vecFillUInt[8](3)
    w := v
    s := w.at(1, a)
}
module vecBitsTop {
    input a = Bits[4]
    output s = Bits[4]
    let v = vecFillBits[4](2)
    v.foreach(x => x := a)
    s := v.at(1, a)
}
module vecBoolTop {
    input a = Bool
    output s = Bool
    let v = vecFillBool(2)
    v.foreach(x => x := a)
    s := v.at(0, a)
}
println(moduleTreeVL(vecTop.create.tree))
println(moduleTreeVL(vecBitsTop.create.tree))
println(moduleTreeVL(vecBoolTop.create.tree))
"####);
    for n in 0..3 {
        assert!(out.contains(&format!("wire [7:0] v_{n};")), "missing v_{n}:\n{out}");
        assert!(out.contains(&format!("wire [7:0] w_{n};")), "missing w_{n}:\n{out}");
        assert!(out.contains(&format!("assign v_{n} = a;")), "foreach fill must drive v_{n}:\n{out}");
        assert!(out.contains(&format!("assign w_{n} = v_{n};")), "same-spec w := v must drive w_{n}:\n{out}");
    }
    assert!(out.contains("assign s = w_1;"), "{out}");
    assert!(out.contains("assign t = v_2;"), "{out}");
    assert!(out.contains("wire [3:0] v_0;"), "vecFillBits:\n{out}");
    assert!(out.contains("assign v_1 = a;"), "vecFillBits foreach fill:\n{out}");
    assert!(out.contains("assign s = v_1;") || out.contains("assign s = v_0;"), "{out}");
}

#[test]
fn vec_scalar_fill_is_not_an_assignment() {
    // `a := b` is the same-spec vec assignment. Driving every element from a
    // scalar is not Vec's `:=`: it must be written with foreach.
    let bad = r####"
module scalarFill {
    input a = UInt[8]
    let v = vecFillUInt[8](2)
    v := a
}
"####;
    assert!(
        run_with_prelude(bad).is_err(),
        "v := a (scalar fill) must not type-check; use v.foreach(x => x := a)"
    );
}

#[test]
fn vec_assign_requires_the_same_spec_on_both_sides() {
    for bad in [
        r####"
module badLen {
    let v = vecFillUInt[8](3)
    let w = vecFillUInt[8](2)
    w := v
}
"####,
        r####"
module badWidth {
    let v = vecFillUInt[8](3)
    let w = vecFillUInt[16](3)
    w := v
}
"####,
        r####"
module badKind {
    let v = vecFillUInt[8](3)
    let w = vecFillBits[8](3)
    w := v
}
"####,
    ] {
        assert!(
            run_with_prelude(bad).is_err(),
            "a Vec := Vec assignment with different spec must be rejected: {bad}"
        );
    }
}

#[test]
fn vec_sint_assigns_elementwise() {
    let out = run(r####"
module sintVec {
    input a = SInt[4]
    output s = SInt[4]
    let v = cons a (cons a nil)
    let w = vecFillUInt[4](2).map(x => x.asSInt)
    w := v
    s := w.at(1, a)
}
println(moduleTreeVL(sintVec.create.tree))
"####);
    assert!(out.contains("assign w_1 = a;"), "SInt vec := SInt vec:\n{out}");
}

// ---------------------------------------------------------------------------
// both engines, full HDL prelude
// ---------------------------------------------------------------------------

#[derive(Default)]
struct CapturingClient {
    diagnostics: Mutex<Vec<(Url, Vec<Diagnostic>, Option<i32>)>>,
}

impl ClientLike for CapturingClient {
    fn publish_diagnostics(&self, uri: Url, diagnostics: Vec<Diagnostic>, version: Option<i32>) {
        self.diagnostics.lock().unwrap().push((uri, diagnostics, version));
    }
    fn show_message(&self, _typ: MessageType, _message: String) {}
    fn log_message(&self, _typ: MessageType, _message: String) {}
}

fn errors_for(engine: Engine, src: &str, tag: &str) -> Vec<String> {
    let backend: Arc<Backend<CapturingClient>> = Backend::new_with_engine(CapturingClient::default(), engine);
    backend.load_prelude();
    let uri = Url::parse(&format!("file:///{tag}.typort")).unwrap();
    backend.process_file(&uri, src, Some(1));
    backend
        .client
        .diagnostics
        .lock()
        .unwrap()
        .iter()
        .filter(|(u, _, _)| u == &uri)
        .flat_map(|(_, ds, _)| ds.iter())
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
        .map(|d| d.message.clone())
        .collect()
}

#[test]
fn hdl_completion_features_on_l13a_full_prelude() {
    let src = include_str!("../examples/hdl/28-hdl-completion.typort");
    for engine in [Engine::Reference, Engine::L13a] {
        let errs = errors_for(engine, src, &format!("hdl_completion_{engine:?}"));
        assert!(errs.is_empty(), "{engine:?} reported errors on examples/hdl/28-hdl-completion.typort: {errs:?}");
    }
}

// ---------------------------------------------------------------------------
// semantic check through Verilator
// ---------------------------------------------------------------------------

#[test]
fn bcd_add_and_sint_mul_are_numerically_correct_in_simulation() {
    use elaboration_zoo_lsp::sim::{find_verilator, Dut, SimConfig, Simulator};
    if find_verilator().is_none() {
        eprintln!("[SKIP] verilator not found — semantic simulation unavailable");
        return;
    }
    let dir = std::env::temp_dir().join(format!("typort-hdl-completion-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("hdl_completion_sim.typort");
    std::fs::write(&path, SIM_SOURCE).unwrap();

    // ---- 2-digit BCD add (8-bit): decimal sums modulo 100 ----
    let cfg2 = SimConfig {
        top: "bcdSim2".to_string(),
        sources: vec![path.clone()],
        workdir: dir.join("bcd2"),
        simulator: Simulator::Verilator,
        verilator_args: vec![],
        trace: false,
    };
    let model2 = cfg2.compile().expect("compile bcdSim2");
    let mut dut2 = Dut::spawn(&model2).expect("spawn bcdSim2");
    for (a, b, want) in [
        (0x00u64, 0x00u64, 0x00u64),
        (0x12, 0x34, 0x46),
        (0x29, 0x38, 0x67),
        (0x09, 0x09, 0x18),
        (0x09, 0x01, 0x10),
        (0x45, 0x55, 0x00),
        (0x99, 0x01, 0x00),
        (0x99, 0x99, 0x98),
        (0x99, 0x09, 0x08),
    ] {
        dut2.set("a", a).unwrap().set("b", b).unwrap().eval().unwrap();
        assert_eq!(dut2.get("s").unwrap(), want, "bcd2: {a:#04x} + {b:#04x}");
    }
    dut2.finish().unwrap();

    // ---- 4-digit BCD add (16-bit): carry must ripple through four digits ----
    let cfg4 = SimConfig {
        top: "bcdSim4".to_string(),
        sources: vec![path.clone()],
        workdir: dir.join("bcd4"),
        simulator: Simulator::Verilator,
        verilator_args: vec![],
        trace: false,
    };
    let model4 = cfg4.compile().expect("compile bcdSim4");
    let mut dut4 = Dut::spawn(&model4).expect("spawn bcdSim4");
    for (a, b, want) in [
        (0x0001u64, 0x9999u64, 0x0000u64),
        (0x1234, 0x5678, 0x6912),
        (0x0009, 0x0001, 0x0010),
        (0x0999, 0x0001, 0x1000),
        (0x1999, 0x0001, 0x2000),
        (0x5000, 0x5000, 0x0000),
        (0x9999, 0x9999, 0x9998),
    ] {
        dut4.set("a", a).unwrap().set("b", b).unwrap().eval().unwrap();
        assert_eq!(dut4.get("s").unwrap(), want, "bcd4: {a:#06x} + {b:#06x}");
    }
    dut4.finish().unwrap();

    // ---- SInt * SInt: signed 4 x 4 -> 8; inputs are 4-bit two's complement ----
    let cfgm = SimConfig {
        top: "mulSim".to_string(),
        sources: vec![path.clone()],
        workdir: dir.join("mul"),
        simulator: Simulator::Verilator,
        verilator_args: vec![],
        trace: false,
    };
    let modelm = cfgm.compile().expect("compile mulSim");
    let mut dutm = Dut::spawn(&modelm).expect("spawn mulSim");
    for (a, b, want) in [
        (0x0du64, 0x03u64, 0xf7u64), // -3 * 3 = -9
        (0x08, 0x07, 0xc8),          // -8 * 7 = -56
        (0x0f, 0x0f, 0x01),          // -1 * -1 = 1
        (0x07, 0x07, 0x31),          // 7 * 7 = 49
        (0x0c, 0x04, 0xf0),          // -4 * 4 = -16
        (0x09, 0x03, 0xeb),          // -7 * 3 = -21
    ] {
        dutm.set("a", a).unwrap().set("b", b).unwrap().eval().unwrap();
        assert_eq!(dutm.get("p").unwrap(), want, "mul: {a:#x} * {b:#x}");
    }
    dutm.finish().unwrap();
}

const SIM_SOURCE: &str = r####"
module bcdSim2 {
    input a = Bits[8]
    input b = Bits[8]
    output s = Bits[8]
    let sum = bcdAdd(Bcd.mk[2](a), Bcd.mk[2](b))
    s := sum.digits
}
module bcdSim4 {
    input a = Bits[16]
    input b = Bits[16]
    output s = Bits[16]
    let sum = bcdAdd(Bcd.mk[4](a), Bcd.mk[4](b))
    s := sum.digits
}
module mulSim {
    input a = SInt[4]
    input b = SInt[4]
    output p = SInt[8]
    p := a * b
}
"####;