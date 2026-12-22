//! Register-lvalue recognition (tcore `:=` targets over a reg).
//!
//! `pickAssign` decides between a clocked `regAssign` and a continuous `assign`
//! with `isRegExpr`. Legacy shapes answer syntactically (their declaration node
//! IS the register), but S4's typed core produces tcore LVALUE shapes (
//! `r.slice[3:0]`, `r[0]`, cast views) that carry no declaration node — before
//! this slice `isRegExpr` said "not a reg" and codegen emitted a CONTINUOUS
//! assignment to a register, which IEEE 1364 forbids (only nets may be driven by
//! `assign`; iverilog rejects it). See
//! docs/hdl-reg-leaf-experiment-rejected.md for the rejected converter-widening
//! experiment and the ordering this slice implements.
//!
//! The fix has two halves, both pinned here:
//!   - together with the elaboration-time declaration table (`isRegExpr`), so
//!     `:=` picks a `regAssign`; and
//!   - the printer derives the printed def's OWN register list (`isRegExprIn`),
//!     so a tcore reg LHS produced inside a Verilog-compat `always @(*)` still
//!     routes into the merged blocking-assign block instead of the continuous
//!     assign section.

use elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude;

fn output(src: &str) -> String {
    run_with_full_prelude(src, 0).expect("program must elaborate under the full prelude")
}

// ── 1. m2 pin: compat `always @(*)` reg part-select (docs finding (2)) ──────
// Verilog-compat `t[3:0] = a[7:4];` must stay a BLOCKING assignment inside the
// merged always block. This is the exact m2_comb_reg_assign_routed_into_always_block
// shape; it must keep passing when the typed converters later accept reg leaves.
#[test]
fn comb_reg_part_select_is_routed_into_the_always_block() {
    let out = output(r#"
module m(input [7:0] a, input [7:0] b, output reg [7:0] y, output reg [3:0] t);
    always @(*) begin
        y = a & b;
        t[3:0] = a[7:4];
    end
endmodule
println (moduleTreeVL(m.create.tree))
"#);
    assert!(!out.contains("assign y "), "reg target must not get a continuous assign:\n{out}");
    assert!(!out.contains("assign t"), "reg target must not get a continuous assign:\n{out}");
    assert!(
        out.contains("always @(*) begin\n    y = (a & b);\n    t[3:0] = a[7:4];\n  end"),
        "reg assignments must be blocking assigns inside the merged always block:\n{out}"
    );
}

// ── 2. the other direction: a plain combinational wire keeps `assign` ────────
#[test]
fn comb_wire_target_still_gets_a_continuous_assign() {
    let out = output(r#"
module m(input [7:0] a, output [7:0] y);
    wire [7:0] w;
    assign w = a;
    assign y = w;
endmodule
println (moduleTreeVL(m.create.tree))
"#);
    assert!(out.contains("assign w = a;"), "a wire target must stay a continuous assign:\n{out}");
    assert!(out.contains("assign y = w;"), "a wire output must stay a continuous assign:\n{out}");
    assert!(!out.contains("always @(*)"), "pure wire assignments need no always block:\n{out}");
}

// ── 3. tcore bit-select over a Bool register: the reachable tcore reg LHS ───
// `b.asUInt[0]` converts the Bool register to `tcore(eBitSel(eWord1(eVar b), 0))`.
// Before the fix `isRegExpr` had no tcore arm, so the LHS was classified as a
// wire and codegen emitted the illegal `assign b[0] = x;`.
#[test]
fn tcore_bit_select_of_a_reg_is_a_register_load() {
    let out = output(r#"
module nb {
  input x = Bool
  output reg b = Bool
  b.asUInt[0] := x
}
println (moduleTreeVL(nb.create.tree))
"#);
    assert!(
        out.contains("always @(posedge clk) begin\n    b[0] <= x;\n  end"),
        "a bit-select of a register must be a clocked non-blocking load:\n{out}"
    );
    assert!(!out.contains("assign b"), "a register target must not get a continuous assign:\n{out}");
}

// ── 4. the lvalue renderer must keep the select AND strip the cast view ─────
// `b.asSInt` is `tcore(eBitsToSInt(eWord1(eVar b)))`: reg-ness comes from the
// recovered base name `b`, but the printed LVALUE must be the signal (`b`), not
// the cast expression (`$signed(b)` is not a legal Verilog lvalue).
#[test]
fn tcore_cast_view_over_a_reg_prints_the_base_name_as_lvalue() {
    let out = output(r#"
module ns {
  input x = Bool
  output reg b = Bool
  b.asSInt := x.asSInt
}
println (moduleTreeVL(ns.create.tree))
"#);
    assert!(
        out.contains("always @(posedge clk) begin\n    b <= $signed(x);\n  end"),
        "a cast view of a register must render as the register lvalue:\n{out}"
    );
    assert!(!out.contains("$signed(b)"), "a cast expression is not a legal lvalue:\n{out}");
}

// ── 5. the same tcore reg LHS inside a Verilog-compat `always @(*)` ────────
// The printer cannot read the elaboration-time ModuleTree global (by print time
// it belongs to no module at all), so it derives the printed def's own register
// list. Without that half, this assign would land in the continuous-assign section.
#[test]
fn tcore_reg_lvalue_inside_comb_always_is_a_blocking_assign() {
    let out = output(r#"
module mc(input a, output reg b);
    always @(*) begin
        b.asUInt[0] := a;
    end
endmodule
println (moduleTreeVL(mc.create.tree))
"#);
    assert!(
        out.contains("always @(*) begin\n    b[0] = a;\n  end"),
        "a tcore reg lvalue inside always @(*) must be a blocking assign there:\n{out}"
    );
    assert!(!out.contains("assign b"), "reg target must not be driven continuously:\n{out}");
}

// ── 6. a tcore SLICE over a wire stays a continuous assign ─────────────────
// The base-name lookup must not over-classify: `y` is a wire, so the tcore
// `eSlice` LHS keeps the continuous assign (and the slice suffix).
#[test]
fn tcore_slice_over_a_wire_stays_a_continuous_assign() {
    let out = output(r#"
module nw {
  input a = UInt[8]
  output y = UInt[4]
  y.slice[3,0] := a.slice[7,4]
}
println (moduleTreeVL(nw.create.tree))
"#);
    assert!(
        out.contains("assign y[3:0] = a[7:4];"),
        "a wire target keeps its continuous assign with the slice suffix:\n{out}"
    );
    assert!(!out.contains("y[3:0] <="), "a wire target must not become a register load:\n{out}");
}

// ── 7. the legacy (declaration-node) path: a reg slice stays procedural ────
// `r.slice[3,0]` on a UInt register still falls back to the legacy part-select
// (typed converters do not accept reg leaves), so reg-ness comes from the
// declaration shape — but the user-visible result must be the same register load.
#[test]
fn legacy_reg_slice_stays_a_register_load() {
    let out = output(r#"
module nr {
  input a = UInt[8]
  output reg r = UInt[8]
  r.slice[3,0] := a.slice[7,4]
}
println (moduleTreeVL(nr.create.tree))
"#);
    assert!(
        out.contains("always @(posedge clk) begin\n    r[3:0] <= a[7:4];\n  end"),
        "a register slice must stay a clocked non-blocking load:\n{out}"
    );
    assert!(!out.contains("assign r"), "register target must not get a continuous assign:\n{out}");
}