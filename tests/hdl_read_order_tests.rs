//! Pins the typed-core read-set SOURCE-ORDER convention (task-21, precondition 2
//! of docs/hdl-reg-leaf-experiment-rejected.md).
//!
//! `cirReads` (hdl-core) is the ONE place that defines read order: the head of
//! its result is the LEFT-MOST (first) read of the expression, with the caller
//! `acc` appended after the whole prefix. Its two public consumers accumulate by
//! PREPEND exactly like the legacy `Expr` walkers do:
//!   - hdl-check `mfAddReads(coreBoxReads box, acc)`;
//!   - hdl-check-graph `addPendingNames(coreBoxReads box, ...)` (feeds
//!     `DriveSrc.srcs`, domain propagation and HDL036 message order).
//! So no consume site may `list_reverse` the list - an extra reversal would
//! cancel the convention and make the effective order depend on two places.
//!
//! Every test below drives a *typed* core expression over `UInt[8]` wires (`let
//! w = UInt[8]` -> `createWidth`, which `toCoreBitsOp` converts unconditionally),
//! fed by registers in three explicit clock domains (clkA/clkB/clkC). HDL036
//! exposes the read order: `domRoundSrcs` walks the prepend-ordered
//! `DriveSrc.srcs` and `domUnionOne` inserts each domain at the FRONT of the
//! set, so the message renders the source order of the reads (`clkA/clkB/...`).
//! A reversed `cirReads` would print `clkB/clkA` (or `clkC/clkB/clkA`).
//!
//! Preference: these are check-graph-visible assertions (HDL036), not private
//! API checks. The eInstOut case is the exception in *how* the read name is
//! made visible (the domain table is name-keyed; see that test's comment).

use elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude;

fn output(src: &str) -> String {
    run_with_full_prelude(src, 0).expect("program must elaborate under the full prelude")
}

// Three clock domains and three UInt[8] wires fed by their registers. `sel` is
// a plain Bool input (converts as `eVar` when a mux condition needs it).
const SHAPE_TEMPLATE: &str = r#"
def cdA: ClockDomain = ClockDomain.mk "clkA" "rstA" Async RisingEdge ActiveHigh
def cdB: ClockDomain = ClockDomain.mk "clkB" "rstB" Async RisingEdge ActiveHigh
def cdC: ClockDomain = ClockDomain.mk "clkC" "rstC" Async RisingEdge ActiveHigh
module shape[cdA] {
    input sel = Bool
    output q = @QTY@
    let ra = newUIntRegCdNamed("ra", 8, cdA)
    let rb = newUIntRegCdNamed("rb", 8, cdB)
    let rc = newUIntRegCdNamed("rc", 8, cdC)
    let wa = UInt[8]
    let wb = UInt[8]
    let wc = UInt[8]
    let wd = UInt[8]
    let _ = createSignalExpr("", regAssignCd(ra.zz_expr, literal(0), cdA))
    let _ = createSignalExpr("", regAssignCd(rb.zz_expr, literal(0), cdB))
    let _ = createSignalExpr("", regAssignCd(rc.zz_expr, literal(0), cdC))
    wa := ra
    wb := rb
    wc := rc
    wd := rc
@BODY@
}
println(moduleTreeVL(shape.create[cdA].tree))
"#;

fn shape_output(qty: &str, body: &str) -> String {
    output(&SHAPE_TEMPLATE.replace("@QTY@", qty).replace("@BODY@", body))
}

/// The HDL036 message for `q`, plus the "reversed order must not appear" check.
fn assert_domains(out: &str, expected: &str, reversed: &str) {
    let msg = format!("HDL036 [shape] q: combinational signal mixes domains {expected}");
    assert!(out.contains(&msg), "HDL036 must render {expected:?} (source order), got:\n{out}");
    assert!(!out.contains(reversed), "reversed domain order {reversed:?} must not appear, got:\n{out}");
}

// 1. eUBin(a, b): left operand first
// `wa + wb` is `tcore(eUBin(ubAdd, eVar wa, eVar wb))` (both `createWidth`
// leaves convert unconditionally, so the typed path is forced). The reads are
// [wa, wb]; after the consumer prepends them, domain propagation inserts clkA
// then clkB at the front of the set and the message is clkA/clkB.
#[test]
fn eubin_binary_reads_are_source_order() {
    let out = shape_output("UInt[8]", "    q := wa + wb");
    assert_domains(&out, "clkA/clkB", "clkB/clkA");
}

// 2. nested eConcat: left-to-right through every level
// `(wa ## wb) ## wc` is `eConcat(eConcat(wa, wb), wc)`; the reads are
// [wa, wb, wc] in source order (a reversed `cirReads` yields clkC/clkB/clkA).
#[test]
fn econcat_nested_reads_are_source_order() {
    let out = shape_output("UInt[24]", "    q := (wa ## wb) ## wc");
    assert_domains(&out, "clkA/clkB/clkC", "clkC/clkB/clkA");
}

// 3. eMux(c, a, b): condition before the branches
// `sel.mux(wa, wb).into` is a legacy `Expr.mux` node; the typed `+ wc`
// converts it through `toCoreBitsOp` into `eMux(eVar sel, eVar wa, eVar wb)`,
// so the innermost typed tree is `eUBin(eMux(sel,wa,wb), wc)` with reads
// [sel, wa, wb, wc]. sel is a plain input (no domain); the message is
// clkA/clkB/clkC (a reversed `cirReads` yields clkC/clkB/clkA).
#[test]
fn emux_reads_are_source_order() {
    let out = shape_output("UInt[8]", "    q := (sel.mux(wa, wb).into) + wc");
    assert_domains(&out, "clkA/clkB/clkC", "clkC/clkB/clkA");
}


// 4. eInstOut: its position in the read list
// `eInstOut(inst, port)` contributes the FLAT read-set name `inst_port`
// (`cirReads`, hdl-core). The domain table is name-keyed, and cross-instance
// domains are not propagated, so to make the position of that flat name
// OBSERVABLE through HDL036 the fixture declares a real wire with exactly that
// name (`u_y`), fed by the clkA register - then `u.y + wb` reads
// [u_y, wb] in source order. (The alternative - HDL001's per-read message
// order - only exists because undeclared flat names look "dangling"; pinning
// that spurious warning would be worse.) `>> 1` wraps the expression in a typed
// `eShr` whose `$unsigned((u_y + wb))` rendering proves the whole tree went
// through the typed converters.
const INST_TEMPLATE: &str = r#"
module ch
    input a = UInt[8]
    output y = UInt[8]
{
    y := a
}
def cdA: ClockDomain = ClockDomain.mk "clkA" "rstA" Async RisingEdge ActiveHigh
def cdB: ClockDomain = ClockDomain.mk "clkB" "rstB" Async RisingEdge ActiveHigh
module roInst[cdA] {
    output q = UInt[8]
    let ra = newUIntRegCdNamed("ra", 8, cdA)
    let rb = newUIntRegCdNamed("rb", 8, cdB)
    let u_y = UInt[8]
    let wb = UInt[8]
    let _ = createSignalExpr("", regAssignCd(ra.zz_expr, literal(0), cdA))
    let _ = createSignalExpr("", regAssignCd(rb.zz_expr, literal(0), cdB))
    let u = ch.create
    u_y := ra
    wb := rb
    u.a := wb
    q := (u.y + wb) >> 1
}
println(moduleTreeVL(roInst.create[cdA].tree))
"#;

#[test]
fn einstout_read_position_is_source_order() {
    let out = output(INST_TEMPLATE);
    let msg = "HDL036 [roInst] q: combinational signal mixes domains clkA/clkB";
    assert!(out.contains(msg), "eInstOut must sit FIRST (u_y = clkA, wb = clkB), got:\n{out}");
    assert!(!out.contains("clkB/clkA"), "reversed domain order must not appear, got:\n{out}");
    assert!(
        out.contains("$unsigned((u_y + wb))"),
        "the eInstOut expression must stay in the typed core (eShr marker), got:\n{out}"
    );
}

// 5. mixed expression: mux inside add inside concat, wrapped in a typed shift
// `(((sel.mux(wa, wb).into) + wc) ## wd) >> 1` is
// `eShr(eConcat(eUBin(eMux(sel,wa,wb), wc), wd))`: reads
// [sel, wa, wb, wc, wd] in source order. Domains: wa=clkA, wb=clkB,
// wc=wd=clkC -> the message must be clkA/clkB/clkC, never clkC/clkB/clkA.
// The `$unsigned({((sel ? wa : wb) + wc), wd})` rendering proves the whole
// nested tree is the typed core that `cirReads` walked.
#[test]
fn mixed_expression_reads_are_source_order() {
    let out = shape_output(
        "UInt[16]",
        "    q := (((sel.mux(wa, wb).into) + wc) ## wd) >> 1",
    );
    assert_domains(&out, "clkA/clkB/clkC", "clkC/clkB/clkA");
    assert!(
        out.contains("$unsigned({((sel ? wa : wb) + wc), wd})"),
        "the mixed expression must stay in the typed core (eShr marker), got:\n{out}"
    );
}

