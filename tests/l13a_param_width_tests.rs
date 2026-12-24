//! Regression: parameterised module ports must keep the instantiated width on the
//! L13a engine (the `w` in `UInt[w]` used to stay a declaration-time rigid).
//!
//! Root cause (docs/param-width-root-fix-analysis.md): the declaration-time
//! module self-check pass snapshotted the global store *after* the `create`
//! applications had already evaluated the body with rigid class params, so the
//! `ModuleRegistry` entry written there (FIRST-WINS) survived and carried a
//! non-ground width. The snapshot now wraps the whole pass.

use elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude;

const SRC: &str = r#"
module p[w: Nat] {
    input a = UInt[w]
    output o = UInt[w]
    o := a
}

module top {
    input x = UInt[8]
    output y = UInt[8]
    let u = p.create[8]
    u.a := x
    y := u.o
}
println("GUARD:" + designWidthGuard(top.create.tree))
println(designVL(top.create.tree))
"#;

#[test]
fn parameterised_module_ports_keep_the_instantiated_width() {
    let out = run_with_full_prelude(SRC, 0)
        .expect("parameterised module example must elaborate under the full prelude");

    assert!(
        out.contains("GUARD:OK"),
        "the emit-time width guard must accept a ground instantiation: {out}"
    );
    assert!(
        out.contains("input wire [7:0] a") && out.contains("output wire [7:0] o"),
        "the port widths of p[8] must be ground (8 bits), not frozen to 1 bit: {out}"
    );
    assert!(
        !out.contains("input wire a") && !out.contains("output wire o,"),
        "a 1-bit (frozen) projection must not appear: {out}"
    );
}

#[test]
fn declaration_time_self_check_leaves_no_registry_entry() {
    let src = r#"
module p[w: Nat] {
    input a = UInt[w]
    output o = UInt[w]
    o := a
}
println("REG:" + widthGuardDefs(get_global_default("ModuleRegistry", bareRegistry).defs, ""))
"#;
    let out = run_with_full_prelude(src, 0).expect("elaborates");
    assert!(
        out.contains("REG:\n") || out.trim_end().ends_with("REG:"),
        "a declaration alone must not leave a ModuleRegistry entry: {out}"
    );
}

/// The LSP/emit pipeline (`lsp_collect = true`) is the path `typort build` uses. It used
/// to peel def values for shape metadata (`shape::shapes_for`), which EVALUATES the
/// module body with rigid class params and wrote a frozen `ModuleRegistry` entry
/// (FIRST-WINS), so the emitted child ports were 1 bit. The peek is now wrapped in the
/// same globals snapshot as the checker.
#[test]
fn emit_pipeline_keeps_the_parameterised_port_width() {
    use elaboration_zoo_lsp::emit::emit_verilog;
    use lsp_types::Url;

    let src = r#"
module myAdder[w: Nat] {
    input a = UInt[w]
    input b = UInt[w]
    output o = UInt[w]
    o := a + b
}
module top {
    input x = UInt[8]
    input y = UInt[8]
    output s = UInt[8]
    let u = myAdder.create[8]
    u.a := x
    u.b := y
    s := u.o
}
"#;
    let uri = Url::parse("file:///l13a_param_width/emit.typort").unwrap();
    let v = emit_verilog(&[(uri, src.to_string())], "top")
        .expect("the emit pipeline must accept a ground instantiation of a parameterised module");
    assert!(
        v.contains("input wire [7:0] a") && v.contains("output wire [7:0] o"),
        "the emitted child ports must keep the instantiated width: {v}"
    );
    assert!(
        !v.contains("input wire a,") && !v.contains("output wire o,"),
        "a frozen 1-bit port must not be emitted: {v}"
    );
}
