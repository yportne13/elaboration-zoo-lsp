use super::*;

#[test]
#[ignore] // 慢探针（3.9-5.3s，向工作目录写 probe-out.txt），不进门禁；显式跑：cargo test --lib probe_timing -- --ignored --nocapture
fn probe_timing() {
    let files = [
        ("01-basics", include_str!("../../examples/hdl/01-basics.typort")),
        ("02-arithmetic", include_str!("../../examples/hdl/02-arithmetic.typort")),
        ("03-bitwise", include_str!("../../examples/hdl/03-bitwise.typort")),
        ("04-compare", include_str!("../../examples/hdl/04-compare.typort")),
        ("05-bool", include_str!("../../examples/hdl/05-bool.typort")),
        ("06-select-cat", include_str!("../../examples/hdl/06-select-cat.typort")),
        ("07-registers", include_str!("../../examples/hdl/07-registers.typort")),
        ("08-control-flow", include_str!("../../examples/hdl/08-control-flow.typort")),
        ("09-hierarchy", include_str!("../../examples/hdl/09-hierarchy.typort")),
        ("10-bundle", include_str!("../../examples/hdl/10-bundle.typort")),
        ("12-memory", include_str!("../../examples/hdl/12-memory.typort")),
        ("14-arithmetic-extra", include_str!("../../examples/hdl/14-arithmetic-extra.typort")),
        ("15-inout", include_str!("../../examples/hdl/15-inout.typort")),
        ("16-counter", include_str!("../../examples/hdl/16-counter.typort")),
        ("17-output-reg", include_str!("../../examples/hdl/17-output-reg.typort")),
    ];
    let _ = run_with_prelude("def warm: Nat = 0");
    let mut out = String::new();
    for (name, input) in files {
        let start = std::time::Instant::now();
        match run_with_prelude(input) {
            Ok(o) => out.push_str(&format!("T_{}: {:?}\n", name, start.elapsed())),
            Err(e) => out.push_str(&format!("T_{}_ERR: {}\n", name, e.0.data)),
        }
    }
    std::fs::write("probe-out.txt", out).unwrap();
}

// ── example 13: adder tree with width proof ──
// The example file is elaborated as a whole (like the other hdl examples);
// the proof chain inside adder_tree (calc + .cast) must type-check during
// elaboration, and the runtime prints must show the expected widths.

// 2026-12-22: L13a 是 typed-core 验证的唯一口径（docs §22）。Reference 的 Nat 参数冻结
// 旧 bug 会在 +^/widenOne 的 typed 路径上悬垂（ctx=0 lvl=0 DanglingLevel），故本测改用 L13a。
#[cfg(not(feature = "l13-twin"))]
#[test]
fn example_13_adder_tree() {
    let input = include_str!("../../examples/hdl/13-adder-tree.typort");
    let output = crate::L13a_hybrid::prelude::run_with_full_prelude(input, 0)
        .expect("examples/hdl/13-adder-tree.typort must elaborate under L13a full prelude");
    assert!(output.contains("module adderTree8"), "expected module header, got: {}", output);
    assert!(output.contains("wire [10:0] sum"), "expected [10:0] sum (8 + log2Up 8 = 11), got: {}", output);
    assert!(output.contains("wire [17:0] sum"), "expected [17:0] sum (16 + log2Up 4 = 18), got: {}", output);
    assert!(output.contains("wire [9:0] sum"), "expected [9:0] sum (8 + log2Up 3 = 10), got: {}", output);
    assert!(output.contains("\n11\n"), "expected log2Up print 11, got: {}", output);
    assert!(output.contains("\n18\n"), "expected log2Up print 18, got: {}", output);
    assert!(output.contains("\n10\n"), "expected log2Up print 10, got: {}", output);
}

// Regression: constructor-headed field projections must reduce in `force`.
// `m1.create[8].tree.data` has type `Vec[ModuleDef] num` whose index used to
// stay the stuck `Val::Obj(ModuleTree.mk(1, ...), num)` (force only re-projected
// when forcing the receiver *changed* it).  Typed-core values embed the class
// Nat-parameter as a Rigid level, so solving the implicit `v` of
// `headModuleDef` hit a rename scope error (`can't unify ..., expected
// Vec[ModuleDef] ?v, find ...(ModuleTree.mk(...).num)`).  The projection now
// reduces to `1` before unification.
#[test]
fn head_module_def_after_typed_core_field_projection() {
    let src = r#"
module m1[w: Nat] {
    input a = UInt[w]
    output y = UInt[w]
    y := a + a
}
def bt(): ModuleDef =
    let t = m1.create[8].tree;
    headModuleDef(t.data)
println(bt().expr_num)
"#;
    let out = run_with_prelude(src).unwrap();
    println!("{}", out);
    assert!(out.contains("\n3\n"), "expected expr_num 3, got: {}", out);
}
