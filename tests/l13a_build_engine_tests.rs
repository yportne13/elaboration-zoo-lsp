//! Regression: `typort build` on the L13a engine must emit Verilog instead of
//! tripping the `lvl2ix` invariant guard.
//!
//! Bug record: docs/l13a-build-lvl2ix-bug-report.md (expert report) and
//! docs/l13-dangling-typed-struct.md (§2026-12-24).
//!
//! Root cause (measured 2026-12-24): checking a def body evaluates the
//! effectful builtins it contains (`create_global` / `change_mutable*` / the
//! HDL design registration) with the def parameters bound as **rigids**, and
//! those writes used to persist in the global store. `registerModuleTree`s
//! body check therefore stored a `ModuleRegistry` whose entries were stuck
//! projections over `Rigid(0)`; emit_design appended
//! `println(designVL(top.create.tree))` then quoted that record at level 0 and
//! the guard fired.
//!
//! The fix makes declaration-time checking throwaway w.r.t. the global store:
//! `Infer::check_globals_snapshot` / `check_globals_restore` discard the writes
//! made while checking a def body, a class field value and the declaration-time
//! module self-check, keeping only the checker channels `CHECK_KEEP_GLOBALS`
//! (`CheckIssues` = reported diagnostics, `ModuleSigs` = HDL042 round history).
//!
//! This test drives the real CLI in a subprocess so `TYPORT_LSP_ENGINE=l13a`
//! cannot leak into tests running in parallel (no `std::env::set_var`).
//! Runtime: ~1 s in the test profile (measured after the fix; the pre-fix run
//! measured ~88 s, most of it spent walking the polluted design record).

use std::path::{Path, PathBuf};
use std::process::Command;

fn typort_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_typort"))
}

fn unique_project_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("typort-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).expect("create project dir");
    dir
}

fn write_project(dir: &Path, source: &str) {
    let toml = r#"[project]
name = "demo"
top = "smoke"
"#;
    std::fs::write(dir.join("Typort.toml"), toml).expect("write Typort.toml");
    std::fs::write(dir.join("src/smoke.typort"), source).expect("write smoke.typort");
}

#[test]
fn l13a_build_of_trivial_module_emits_verilog_without_lvl2ix() {
    let dir = unique_project_dir("l13a-build-repro");
    let source = r#"module smoke {
    input a = UInt[8]
    output y = UInt[8]
    y := a
}
"#;
    write_project(&dir, source);

    let out = Command::new(typort_bin())
        .current_dir(&dir)
        .arg("build")
        .env("TYPORT_LSP_ENGINE", "l13a")
        .output()
        .expect("spawn typort build");
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();

    assert!(
        out.status.success(),
        "`typort build` failed on the L13a engine: status={:?} | stdout: {} | stderr: {}",
        out.status, stdout, stderr
    );
    assert!(
        !stderr.contains("lvl2ix"),
        "`lvl2ix` invariant fired during L13a build: {stderr}"
    );
    assert!(
        !stderr.contains("panicked"),
        "panic during L13a build: {stderr}"
    );
    assert!(
        stderr.trim().is_empty(),
        "unexpected stderr on a clean L13a build: {stderr}"
    );

    let verilog_path = dir.join("target_typort/smoke.v");
    let verilog = std::fs::read_to_string(&verilog_path)
        .unwrap_or_else(|e| panic!("read {}: {e}", verilog_path.display()));
    assert!(
        verilog.contains("module smoke"),
        "missing `module smoke` in emitted Verilog: {verilog}"
    );
    assert!(
        verilog.contains("assign y = a"),
        "missing `assign y = a` in emitted Verilog: {verilog}"
    );
    assert!(
        !verilog.contains("ModuleDef") && !verilog.contains("match "),
        "emitted Verilog still contains un-normalised source terms: {verilog}"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

// ----------------------------------------------------------------------------
// Same module name at two different GROUND widths: explicit emit refusal.
//
// Before this regression the design-wide ModuleRegistry deduped by NAME
// (first-wins), ModuleDef carried no parameter signature, and the second
// instantiation silently tied 16-bit nets to the 8-bit ports of the single
// emitted `module m` - `exit code 0`, no diagnostic (L13a and Reference
// identical; docs/param-width-root-fix-analysis.md §11). The prelude now
// records a per-name ground declaration signature at the registerModuleTree
// funnel and designWidthGuard refuses the whole design before any file is
// written.
// ----------------------------------------------------------------------------

const TWO_WIDTH_SRC: &str = r#"module m[w: Nat] {
    input a = UInt[w]
    output y = UInt[w]
    y := a
}
module topTwo {
    input a8 = UInt[8]
    input a16 = UInt[16]
    output y8 = UInt[8]
    output y16 = UInt[16]
    let u8 = m.create[8]
    let u16 = m.create[16]
    u8.a := a8
    u16.a := a16
    y8 := u8.y
    y16 := u16.y
}
"#;

/// The emitted text of a one-width parameterised design, pinned to the
/// pre-fix output: the conflict record must never perturb a legitimate build.
const PARAM_ADDER_EXPECTED: &str = r#"module topWithAdder (
  input wire [7:0] a,
  input wire [7:0] b,
  output wire [8:0] sum
);
  myAdder _adder (.a(a), .b(b), .sum(sum));
endmodule
module myAdder (
  input wire [7:0] a,
  input wire [7:0] b,
  output wire [8:0] sum
);
  assign sum = ({1'b0, a} + {1'b0, b});
endmodule
"#;

/// Run the real `typort` binary with an explicit L13a engine.
///
/// In-process `emit::emit_verilog` builds its backend with `Engine::from_env`,
/// whose bare-`cargo test` default is the (sealed) Reference engine - it trips
/// `lvl2ix`/DanglingLevel on these typed module designs. The CLI with
/// `TYPORT_LSP_ENGINE=l13a` is the path `typort build` actually uses.
fn run_typort_l13a(dir: &Path, args: &[&str]) -> std::process::Output {
    Command::new(typort_bin())
        .current_dir(dir)
        .args(args)
        .env("TYPORT_LSP_ENGINE", "l13a")
        .output()
        .expect("spawn typort")
}

fn combined_output(out: &std::process::Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}
#[test]
fn l13a_emit_refuses_two_width_instantiations_of_one_module_name() {
    let dir = unique_project_dir("l13a-width-conflict-emit");
    std::fs::write(dir.join("src/top.typort"), TWO_WIDTH_SRC).expect("write top.typort");
    let out = run_typort_l13a(&dir, &["emit", "src/top.typort", "--top", "topTwo"]);
    let combined = combined_output(&out);
    assert!(
        !out.status.success(),
        "a design that reuses one module name at two ground widths must be refused: {combined}"
    );
    assert!(
        combined.contains("refusing to emit Verilog"),
        "the refusal must come from the emit width guard: {combined}"
    );
    assert!(
        combined.contains("module m is instantiated at different widths"),
        "the refusal must name the colliding module: {combined}"
    );
    assert!(combined.contains("[7:0 a"), "the 8-bit signature must be quoted: {combined}");
    assert!(combined.contains("[15:0 a"), "the 16-bit signature must be quoted: {combined}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn l13a_build_refuses_two_width_instantiations_and_writes_nothing() {
    let dir = unique_project_dir("l13a-width-conflict");
    let toml = "[project]\nname = \"demo\"\ntop = \"topTwo\"\n";
    std::fs::write(dir.join("Typort.toml"), toml).expect("write Typort.toml");
    std::fs::write(dir.join("src/top.typort"), TWO_WIDTH_SRC).expect("write top.typort");

    let out = run_typort_l13a(&dir, &["build"]);
    let combined = combined_output(&out);
    assert!(
        !out.status.success(),
        "two-width build must exit non-zero (a silent truncating emit is the bug): {combined}"
    );
    assert!(
        combined.contains("refusing to emit Verilog"),
        "missing the emit refusal line: {combined}"
    );
    assert!(
        combined.contains("module m is instantiated at different widths"),
        "missing the named width conflict: {combined}"
    );
    // run_build creates the target dir before emit; a refusal must leave it empty
    // (no .v, no manifest, no filelist).
    let target = dir.join("target_typort");
    let entries: Vec<_> = std::fs::read_dir(&target)
        .expect("target_typort must exist (created before emit)")
        .collect();
    assert!(
        entries.is_empty(),
        "refused build wrote files: {:?}",
        entries.into_iter().filter_map(|e| e.ok().map(|x| x.file_name())).collect::<Vec<_>>()
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn l13a_emit_of_one_width_parameterized_adder_is_byte_identical() {
    let src = r#"module myAdder[w: Nat]
    input a = UInt[w]
    input b = UInt[w]
    output sum = UInt[w + 1]
{
    sum := a +^ b
}
module topWithAdder {
    input a = UInt[8]
    input b = UInt[8]
    output sum = UInt[9]
    let _adder = myAdder.create[8]
    _adder.a := a
    _adder.b := b
    sum := _adder.sum
}
"#;
    let dir = unique_project_dir("l13a-param-adder-one-width");
    std::fs::write(dir.join("src/adder.typort"), src).expect("write adder.typort");
    let out = run_typort_l13a(&dir, &["emit", "src/adder.typort", "--top", "topWithAdder"]);
    let combined = combined_output(&out);
    assert!(out.status.success(), "single-width parameterised design must emit: {combined}");
    assert!(
        out.stderr.is_empty(),
        "unexpected stderr on a clean single-width emit: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        PARAM_ADDER_EXPECTED,
        "single-width parameterised output changed (legacy printer text is the reference)"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn l13a_emit_of_two_same_width_instances_stays_single_signature() {
    // Idempotence: a legitimate design with the same name instantiated twice at
    // the SAME width must not be reported as a width conflict.
    let src = r#"module m[w: Nat] {
    input a = UInt[w]
    output y = UInt[w]
    y := a
}
module topSame2 {
    input a = UInt[8]
    output y = UInt[8]
    output z = UInt[8]
    let u = m.create[8]
    let v = m.create[8]
    u.a := a
    v.a := a
    y := u.y
    z := v.y
}
"#;
    let dir = unique_project_dir("l13a-same-width-twice");
    std::fs::write(dir.join("src/same2.typort"), src).expect("write same2.typort");
    let out = run_typort_l13a(&dir, &["emit", "src/same2.typort", "--top", "topSame2"]);
    let combined = combined_output(&out);
    assert!(out.status.success(), "two instances at the same width are legitimate: {combined}");
    let verilog = String::from_utf8_lossy(&out.stdout);
    assert_eq!(verilog.matches("m u (.a(a), .y(y));").count(), 1, "missing u instance: {verilog}");
    assert_eq!(verilog.matches("m v (.a(a), .y(z));").count(), 1, "missing v instance: {verilog}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn l13a_emit_of_mixed_literal_and_param_widths_is_not_a_false_conflict() {
    // Rollback probe (task-42): the declaration-time self-check reproduces a
    // module body with class parameters bound as Rigid, so a mixed literal/
    // parameter module yields a PARTIAL signature there. Those writes are
    // discarded by check_globals_snapshot/restore; if they leaked, this
    // single-instantiation design would be refused against its own runtime
    // signature.
    let src = r#"module mixed[w: Nat] {
    input a = UInt[w]
    input c = UInt[8]
    output o = UInt[w]
    output d = UInt[8]
    o := a
    d := c
}
module topMixed {
    input a = UInt[8]
    input c = UInt[8]
    output o = UInt[8]
    output d = UInt[8]
    let u = mixed.create[8]
    u.a := a
    u.c := c
    o := u.o
    d := u.d
}
"#;
    let dir = unique_project_dir("l13a-mixed-width-one-instance");
    std::fs::write(dir.join("src/mixed.typort"), src).expect("write mixed.typort");
    let out = run_typort_l13a(&dir, &["emit", "src/mixed.typort", "--top", "topMixed"]);
    let combined = combined_output(&out);
    assert!(out.status.success(), "a single-instantiation mixed-width module must keep emitting: {combined}");
    let verilog = String::from_utf8_lossy(&out.stdout);
    assert!(verilog.contains("input wire [7:0] a"), "param port width lost: {verilog}");
    assert!(verilog.contains("input wire [7:0] c"), "literal port width lost: {verilog}");
    assert!(verilog.contains("mixed u (.a(a), .c(c), .o(o), .d(d));"), "instance line missing: {verilog}");
    let _ = std::fs::remove_dir_all(&dir);
}
