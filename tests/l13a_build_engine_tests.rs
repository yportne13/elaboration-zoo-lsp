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
