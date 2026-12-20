//! Edge regressions for the HDL typed core:
//!   - parameterized-width modules must not leak a dangling width into typed
//!     operators (`+`, `<`, `==`, `apply`, `msb`, `slice`, `resize`), and the
//!     generated Verilog keeps the legacy shapes (docs/hdl-typed-core-engine-issues.md issue B);
//!   - concrete `bitsAdd`/`bitsSub`/`bitsBitAt`/`bitsSlice`/`concatBits`/
//!     `resizeUBits` theorems close by `rfl` on BOTH engines (design doc §17-§19);
//!     all inputs are structural `Vec[Boolean]` values, so the proofs do not
//!     depend on Nat-primitive normalization agreeing between engines.
//!
//! Run: cargo test --test hdl_typed_core_edge_tests -- --nocapture
//!
//! Each test re-executes this test binary for its own body in a child process.
//! The Typort `module` macro and prelude loading touch process-wide parser/
//! elaborator state, so keeping each end-to-end run in its own process mirrors
//! the existing isolated-process test pattern and avoids cross-test leakage.

use std::process::Command;
use std::sync::Mutex;

use elaboration_zoo_lsp::client::ClientLike;
use elaboration_zoo_lsp::{Backend, Engine};
use lsp_types::{Diagnostic, DiagnosticSeverity, MessageType, Url};

const CHILD_ENV: &str = "HDL_TYPED_CORE_EDGE_CHILD";

fn run_isolated(test_name: &str) {
    let exe = std::env::current_exe().expect("current test executable");
    let out = Command::new(&exe)
        .args(["--exact", test_name, "--nocapture", "--test-threads=1"])
        .env(CHILD_ENV, "1")
        .output()
        .unwrap_or_else(|e| panic!("failed to spawn child test `{test_name}`: {e}"));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    print!("{stdout}");
    eprint!("{stderr}");
    assert!(
        out.status.success(),
        "isolated child `{test_name}` failed with status {}\n--- stdout ---\n{stdout}\n--- stderr ---\n{stderr}",
        out.status
    );
}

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

/// Drive the real Backend path for one engine and collect ERROR and INFORMATION
/// diagnostics for the analysed file. Warnings (e.g. the Reference engine's
/// HDL004/HDL042 notices on a parameterized module) are intentionally ignored.
fn analyze(engine: Engine, src: &str, tag: &str) -> (Vec<String>, Vec<String>) {
    let b = Backend::new_with_engine(CapturingClient::default(), engine);
    b.load_prelude();
    let uri = Url::parse(&format!("file:///{tag}.typort")).unwrap();
    b.process_file(&uri, src, Some(1));
    let diags = b.client.diagnostics.lock().unwrap();
    let mut errors = Vec::new();
    let mut infos = Vec::new();
    for (_, ds) in diags.iter().filter(|(u, _)| u == &uri) {
        for d in ds {
            match d.severity {
                Some(DiagnosticSeverity::ERROR) | None => errors.push(d.message.clone()),
                Some(DiagnosticSeverity::INFORMATION) => infos.push(d.message.clone()),
                _ => {}
            }
        }
    }
    (errors, infos)
}

const PARAM_EDGE_SRC: &str = r#"
module edgeParam[w: Nat] {
    input a = UInt[w]
    input x = UInt[w]
    output y = UInt[w]
    output lt = Bool
    output eq = Bool
    output b0 = Bool
    output bm = Bool
    output sl = UInt[4]
    output z = UInt[12]
    output zr = UInt[w + 4]
    output t = UInt[4]
    y := a + x
    lt := a < x
    eq := a == x
    b0 := a.apply[0]
    bm := a.msb
    sl := a.slice[3, 0]
    z := a.resize[12]
    zr := a.resize[w + 4]
    t := a.resize[4]
}
println(moduleTreeVL(edgeParam.create[8].tree))
"#;

fn assert_verilog_shape(label: &str, text: &str) {
    for frag in [
        "module edgeParam (",
        "input wire [7:0] a,",
        "output wire [7:0] y,",
        "output wire [3:0] sl,",
        "output wire [11:0] z,",
        "output wire [11:0] zr,",
        "output wire [3:0] t",
        "assign y = (a + x);",
        "assign lt = (a < x);",
        "assign eq = (a == x);",
        "assign b0 = a[0];",
        "assign bm = a[7];",
        "assign sl = a[3:0];",
        "assign z = a;",
        "assign zr = a;",
        "assign t = a;",
    ] {
        assert!(
            text.contains(frag),
            "{label}: missing generated-Verilog fragment {frag:?} in:\n{text}"
        );
    }
    assert_eq!(
        text.matches("assign ").count(),
        9,
        "{label}: expected 9 assign statements in:\n{text}"
    );
}

#[test]
fn parameterized_width_operators_keep_verilog_shape_on_both_engines() {
    const TEST: &str = "parameterized_width_operators_keep_verilog_shape_on_both_engines";
    if std::env::var_os(CHILD_ENV).is_none() {
        run_isolated(TEST);
        return;
    }

    // L13a full-prelude runner: must elaborate and keep every legacy Verilog shape.
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(PARAM_EDGE_SRC, 0)
        .expect("parameterized-width typed operators must elaborate under L13a");
    assert_verilog_shape("L13a full prelude", &out);

    // Both engines through the real Backend: no ERROR diagnostics, and the
    // println INFORMATION carries the same Verilog.
    for engine in [Engine::L13a, Engine::Reference] {
        let (errors, infos) = analyze(engine, PARAM_EDGE_SRC, "edge_param_ops");
        assert!(errors.is_empty(), "{engine:?} reported errors: {errors:?}");
        assert_eq!(
            infos.len(),
            1,
            "{engine:?}: expected one println (module text), got {infos:?}"
        );
        assert_verilog_shape(&format!("{engine:?} backend"), &infos[0]);
    }
}

const STRUCT_SRC: &str = r#"
// Structural bit-vector helpers: no Nat arithmetic is used to build the inputs.
def bits8(b0: Boolean, b1: Boolean, b2: Boolean, b3: Boolean, b4: Boolean, b5: Boolean, b6: Boolean, b7: Boolean): Vec[Boolean] 8 =
    cons(b0, cons(b1, cons(b2, cons(b3, cons(b4, cons(b5, cons(b6, cons(b7, nil))))))))
def bits6(b0: Boolean, b1: Boolean, b2: Boolean, b3: Boolean, b4: Boolean, b5: Boolean): Vec[Boolean] 6 =
    cons(b0, cons(b1, cons(b2, cons(b3, cons(b4, cons(b5, nil))))))
def bits4(b0: Boolean, b1: Boolean, b2: Boolean, b3: Boolean): Vec[Boolean] 4 =
    cons(b0, cons(b1, cons(b2, cons(b3, nil))))
def bits2(b0: Boolean, b1: Boolean): Vec[Boolean] 2 =
    cons(b0, cons(b1, nil))
def bits1(b0: Boolean): Vec[Boolean] 1 = cons(b0, nil)

// LSB-first concrete vectors.
def v200: Vec[Boolean] 8 = bits8(false, false, false, true, false, false, true, true)
def v100: Vec[Boolean] 8 = bits8(false, false, true, false, false, true, true, false)
def v44: Vec[Boolean] 8 = bits8(false, false, true, true, false, true, false, false)
def v156: Vec[Boolean] 8 = bits8(false, false, true, true, true, false, false, true)
def v255: Vec[Boolean] 8 = bits8(true, true, true, true, true, true, true, true)
def v1: Vec[Boolean] 8 = bits8(true, false, false, false, false, false, false, false)
def v0: Vec[Boolean] 8 = bits8(false, false, false, false, false, false, false, false)

// bitsAdd / bitsSub: wrap-around, carry, and borrow.
def add200_100_ok: Eq (bitsAdd v200 v100) v44 = rfl
def add_wrap_ok: Eq (bitsAdd v255 v1) v0 = rfl
def sub_borrow_ok: Eq (bitsSub v100 v200) v156 = rfl
def sub_zero_one_ok: Eq (bitsSub v0 v1) v255 = rfl

// bitsBitAt: low bit, middle bit, MSB, and the total out-of-range fallback.
def bit_at_3_ok: Eq (bitsBitAt v200 3) true = rfl
def bit_at_7_ok: Eq (bitsBitAt v200 7) true = rfl
def bit_at_0_ok: Eq (bitsBitAt v200 0) false = rfl
def bit_oob_ok: Eq (bitsBitAt v200 8) false = rfl

// bitsSlice: upper, lower, and single-bit (hi == lo) slices; LSB-first result.
def slice_hi_ok: Eq (bitsSlice v200 7 4) (bits4(false, false, true, true)) = rfl
def slice_lo_ok: Eq (bitsSlice v200 3 0) (bits4(false, false, false, true)) = rfl
def slice_single_ok: Eq (bitsSlice v200 6 6) (bits1(true)) = rfl

// concatBits: left operand is the high part, right is the low part (4 + 2 = 6).
def concat_mixed_ok: Eq (concatBits (bits4(true, false, true, false)) (bits2(false, true))) (bits6(false, true, true, false, true, false)) = rfl

// resizeUBits: zero-extension, truncation to the low bits, and same-width identity.
def resize_ext_ok: Eq (resizeUBits (bits4(true, false, true, false)) 8) (bits8(true, false, true, false, false, false, false, false)) = rfl
def resize_trunc_ok: Eq (resizeUBits v200 4) (bits4(false, false, false, true)) = rfl
def resize_same_ok: Eq (resizeUBits v200 8) v200 = rfl

println(add200_100_ok)
println(add_wrap_ok)
println(sub_borrow_ok)
println(sub_zero_one_ok)
println(bit_at_3_ok)
println(bit_at_7_ok)
println(bit_at_0_ok)
println(bit_oob_ok)
println(slice_hi_ok)
println(slice_lo_ok)
println(slice_single_ok)
println(concat_mixed_ok)
println(resize_ext_ok)
println(resize_trunc_ok)
println(resize_same_ok)
"#;

fn assert_proof_lines(label: &str, lines: &[String]) {
    assert_eq!(
        lines.len(),
        15,
        "{label}: expected 15 proof outputs, got {}: {lines:?}",
        lines.len()
    );
    for (i, line) in lines.iter().enumerate() {
        assert!(
            line.starts_with("Eq[") && line.contains("::refl("),
            "{label}: output #{i} is not a refl proof: {line}"
        );
    }
    let vec_proofs = lines.iter().filter(|l| l.starts_with("Eq[Vec[Boolean]")).count();
    assert_eq!(vec_proofs, 11, "{label}: expected 11 vector proofs, got {lines:?}");
    let true_proofs = lines
        .iter()
        .filter(|l| l.trim() == "Eq[Boolean]::refl(Boolean::true)")
        .count();
    assert_eq!(true_proofs, 2, "{label}: expected two true proofs, got {lines:?}");
    let false_proofs = lines
        .iter()
        .filter(|l| l.trim() == "Eq[Boolean]::refl(Boolean::false)")
        .count();
    assert_eq!(false_proofs, 2, "{label}: expected two false proofs, got {lines:?}");
}

#[test]
fn concrete_bit_vector_proofs_hold_on_both_engines() {
    const TEST: &str = "concrete_bit_vector_proofs_hold_on_both_engines";
    if std::env::var_os(CHILD_ENV).is_none() {
        run_isolated(TEST);
        return;
    }

    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(STRUCT_SRC, 0)
        .expect("concrete structural bit-vector theorems must elaborate under L13a");
    let out_lines: Vec<String> = out.lines().map(str::to_owned).collect();
    assert_proof_lines("L13a full prelude", &out_lines);

    for engine in [Engine::L13a, Engine::Reference] {
        let (errors, infos) = analyze(engine, STRUCT_SRC, "edge_struct_bits");
        assert!(errors.is_empty(), "{engine:?} reported errors: {errors:?}");
        assert_proof_lines(&format!("{engine:?} backend"), &infos);
    }
}
