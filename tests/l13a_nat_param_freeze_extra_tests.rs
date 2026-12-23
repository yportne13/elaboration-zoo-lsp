//! Extra adversarial regression tests for the L13a Nat type-parameter freeze fix.
//!
//! These complement `tests/l13a_nat_param_freeze_tests.rs` (the four minimal repro
//! contracts + adder-tree golden). The goal here is to show the fix is a general
//! trait-meta abstraction, not a special case for `(a + a) + a` at width 8:
//! nested generic defs, several operator trait dictionaries (Add/Compare/Equal),
//! casts, SInt/Bits chains, a parameterized module with regNext and `create[8]`,
//! pure-Typort Box/Sz at several widths, a Boolean-returning multi-method trait
//! with two impls, and a lvl>0 scenario that used to be silently mis-typed
//! (baseline prints `UInt[x]` instead of panicking).
//!
//! The claims and measurements (including the pre-fix baseline comparison) are
//! written up in `docs/l13a-nat-param-freeze-verify.md`.

use std::panic::AssertUnwindSafe;
use std::sync::Mutex;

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

fn panic_message(payload: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_owned()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "<non-string panic payload>".to_owned()
    }
}

/// Run the L13a full-prelude driver, turning a panic into a readable failure.
fn l13a_output(src: &str) -> String {
    match std::panic::catch_unwind(AssertUnwindSafe(|| {
        elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(src, 0)
    })) {
        Ok(Ok(out)) => out,
        Ok(Err(e)) => panic!("L13a returned Err instead of output: {}", e.0),
        Err(payload) => panic!(
            "L13a panicked while elaborating (lvl2ix Nat-param freeze symptom): {}",
            panic_message(payload)
        ),
    }
}

/// The real L13a LSP path (`Engine::L13a`) diagnostics for `src`: returns
/// (ERROR messages, WARNING messages).
fn l13a_diagnostics(src: &str) -> (Vec<String>, Vec<String>) {
    let uri = Url::parse("file:///l13a_nat_param_freeze_extra.typort").unwrap();
    let backend = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    backend.load_prelude();
    let result = std::panic::catch_unwind(AssertUnwindSafe(|| {
        backend.process_file(&uri, src, Some(1));
    }));
    if let Err(payload) = result {
        panic!(
            "L13a Backend::process_file panicked instead of publishing a diagnostic: {}",
            panic_message(payload)
        );
    }
    let captured = backend.client.diagnostics.lock().unwrap();
    let mut errors = Vec::new();
    let mut warnings = Vec::new();
    for (u, ds) in captured.iter().filter(|(u, _)| u == &uri) {
        let _ = u;
        for d in ds {
            match d.severity {
                Some(DiagnosticSeverity::ERROR) | None => errors.push(d.message.clone()),
                Some(DiagnosticSeverity::WARNING) => warnings.push(d.message.clone()),
                _ => {}
            }
        }
    }
    (errors, warnings)
}

fn assert_no_error_diagnostics(src: &str, label: &str) -> Vec<String> {
    let (errors, warnings) = l13a_diagnostics(src);
    assert!(
        errors.is_empty(),
        "{label}: L13a reported ERROR diagnostics: {errors:?}"
    );
    warnings
}

fn assert_no_meta_leak(out: &str, label: &str) {
    assert!(
        !out.contains('?'),
        "{label}: a dangling elaboration meta leaked: {out}"
    );
}

// ============================================================
// 1. Nested generic defs + several operator trait dictionaries
// ============================================================
// inner (Add) is called from outer (Add) at two widths in the same file; cmp
// uses Compare (<), Equal (===) and Bool &&/|| on the comparison results.
// Expected ubAdd count: inner = 2, outer = 2*2 + 2 = 6 (both instantiations).
const NESTED_GENERIC: &str = r#"def inner[w: Nat](a: UInt[w], b: UInt[w]): UInt[w] = (a + b) + 1
def outer[w: Nat](a: UInt[w], b: UInt[w]): UInt[w] = (inner(a, b) + inner(b, a)) + 2
def cmp[w: Nat](a: UInt[w], b: UInt[w]): Bool = ((a < b) && (a === b)) || (b < a)
println(outer[12] (UInt.mk(None, literal(0)), UInt.mk(None, literal(0))))
println(outer[5] (UInt.mk(None, literal(0)), UInt.mk(None, literal(0))))
println(cmp[12] (UInt.mk(None, literal(0)), UInt.mk(None, literal(0))))
println(cmp[5] (UInt.mk(None, literal(0)), UInt.mk(None, literal(0))))
"#;

#[test]
fn nested_generic_defs_and_several_trait_dictionaries_instantiate_at_each_width() {
    let out = l13a_output(NESTED_GENERIC);
    let ls: Vec<&str> = out.lines().collect();
    assert_eq!(ls.len(), 4, "expected two widths x (outer, cmp): {out}");
    for (i, w) in [(0usize, 12usize), (1, 5)] {
        let line = ls[i];
        assert!(
            line.starts_with(&format!("UInt[{w}]::UInt.mk(")),
            "outer[{w}] must print an instantiated UInt[{w}] value: {line}"
        );
        assert_eq!(
            line.matches("UBinOp::ubAdd").count(),
            6,
            "outer[{w}] must lower all 6 adds of inner/outer (got): {line}"
        );
        assert!(
            line.contains(&format!("hBits({w})")),
            "outer[{w}] has wrong width: {line}"
        );
    }

    for (i, w) in [(2usize, 12usize), (3, 5)] {
        let line = ls[i];
        assert!(
            line.starts_with("Bool::Bool.mk("),
            "cmp[{w}] must return Bool: {line}"
        );
        assert!(
            line.contains(&format!("eUCmp([{w}]")),
            "cmp[{w}] lt width: {line}"
        );
        assert!(
            line.contains("UCmpOp::ucLt"),
            "cmp[{w}] lost the < comparison: {line}"
        );
        assert!(
            line.contains("eAnd("),
            "cmp[{w}] lost the && on Bool results: {line}"
        );
        assert!(
            line.contains("eOr("),
            "cmp[{w}] lost the || on Bool results: {line}"
        );
        assert!(
            line.contains("eEq("),
            "cmp[{w}] lost the === comparison: {line}"
        );
    }
    assert_no_meta_leak(&out, "nested generic defs");
}

// ============================================================
// 2. Casts + UInt/SInt/Bits chains across widths
// ============================================================
const CAST_CHAINS: &str = r#"def cast[w: Nat](a: SInt[w], b: UInt[w]): UInt[w] = (a.asUInt + a.asUInt) + b
def schain[w: Nat](a: SInt[w], b: SInt[w]): SInt[w] = (a + 1) + b
def bchain[w: Nat](a: Bits[w], b: Bits[w]): Bits[w] = ((a ^ b) & a) | (b ^ a)
println(cast[16] (SInt.mk(None, literal(0)), UInt.mk(None, literal(0))))
println(schain[16] (SInt.mk(None, literal(0)), SInt.mk(None, literal(0))))
println(bchain[16] (Bits.mk(None, literal(0)), Bits.mk(None, literal(0))))
"#;

#[test]
fn casts_and_uint_sint_bits_chains_keep_the_instantiated_width() {
    let out = l13a_output(CAST_CHAINS);
    let ls: Vec<&str> = out.lines().collect();
    assert_eq!(ls.len(), 3, "expected three println lines: {out}");

    let cast = ls[0];
    assert!(
        cast.starts_with("UInt[16]::UInt.mk("),
        "cast result: {cast}"
    );
    assert_eq!(
        cast.matches("UBinOp::ubAdd").count(),
        2,
        "cast chain adds: {cast}"
    );
    assert_eq!(
        cast.matches("eSIntToBits([16]").count(),
        2,
        "both asUInt casts at width 16: {cast}"
    );
    assert!(cast.contains("hBits(16)"), "cast chain width: {cast}");

    let s = ls[1];
    assert!(
        s.starts_with("SInt[16]::SInt.mk("),
        "sint chain result: {s}"
    );
    assert_eq!(
        s.matches("SBinOp::sbAdd").count(),
        2,
        "sint chain adds: {s}"
    );
    assert!(s.contains("hSInt(16)"), "sint chain width: {s}");

    let b = ls[2];
    assert!(
        b.starts_with("Bits[16]::Bits.mk("),
        "bits chain result: {b}"
    );
    // 2026-12-23: Bits 的 `^ & | ^` 链现在进 typed core（`eUBin` + `eBitsLit`），
    // 不再是 4 个 legacy `Expr::binary`。这条把**更强的**形状钉住：算子种类 + 宽度一致。
    assert_eq!(
        b.matches("Expr::binary").count(),
        0,
        "bits chain must be typed, not legacy binary: {b}"
    );
    assert_eq!(b.matches("UBinOp::ubXor").count(), 2, "bits xor twice: {b}");
    assert_eq!(b.matches("UBinOp::ubAnd").count(), 1, "bits and: {b}");
    assert_eq!(b.matches("UBinOp::ubOr").count(), 1, "bits or: {b}");
    assert!(
        b.matches("hBits(16)").count() >= 1 && b.matches("[16]").count() >= 4,
        "bits chain keeps width 16 everywhere: {b}"
    );
    assert_no_meta_leak(&out, "cast/sint/bits chains");
}

// ============================================================
// 3. Parameterized module: chain ops + regNext width + create[8]
// ============================================================
const PARAM_MODULE_CHAINS: &str = r#"module m[w: Nat] {
    input a = UInt[w]
    input b = UInt[w]
    input s = SInt[w]
    output y = UInt[w]
    output z = SInt[w]
    output f = Bool
    output r = UInt[w]
    let d = regNext(a)
    y := (a + 1) + 1
    z := (s + 1) + 1
    f := (a < b) && (a === b)
    r := d
}
println(moduleTreeVL(m.create[8].tree))
"#;

#[test]
fn parameterized_module_chain_ops_regnext_width_and_create8_output_are_correct() {
    let out = l13a_output(PARAM_MODULE_CHAINS);
    for frag in [
        "module m (",
        "  input wire [7:0] a,",
        "  input wire [7:0] b,",
        "  input wire signed [7:0] s,",
        "  output wire [7:0] y,",
        "  output wire signed [7:0] z,",
        "  output wire f,",
        "  output wire [7:0] r,",
        "  reg [7:0] d;",
        "  assign y = ((a + 1) + 1);",
        "  assign z = ((s + 8'sd1) + 8'sd1);",
        "  assign f = (($unsigned(a) < $unsigned(b)) && (a == b));",
        "  assign r = d;",
    ] {
        assert!(
            out.contains(frag),
            "missing generated-Verilog fragment {frag:?} in:\n{out}"
        );
    }
    assert!(
        !out.lines().any(|l| l == "  reg d;"),
        "regNext width froze to 1 bit: {out}"
    );
    assert!(
        !out.contains("HDL004"),
        "no HDL004 warning expected for this gate-closed source: {out}"
    );

    let warnings = assert_no_error_diagnostics(PARAM_MODULE_CHAINS, "parameterized module chains");
    assert!(
        !warnings.iter().any(|w| w.contains("HDL004")),
        "HDL004 warning diagnostic should be gone: {warnings:?}"
    );
}

// ============================================================
// 4. Pure Typort Box/Sz at several widths (no HDL UInt)
// ============================================================
const BOX_SZ_WIDTHS: &str = r#"struct Box[width: Nat] {
    n: Nat
}
trait Sz[T] {
    def sz: Nat
}
impl[w: Nat] Sz[Box[w]] for Box[w] {
    def sz: Nat = match w {
        case zero => zero
        case succ(k) => k
    }
}
def f[w: Nat](b: Box[w]): Nat = b.sz
def main: Nat = let b: Box[3] = Box.mk zero; f b
def main5: Nat = let b: Box[5] = Box.mk zero; f b
def main0: Nat = let b: Box[0] = Box.mk zero; f b
println(main)
println(main5)
println(main0)
"#;

#[test]
fn box_sz_pure_typort_returns_exact_nat_for_several_widths() {
    let out = l13a_output(BOX_SZ_WIDTHS);
    assert_eq!(
        out.trim(),
        "2\n4\n0",
        "Box[3].sz = 2, Box[5].sz = 4, Box[0].sz = 0 (not a leaked match): {out:?}"
    );
    assert_no_meta_leak(&out, "Box/Sz widths");
}

// ============================================================
// 5. Another trait dictionary: Boolean return, two methods, two impls
// ============================================================
// `Score` has a Boolean-returning method and a Nat-returning one; there are
// two impls (Box[w] and Nat). The two Box methods are called from separate
// generic defs: putting both trait-method calls in ONE expression is a
// pre-existing solver limitation (same failure on the baseline, see verify doc).
const SCORE_TRAIT: &str = r#"struct Box[width: Nat] {
    n: Nat
}
trait Score[T] {
    def good: Boolean
    def score: Nat
}
impl[w: Nat] Score[Box[w]] for Box[w] {
    def good: Boolean = match w {
        case zero => false
        case succ(k) => true
    }
    def score: Nat = match w {
        case zero => zero
        case succ(k) => k
    }
}
impl Score[Nat] for Nat {
    def good: Boolean = true
    def score: Nat = 9
}
def check_good[w: Nat](b: Box[w]): Boolean = b.good
def check_score[w: Nat](b: Box[w]): Nat = b.score
def main_good: Boolean = let b: Box[4] = Box.mk zero; check_good b
def main_score: Nat = let b: Box[4] = Box.mk zero; check_score b
def main_zero: Boolean = let b: Box[0] = Box.mk zero; check_good b
def main_one: Nat = let b: Box[1] = Box.mk zero; check_score b
println(main_good)
println(main_score)
println(main_zero)
println(main_one)
"#;

#[test]
fn boolean_returning_multi_method_trait_dicts_work_in_generic_context() {
    let out = l13a_output(SCORE_TRAIT);
    let ls: Vec<&str> = out.lines().collect();
    assert_eq!(
        ls,
        vec!["Boolean::true", "3", "Boolean::false", "0"],
        "Score[Box[4]]/Box[1]/Box[0] trait results: {out:?}"
    );
    assert_no_meta_leak(&out, "Score trait");
}

// ============================================================
// 6. lvl>0: the old bug was silently wrong (not a panic) here
// ============================================================
// `probe` binds an outer Nat at Lvl 0 and returns f[8](...). On the pre-fix
// baseline, `println(probe)` is Ok and prints `x => UInt[x]::...` (the frozen
// definition-context Rigid(0) is mistaken for the binder x), instead of
// panicking at lvl2ix. After the fix it prints UInt[8]. The second println
// applies probe to 3: baseline panics lvl2ix, fixed prints UInt[8].
const LVL_GT_ZERO: &str = r#"def f[w: Nat](a: UInt[w]): UInt[w] = (a + a) + a
def probe(x: Nat): UInt[8] = f[8] (UInt.mk(None, literal(0)))
println(probe)
println(probe 3)
"#;

#[test]
fn lvl_gt_zero_printing_generic_result_uses_the_instantiated_width_not_the_binder() {
    let out = l13a_output(LVL_GT_ZERO);
    let ls: Vec<&str> = out.lines().collect();
    assert_eq!(ls.len(), 2, "expected two println lines: {out}");
    assert!(
        ls[0].starts_with("x => UInt[8]::UInt.mk("),
        "printing probe must show the call-site width 8, not the binder: {}",
        ls[0]
    );
    assert!(
        !out.contains("UInt[x]"),
        "the outer binder shadowed the width (silent misalignment): {out}"
    );
    assert!(
        !out.contains("hBits(x)"),
        "the outer binder leaked into the HType width: {out}"
    );
    assert!(
        !out.contains("match x"),
        "a frozen width match was re-quoted against the binder: {out}"
    );
    assert!(
        ls[1].starts_with("UInt[8]::UInt.mk("),
        "probe 3 must still print the UInt[8] value: {}",
        ls[1]
    );
    assert!(
        !ls[1].starts_with("UInt[3]"),
        "probe 3 must not turn into UInt[3]: {}",
        ls[1]
    );
    assert_eq!(
        ls[0].matches("UBinOp::ubAdd").count(),
        2,
        "probe print adds: {}",
        ls[0]
    );
    assert_eq!(
        ls[1].matches("UBinOp::ubAdd").count(),
        2,
        "probe 3 adds: {}",
        ls[1]
    );
    assert_no_meta_leak(&out, "lvl>0 probe");
}
