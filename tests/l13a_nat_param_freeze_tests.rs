//! L13a regression for the Nat type-parameter freeze in typeclass instances.
//!
//! The scenarios below are the post-fix contract: they FAIL on HEAD
//! `d97c0df6` at the documented symptom (lvl2ix panic / leaked meta / 1-bit
//! regNext) and must turn green, without edits, once the freeze is fixed.
//! `adder_tree_example_output_unchanged` is a (currently passing) golden pin
//! that the fix must not disturb an existing generic adder-tree example.
//!
//! Background: docs/l13-typeclass-instance-nat-param-bug.md and
//! docs/l13a-nat-param-freeze-repro.md.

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

/// Run the full-prelude L13a driver, turning a panic into a readable failure.
///
/// `run_with_full_prelude` returns `Result<_, Error>` for elaboration errors,
/// but the lvl2ix panic is *not* an `Error`: it unwinds the calling test
/// thread (the `l13a` CLI's `catch_unwind` is what turns it into `Err(panic:
/// ...)`).  Catching it here lets the failure message name the freeze symptom
/// and lets the same test go on to the Backend diagnostics assertion after
/// the fix.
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

/// Diagnostics the L13a LSP entry point publishes for `src` (the real
/// `Engine::L13a` path, including its per-decl panic-to-ERROR conversion).
fn l13a_diagnostics(src: &str) -> Vec<Diagnostic> {
    let uri = Url::parse("file:///l13a_nat_param_freeze.typort").unwrap();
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
    captured
        .iter()
        .filter(|(u, _)| u == &uri)
        .flat_map(|(_, ds)| ds.iter())
        .cloned()
        .collect()
}

fn assert_no_error_diagnostics(src: &str, label: &str) -> Vec<Diagnostic> {
    let diags = l13a_diagnostics(src);
    let errors: Vec<&str> = diags
        .iter()
        .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
        .map(|d| d.message.as_str())
        .collect();
    assert!(
        errors.is_empty(),
        "{label}: L13a reported ERROR diagnostics: {errors:?}"
    );
    diags
}

/// Scenario 1: the two-line lvl2ix repro followed by a module-level use of the
/// same generic function; the module's generated Verilog is a stable assertion.
const LVL2IX_PLUS_MODULE: &str = r#"def f[w: Nat](a: UInt[w]): UInt[w] = (a + a) + a
println(f[8] (UInt.mk(None, literal(0))))

module lvl2ixMod[w: Nat] {
    input a = UInt[w]
    output y = UInt[w]
    y := f(a)
}
println(moduleTreeVL(lvl2ixMod.create[8].tree))
"#;

/// Scenario 2: generic `(a + 1) + 1` variant of the two-line lvl2ix repro.
const ADD_ONE_PLUS_MODULE: &str = r#"def f[w: Nat](a: UInt[w]): UInt[w] = (a + 1) + 1
println(f[8] (UInt.mk(None, literal(0))))

module plusOneMod[w: Nat] {
    input a = UInt[w]
    output y = UInt[w]
    y := f(a)
}
println(moduleTreeVL(plusOneMod.create[8].tree))
"#;

/// Scenario 3: pure Typort (no HDL UInt) Box/Sz instance Nat-parameter leak.
const BOX_SZ: &str = r#"struct Box[width: Nat] {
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
println(main)
"#;

/// Scenario 4: parameterized module + regNext (repro B).  The width must stay
/// `w` = 8 at the `newUIntRegNamed(name, w)` call inside the RegNext impl.
const PARAM_REG_NEXT: &str = r#"module m[w: Nat] {
    input a = UInt[w]
    output y = UInt[w]
    let d = regNext(a)
    y := d
}
println(moduleTreeVL(m.create[8].tree))
"#;

/// Scenario 5: the current L13a full-prelude output of
/// `examples/hdl/13-adder-tree.typort` (must be byte-identical after the fix).
const ADDER_TREE_GOLDEN: &str = r#"=== 13a: adderTree8 (8 x UInt[8] -> UInt[11]) ===
module adderTree8 (
  input wire [7:0] a0,
  input wire [7:0] a1,
  input wire [7:0] a2,
  input wire [7:0] a3,
  input wire [7:0] a4,
  input wire [7:0] a5,
  input wire [7:0] a6,
  input wire [7:0] a7,
  output wire [10:0] sum
);
  assign sum = ({1'b0, ({1'b0, ({1'b0, a0} + {1'b0, a1})} + {1'b0, ({1'b0, a2} + {1'b0, a3})})} + {1'b0, ({1'b0, ({1'b0, a4} + {1'b0, a5})} + {1'b0, ({1'b0, a6} + {1'b0, a7})})});
endmodule
=== 13b: adderTree4 (4 x UInt[16] -> UInt[18]) ===
module adderTree4 (
  input wire [15:0] b0,
  input wire [15:0] b1,
  input wire [15:0] b2,
  input wire [15:0] b3,
  output wire [17:0] sum
);
  assign sum = ({1'b0, ({1'b0, b0} + {1'b0, b1})} + {1'b0, ({1'b0, b2} + {1'b0, b3})});
endmodule
=== 13c: adderTree3 (3 x UInt[8] -> UInt[10], 奇数个元素) ===
module adderTree3 (
  input wire [7:0] c0,
  input wire [7:0] c1,
  input wire [7:0] c2,
  output wire [9:0] sum
);
  assign sum = ({1'b0, ({1'b0, c0} + {1'b0, c1})} + {1'b0, {1'b0, c2}});
endmodule
11
18
10
"#;

#[test]
fn lvl2ix_two_line_generic_add_repro() {
    let out = l13a_output(LVL2IX_PLUS_MODULE);
    let lines: Vec<&str> = out.lines().collect();
    let value = lines.first().copied().unwrap_or("");
    assert!(
        value.starts_with("UInt[8]::UInt.mk("),
        "first println should print the instantiated UInt[8] value, got: {value}"
    );
    assert_eq!(
        value.matches("UBinOp::ubAdd").count(),
        2,
        "both `+` nodes of (a + a) + a must be lowered: {value}"
    );
    assert!(
        !out.contains('?'),
        "a dangling elaboration meta leaked into the output: {out}"
    );

    let module = lines[1..].join("\n");
    assert!(
        module.starts_with("module lvl2ixMod ("),
        "unexpected module output: {module}"
    );
    assert!(
        module.contains("input wire [7:0] a,"),
        "module input width: {module}"
    );
    assert!(
        module.contains("output wire [7:0] y"),
        "module output width: {module}"
    );
    assert!(
        module.contains("assign y = ((a + a) + a);"),
        "module assign lost the add chain: {module}"
    );

    assert_no_error_diagnostics(LVL2IX_PLUS_MODULE, "lvl2ix two-line repro");
}

#[test]
fn generic_add_one_chain_does_not_freeze_the_nat_param() {
    let out = l13a_output(ADD_ONE_PLUS_MODULE);
    let lines: Vec<&str> = out.lines().collect();
    let value = lines.first().copied().unwrap_or("");
    assert!(
        value.starts_with("UInt[8]::UInt.mk("),
        "first println should print the instantiated UInt[8] value, got: {value}"
    );
    assert_eq!(
        value.matches("UBinOp::ubAdd").count(),
        2,
        "both `+` nodes of (a + 1) + 1 must be lowered: {value}"
    );
    assert!(
        !out.contains('?'),
        "a dangling elaboration meta leaked into the output: {out}"
    );

    let module = lines[1..].join("\n");
    assert!(
        module.starts_with("module plusOneMod ("),
        "unexpected module output: {module}"
    );
    assert!(
        module.contains("input wire [7:0] a,"),
        "module input width: {module}"
    );
    assert!(
        module.contains("output wire [7:0] y"),
        "module output width: {module}"
    );
    assert!(
        module.contains("assign y = ((a + 1) + 1);"),
        "module assign lost the add chain: {module}"
    );

    assert_no_error_diagnostics(ADD_ONE_PLUS_MODULE, "generic (a + 1) + 1");
}

#[test]
fn box_sz_instance_nat_param_is_instantiated_at_runtime() {
    let out = l13a_output(BOX_SZ);
    assert_eq!(
        out.trim(),
        "2",
        "Box[3].sz must see the instance's w = 3 at runtime and return 2; got: {out:?}"
    );
    assert!(
        !out.contains('?'),
        "a dangling meta leaked into the Nat output: {out}"
    );
    assert_no_error_diagnostics(BOX_SZ, "Box/Sz meta leak");
}

#[test]
fn parameterized_module_reg_next_keeps_its_width() {
    let out = l13a_output(PARAM_REG_NEXT);
    assert!(
        out.lines().any(|l| l == "  reg [7:0] d;"),
        "regNext must declare an 8-bit register: {out}"
    );
    assert!(
        !out.lines().any(|l| l == "  reg d;"),
        "regNext width was frozen to 1 bit: {out}"
    );
    assert!(
        !out.contains("HDL004"),
        "HDL004 non-ground-width warning must be gone: {out}"
    );
    assert!(
        out.contains("assign y = d;"),
        "register drive missing: {out}"
    );
    assert!(
        out.contains("input wire [7:0] a,"),
        "input port width: {out}"
    );
    assert!(
        out.contains("output wire [7:0] y"),
        "output port width: {out}"
    );

    let diags = assert_no_error_diagnostics(PARAM_REG_NEXT, "parameterized module regNext");
    assert!(
        !diags.iter().any(|d| d.message.contains("HDL004")),
        "HDL004 warning diagnostic should be gone: {:?}",
        diags.iter().map(|d| d.message.as_str()).collect::<Vec<_>>()
    );
}

#[test]
fn adder_tree_example_output_unchanged() {
    let src = include_str!("../examples/hdl/13-adder-tree.typort");
    let out = l13a_output(src);
    assert_eq!(
        out, ADDER_TREE_GOLDEN,
        "examples/hdl/13-adder-tree.typort output changed"
    );
    assert_no_error_diagnostics(src, "13-adder-tree golden");
}
