//! Regression for the cirKey soundness bug found while designing SInt ops:
//! `coreMuxBind` skips an `eMux` when two branch values have the same `cirKey`.
//! Keys used to omit literal bit values and the UBin/UCmp operator tag, so
//! `when sel { y := 0 } otherwise { y := 1 }` (and `a + b` vs `a & b`) collapsed
//! to the wrong branch. Keys now include literal bits and the operator tag.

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

const SRC: &str = r#"
module litMux {
    input sel = Bool
    output y = UInt[8]
    when sel {
        y := 0
    } otherwise {
        y := 1
    }
}

def litMuxBuilt: Option[CombCore] = lowerTopTree(litMux.create.tree)
def builtIsSome(o: Option[CombCore]): Boolean = match o {
    case Some(_) => true
    case None => false
}
def litMux_lowers: Eq (builtIsSome litMuxBuilt) true = rfl

def envSel(sel: Boolean): (t: HType) -> String -> HVal t =
    t => name => match t {
        case hBool => match str_eq(name, "sel") {
            case true => vBool(sel)
            case false => zeroVal hBool
        }
        case hBits(w) => zeroVal (hBits w)
        case hUInt(w) => zeroVal (hUInt w)
        case hSInt(w) => zeroVal (hSInt w)
    }

def builtOutBits8(o: Option[CombCore], env: (t: HType) -> String -> HVal t, name: String): Vec[Boolean] 8 =
    match o {
        case Some(c) => coreOutBits[8] c env name
        case None => zeros[8]
    }

def v8(a: Boolean, b: Boolean, c: Boolean, d: Boolean, e: Boolean, f: Boolean, g: Boolean, h: Boolean): Vec[Boolean] 8 =
    cons(a, cons(b, cons(c, cons(d, cons(e, cons(f, cons(g, cons(h, nil))))))))

def litMux_true_ok: Eq (builtOutBits8 litMuxBuilt (envSel true) "y") (v8(false, false, false, false, false, false, false, false)) = rfl
def litMux_false_ok: Eq (builtOutBits8 litMuxBuilt (envSel false) "y") (v8(true, false, false, false, false, false, false, false)) = rfl

module opMux {
    input sel = Bool
    input a = UInt[8]
    input b = UInt[8]
    output y = UInt[8]
    when sel {
        y := a + b
    } otherwise {
        y := a & b
    }
}

def opMuxBuilt: Option[CombCore] = lowerTopTree(opMux.create.tree)
def opMux_lowers: Eq (builtIsSome opMuxBuilt) true = rfl

def coreBits8Val[w: Nat](bits: Vec[Boolean] 8): Option[HVal (hBits w)] =
    match natDecEq w 8 {
        case yes(h) => Some (castHVal[hBits 8, hBits w] (cong (x => hBits x) (symm h)) (vBits(8, bits)))
        case no(_) => None
    }

def envOpMux(sel: Boolean, a: Vec[Boolean] 8, b: Vec[Boolean] 8): (t: HType) -> String -> HVal t =
    t => name => match t {
        case hBool => match str_eq(name, "sel") {
            case true => vBool(sel)
            case false => zeroVal hBool
        }
        case hBits(w) => match str_eq(name, "a") {
            case true => match coreBits8Val[w] a {
                case Some(v) => v
                case None => zeroVal (hBits w)
            }
            case false => match str_eq(name, "b") {
                case true => match coreBits8Val[w] b {
                    case Some(v) => v
                    case None => zeroVal (hBits w)
                }
                case false => zeroVal (hBits w)
            }
        }
        case hUInt(w) => zeroVal (hUInt w)
        case hSInt(w) => zeroVal (hSInt w)
    }

def OpMuxSpec(sel: Boolean, a: Vec[Boolean] 8, b: Vec[Boolean] 8): Type 0 =
    Eq (builtOutBits8 opMuxBuilt (envOpMux sel a b) "y") (if_then_else sel (bitsAdd a b) (bitsAnd a b))

def opMux_ok(sel: Boolean, a: Vec[Boolean] 8, b: Vec[Boolean] 8): OpMuxSpec sel a b =
    match sel {
        case true => rfl
        case false => rfl
    }

println(litMux_lowers)
println(litMux_true_ok)
println(litMux_false_ok)
println(opMux_lowers)
println(opMux_ok(true, v8(true, false, true, false, true, false, true, false), v8(false, false, true, true, false, false, true, true)))
"#;

#[test]
fn cir_key_distinguishes_literal_bits_and_binop_in_mux_dedup() {
    let out = elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(SRC, 0)
        .expect("cirKey regression source must elaborate under L13a (old key bug fails the rfl proofs)");
    assert!(out.contains("Eq[Vec[Boolean]"), "proof outputs missing: {out}");
    assert!(out.matches("Eq[Boolean]::refl(Boolean::true)").count() >= 2, "literal/mux proofs missing: {out}");

    let uri = Url::parse("file:///cir_key_regression.typort").unwrap();
    for engine in [Engine::L13a, Engine::Reference] {
        let b = Backend::new_with_engine(CapturingClient::default(), engine);
        b.load_prelude();
        b.process_file(&uri, SRC, Some(1));
        let diags = b.client.diagnostics.lock().unwrap();
        let errs: Vec<_> = diags
            .iter()
            .filter(|(u, _)| u == &uri)
            .flat_map(|(_, ds)| ds.iter())
            .filter(|d| d.severity == Some(DiagnosticSeverity::ERROR))
            .collect();
        assert!(errs.is_empty(), "{engine:?} reported errors: {errs:?}");
    }
}
