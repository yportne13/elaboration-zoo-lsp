# Printer subset proof: progress (task-12, extended by task-16)

Files:

- `examples/hdl_printer_subset_proof.typort` — typed `VExpr` + `emitE` + `veval`, all
  L-c rules, the Option-level link lemmas, the printability lemmas, the structural
  induction `emitPreserves`, and closed end-to-end instances.  Task-16 extended the
  supported subset from 15 to 39 of the 40 TExpr constructors.
- `tests/hdl_printer_subset_tests.rs` — L13a-only suite (2 tests) asserting the
  extended proof markers (proof-line count, refl normalisation, emitted node shapes,
  the honest `None` for `eUIntLit`, numeric div/rem checks).
- this file.

No `src/prelude/**` change, no gate change, no `//#[trusted]`, no axiom, no
existing test weakened (only this suite's subset assertions moved with the subset).

## 1. What is modelled

`VExpr(t: HType)` is a typed Verilog-subset expression, not a String.  It has 39
constructors, one per supported `TExpr` constructor.  Beyond the original 15
(`vBoolLit`, `vBitsLit`, `vVar`, `vNot`, `vAnd`, `vOr`, `vXor`, `vUNot`,
`vUBin(op)`, `vBitSel`, `vSlice`, `vWord1`, `vConcat`, `vResize`, `vMux`), task-16
added:

- equality/compare: `vEq[t]`, `vNeq[t]`, `vUCmp(op: UCmpOp)`, `vSIntCmp(op: SCmpOp)`;
- SInt: `vSIntLit(w, bits)`, `vBitsToSInt`, `vSIntToBits`, `vSIntNot`, `vSIntNeg`,
  `vSIntBin(op: SBinOp)`, `vSIntResize(w2)`;
- shifts: `vShl`, `vShr`, `vSIntShl`, `vSIntShr` (constant amount) and
  `vShlVar`, `vShrVar`, `vSIntShlVar`, `vSIntShrVar` (amount is `VExpr (hBits s)`);
- division/remainder: `vUDiv`, `vURem`, `vSIntDiv`, `vSIntRem`;
- hierarchy: `vInstOut[t](inst, port)` — a sealed `${inst}_${port}` environment lookup.

`veval : VExpr t -> CoreEnv -> HVal t` is the *ANF-sealed* evaluator: every operand
is evaluated to an `HVal` before the node's operator is applied (the contract of one
emitted `assign`: operands are wire/literal atoms, context width = node width).  The
node helpers are the same ones `cirEval` uses: `hvalEq`, `ucmpVal`, `scmpVal`,
`sbinVal`, `snotVal`, `snegVal`, `sresizeVal`, `bitsToSIntVal`, `sIntToBitsVal`,
`shiftLeftBits`, `shiftRightBits`, `shiftLeftBitsVar`, `shiftRightBitsVar`,
`shiftRightArithBits`, `shiftRightArithBitsVar`, `udivVal`, `uremVal`, `sdivVal`,
`sremVal`.  Where `cirEval`'s arm is itself a match (all shifts), the helper copies
that arm's binder names and result construction *verbatim* (e.g.
`case vSInt(wa, bits) => vSInt(wa, shiftLeftBits bits n)`): at neutral operands the
conversion checker then sees the two matches as the same term (see §7).

`emitE : TExpr t -> Option (VExpr t)` covers 39 constructors: the original 15 plus
`eEq`, `eNeq`, `eUCmp`, `eSIntLit`, `eBitsToSInt`, `eSIntToBits`, `eSIntNot`,
`eSIntNeg`, `eSIntBin`, `eSIntCmp`, `eSIntResize`, `eSIntShl`/`eSIntShr`/
`eSIntShlVar`/`eSIntShrVar`, `eShl`/`eShr`/`eShlVar`/`eShrVar`, `eUDiv`, `eURem`,
`eSIntDiv`, `eSIntRem`, `eInstOut`.  Only `eUIntLit` emits `None` (honest fallback;
`coreVAnf` does not render it either).  Emission rules are `optMapOne`/`optPairMap`
over the operand emissions, so `None` propagates.  `eInstOut` is not a map: it emits
`Some (vInstOut(inst, port))` directly, and its denotation is the env lookup
`env t (vInstName inst port)` with `vInstName a b = string_concat (string_concat a "_" b)`.

## 2. What is proven

All of the following are in the example; the proof terms normalise to `refl` and are
printed by the `println`s at the end of the file.

### 2.1 L-c rules (definitional, `rfl`)

The original 12 (`L_eNot` … `L_eMux`) plus 24 new ones, each stating
`Eq (veval (v<op> operands) env) <the core helper cirEval uses>`:
`L_eEq`, `L_eNeq`, `L_eUCmp`, `L_eSIntLit`, `L_eBitsToSInt`, `L_eSIntToBits`,
`L_eSIntNot`, `L_eSIntNeg`, `L_eSIntBin`, `L_eSIntCmp`, `L_eSIntResize`,
`L_eSIntShl`, `L_eSIntShr`, `L_eSIntShlVar`, `L_eSIntShrVar`, `L_eShl`, `L_eShr`,
`L_eShlVar`, `L_eShrVar`, `L_eUDiv`, `L_eURem`, `L_eSIntDiv`, `L_eSIntRem`,
`L_eInstOut`.  They are `rfl` because `veval`'s arm *is* the helper applied to the
operand values (the seal).

`sbinValBits` proves the bit-level view of `sbinVal`
(`vValSIntBits (sbinVal op va vb) = sbinBits op (vValSIntBits va) (vValSIntBits vb)`, by
case analysis on the two `vSInt` values); `L_eSIntBinBits` lifts it through
`L_eSIntBin`, and `L_eSIntBin_sbAdd`/`sbSub`/`sbMul`/`sbAnd`/`sbOr`/`sbXor` state the
six operators' results in terms of `bitsAdd`/`bitsSub`/`natToBits[w] (x*y)`/`bitsAnd`/
`bitsOr`/`bitsXor` (rfl).  The unsigned/signed compare nodes are stated directly against
`ucmpVal`/`scmpVal` (and therefore `ucmpBits`/`scmpBool`).

### 2.2 Option-level link rules

The original nine plus ten new ones: `vevalOptOneSInt`, `vevalOptOneSIntToBits`,
`vevalOptOneBitsToSInt`, `vevalOptOneSIntResize`, `vevalOptPairEq`,
`vevalOptPairUCmp`, `vevalOptPairSInt`, `vevalOptPairSIntCmp`, `vevalOptPairShlVar`,
`vevalOptPairSIntShlVar`:

```
Eq (vevalOpt (optMap.. f operands) env) (optMap.. g (vevalOpt operands env))
```

given the node rule `h`; proved by case analysis on the Option operands
(`cong (z => Some z)` in `Some` branches, `rfl` in `None` branches).  `eShl`/`eShr`
reuse `vevalOptOneBits`, `eUDiv`/`eURem` reuse `vevalOptPairBits`, and `eSIntBin`/
`eSIntDiv`/`eSIntRem` share `vevalOptPairSInt`.

### 2.3 Printability propagation (no trusted, uses 0=1 absurdity)

The generic `optSomeOne`/`optSomePairL`/`optSomePairR` lemmas are polymorphic in the
operand/result types, so all new unary and binary arms reuse them unchanged.  The
`None` branches where the parent map cannot be `Some` are closed by
`falseNotTrue`/`absurd` (the Boolean-motive `subst` idiom already used by
`natZeroNotSucc`), not a new axiom.

### 2.4 Main theorem `emitPreserves` (statement unchanged)

```
def emitPreserves[t: HType](e: TExpr t, env: CoreEnv,
        h: Eq (optIsSome (emitE e)) true):
    Eq (vevalOpt (emitE e) env) (Some (cirEval e env))
```

Structural induction over all 40 `TExpr` constructors: 39 supported arms derive the
operands' printability (2.3), recurse, and apply the matching link lemma (2.2) with the
L-c rule (2.1).  The three new shapes are: `eEq`/`eNeq` (operand type index `t` is not
pattern-bound; it is inferred from the operands), constant shifts (`w` inferred from
the operand), variable shifts (`w`/`s` inferred from both operands), and `eInstOut`
(no operand: the arm is `emitStepInstOut`, which is rfl — the L-c rule at the sealed
env lookup).  The single unsupported arm (`eUIntLit`) has `emitE e = None`, so `h`
reduces to `0 = 1` and closes with `absurd (falseNotTrue h)`.  The statement is
quantified over *arbitrary* `CoreEnv`, so it is the general denotation-preservation
result for the modelled expression layer.

`eInstOut` needs the name identity mentioned in §1: `cirEval` evaluates
`env t (inst + "_" + port)`, while the model evaluates `env t (vInstName inst port)`,
`vInstName a b = string_concat (string_concat a "_") b`.  The prelude defines
`+(that: String) = string_concat this that` as a trait method, and at neutral strings
both terms balance to the same `string_concat` chain; `L_eInstOut`/`emitStepInstOut`
are `rfl`, so this is a *checked* definitional identity, not an assumption.  (A
standalone probe `def zz(inst: String, port: String): Eq[String] (vInstName inst port)
((inst + "_") + port) = rfl` also checks Ok.)

### 2.5 Wire/atom indirection (explicit hypothesis)

`wireIndirection` is unchanged: the ANF wire equation is an explicit hypothesis, not
an axiom.

### 2.6 Closed end-to-end instances (all `rfl`)

Original 15-instance set plus, for the extended subset (parametric in raw 4-bit
vectors, so the statements are the helper terms without concrete normalisation):

- equality/compare: `exEq`, `exNeq`, `exUCmpLt/Le/Gt/Ge` (all 4 unsigned ops),
  `exSIntCmpLt/Le/Gt/Ge` (all 4 signed ops);
- SInt: `exSIntLit3`, `exBitsToSInt`, `exSIntToBits`, `exSIntNot`, `exSIntNeg`,
  `exSIntBinAdd/Sub/Mul/And/Or/Xor` (all 6), `exSIntResize` (4→8, sign extension);
- shifts: `exShl`, `exShr`, `exSIntShl`, `exSIntShr` (amount 2) and
  `exShlVar`, `exShrVar`, `exSIntShlVar`, `exSIntShrVar` (2-bit amount);
- div/rem: `exUDiv`, `exURem`, `exSIntDiv`, `exSIntRem`;
- hierarchy: `exInstOut` (the emitted tree denotes the sealed `inst_port` lookup; with
  `envZero` its value is the kind's zero, but the name term stays in the value);
- theorem instantiations: `exThmEq`, `exThmSIntBin`, `exThmShlVar`, `exThmUDiv`,
  `exThmInstOut` are the *general* `emitPreserves` applied at concrete trees.

Concrete numeric prints: `13 + 11 = 8` (wrap at width 4), `13 / 2 = 6`, `13 % 2 = 1`.

## 3. Why no wake / natDecEq was needed

The statements never decide an equality between widths: width stays an index
(`hBits w` / `hSInt w`), and every Eq is at the `Option (HVal t)` level.  `hvalEq`
appears only as a *function* producing a Boolean (the `eEq` denotation), never as a
proof of decidable equality, so no `hTypeDecEq`/`natDecEq` appears in any statement.
Shift helpers are structural over the amount, and the division helpers are called
wholesale: the L-c rules are definitional, so the proof never unfolds `udivmodFuel`
or reasons about fuel termination.  The neutral-width wake technique
(`natDecEq_same`/`hTypeDecEqBitsSame`) was not required.

## 4. What is assumed / limits (honest)

1. **Expression layer only.**  The proof covers `emitE` producing a `VExpr` tree and
   `veval` evaluating it with operands as values.  The product printer
   (`coreVAnf`/`coreVL`) flattens that tree into one same-width temp wire per compound
   node; each emitted `assign` is exactly one sealed node, so its semantics is the
   L-c rule.  The flattening pass itself and the String `render`/parse layer are NOT
   mechanised here: what is proven is `Eq (vevalOpt (emitE e) env) (Some (cirEval e env))`,
   not `print M = coreDenot M` over parsed text.
2. **2-state model.**  `HVal` has no x/z.  IEEE 1364 sizing/signedness rules are not
   modelled; the seal (context width == node width) is the model's invariant.  For the
   new nodes, the Verilog text also relies on the printed `$unsigned`/`$signed` pins
   and on `coreVDivExpr`'s nonzero-divisor guard (the core defines divisor 0 as 0).
   The L-c rules only state `VExpr node = core helper`; the claim that the *text*
   implements that under real Verilog is a text-layer invariant, not verified here.
3. **Range premises are not in the theorem.**  `eBitSel` (idx < w) and `eSlice`
   (lo <= hi < w) remain outside; `bitsBitAt`/`bitsSlice` are total in the 2-state
   model, but real Verilog yields `x`.  A text-layer theorem must add them.
4. **Subset.**  39 of 40 constructors are covered.  `eUIntLit` emits `None`: it is
   not rendered by `coreVAnf`, so the product printer falls back for it too.  (If
   that changes, `vUIntLit` + a rfl L-c rule is a one-line extension.)  `eInstOut` is
   now supported (see 2.4).
5. **Concrete prints use `envZero`.**  The main theorem is `forall env`, but the
   printed instances instantiate the env with the zero environment (which reduces to
   `vBool false` / `zeros`); constructing a concrete `CoreEnv` from a fixed
   `Vec[Boolean]` for neutral `w` hits the known `natDecEq` neutral-width issue and
   is not needed by the quantified theorem.  `exInstOut`'s envZero value is therefore
   the zero value, not a child output; the name term is still in the proof value.
6. `exWord1` projects the Bool with `vValBool` because `word1Bits` takes a Boolean.

## 5. Still open (natural next slices)

- Module layer (design doc 4.1 P2): `emitModule` (ports + assigns + ANF wire names)
  and `vden` on the whole netlist, using `emitPreserves` per def and the atom
  equations (`wireIndirection` per operand).
- Text layer: `render : VExpr t -> String` plus `parseV (render e) = Some e` and the
  IEEE size rules; then `print = render o emit`.
- The text-level semantics of the div/rem guard and of the `$unsigned`/`$signed` pins
  (limit 2).
- `eUIntLit` if `coreVAnf` ever renders it; instance/hierarchy composition beyond the
  sealed `inst_port` lookup (child theorem + conn semantics, design doc 3.3 N6).
- A text-level theorem must carry the `Printable` range premises of limit 3.

## 6. Verification commands and results

All commands ran in `F:\projects\hermes\elaboration-zoo-lsp`.

1. Build:

```
cargo build --features l13a --bin l13a
# Finished dev profile (pre-existing warnings only)
```

2. Check the example with the full prelude:

```
target/debug/l13a.exe check examples/hdl_printer_subset_proof.typort --full-prelude --json
# verdict=Ok  parse_errors=0  error=""
# 50 printed proof lines, all `Eq[Option[HVal(...)]]::refl(...)`
#   17 hBits(4), 3 hBits(8), 12 hBool, 17 hSInt(4), 1 hSInt(8)
# emitted tree markers: vEq([HType::hBits(4)], vUCmp([4], UCmpOp::ucLt, vSIntLit(4,
#   vSIntNeg([4], vSIntBin([4], SBinOp::sbAdd, vSIntCmp([4], SCmpOp::scLt,
#   vBitsToSInt([4], vSIntToBits([4], vSIntResize([4], vShlVar([4], [2],
#   vSIntShlVar([4], [2], vSIntDiv([4], vSIntRem([4], vUDiv([4],
#   vInstOut([HType::hBits(4)], u, y)
# `Option[VExpr(HType::hUInt(4))]::None`   (eUIntLit is outside the subset)
# numeric prints: 8 (13+11 wrap), 6 (13/2), 1 (13%2)
```

3. The suite:

```
cargo test --test hdl_printer_subset_tests
# running 2 tests
# test printer_subset_proofs_hold_on_l13a ... ok
# test printer_subset_example_reports_no_errors_on_l13a ... ok
# test result: ok. 2 passed; 0 failed; finished in ~17s
```

4. Reference-engine compatibility sanity (prelude untouched by this task):

```
$env:RUST_MIN_STACK='67108864'; cargo test --lib L13_namespace::legacy_tests::test_examples_hdl_dir
# test result: ok. 1 passed; 0 failed; 1538 filtered out; finished in 71.63s
```

5. Working tree: `git status --short` shows `examples/hdl_printer_subset_proof.typort`, 
   `tests/hdl_printer_subset_tests.rs`, `docs/hdl-printer-proof-progress.md` modified
   by this task (plus a concurrent task-15's seq-core files); no commit/push.

## 7. Typort gotchas hit while writing this file

- `Option[X]` must be written with **square brackets**; `Option[VExpr (hUInt 4)]` etc.
  work, `Option[VExpr[t]]` gives `icit mismatch Impl Expl` (inner application without
  brackets).
- A def's **return type must stay on one source line** before `=`; an unbalanced
  parenthesis in a one-line `Eq ...` type surfaces as a misleading
  `parse error: leftover token def|println` at the *next* declaration.  Checking each
  line's parenthesis balance found all of them quickly.
- `--full` prints the untruncated error; the default `Err(...)` is cut at ~160 chars,
  and `--json`'s `error` field is that same short text.
- GADT index params: `eSIntLit(w, bits)` **is** bindable in a pattern (like
  `eBitsLit(w, bits)`), and `case eSIntLit(w, bits) => rfl` is how the theorem's literal
  arm closes; `eEq`/`eUCmp`/`eSIntBin`/`eSIntShl*`/`eShlVar` index params are not
  bindable, so the arm calls mention only operands and let inference fill indices.
- **The subtle one:** when `cirEval`'s arm is itself a `match` (all shifts), the helper
  `vVal…` must reuse the *same binder names and result construction* as that arm.  With
  `case vSInt(_, bits) => vSInt(w, …)` the node link's final `rfl` failed at a neutral
  operand — the checker printed two ~26 KB normal forms ending differently
  (`vSInt(bits, …)` vs `vSInt(w, …)`) and said `can't unify …`.  Copying the arm shape
  (`case vSInt(wa, bits) => vSInt(wa, …)`) made it definitional.
- `optIsSome` takes an `Option`; passing a `TExpr` reports the confusing
  `can't unify Option[?25998] == TExpr(hType::hSInt(4))`.
- `string_concat` on explicit chains is the safe spelling; the model's
  `vInstName`/`cirEval` name identity (`string_concat (string_concat a "_") b`
  vs `a + "_" + b`) is definitional under L13a (checked by rfl).
- `Some (vInstOut(inst, port))` prints with the type index as `[HType::hBits(4)]` and
  the String fields unquoted (`VExpr::vInstOut([HType::hBits(4)], u, y)`).
