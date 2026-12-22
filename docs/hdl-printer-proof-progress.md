# Printer subset proof: progress (task-12)

New files:

- `examples/hdl_printer_subset_proof.typort` — typed `VExpr` + `emitE` + `veval`,
  all L-c rules, the Option-level link lemmas, the printability lemmas, the
  structural induction `emitPreserves`, and closed end-to-end instances.
- `tests/hdl_printer_subset_tests.rs` — L13a-only suite (2 tests, this one suite).
- this file.

No `src/prelude/**` change, no gate change, no `//#[trusted]`, no axiom, no
existing test touched.

## 1. What is modelled

`VExpr(t: HType)` is a typed Verilog-subset expression, not a String.  It has
15 constructors: `vBoolLit`, `vBitsLit`, `vVar`, `vNot`, `vAnd`, `vOr`, `vXor`,
`vUNot`, `vUBin(op: UBinOp)` (all six ops), `vBitSel`, `vSlice`, `vWord1`,
`vConcat`, `vResize`, `vMux`.  The result width is the type index, so the
denotation is type-indexed.

`veval : VExpr t -> CoreEnv -> HVal t` is the *ANF-sealed* evaluator: every
operand is evaluated to an `HVal` before the node's operator is applied.  This
is exactly the contract of one emitted `assign`: the operands are wires/sized
literals (atoms), and the assignment context width is the node width (design
doc 2.2.1).  The node helpers are the same ones `cirEval` uses (`ubinVal`,
`unotVal`, `word1Val`, `concatVal`, `resizeUBits`, `bitsBitAt`, `bitsSlice`),
plus `vValMux` whose match shape is literally `cirEval`'s `eMux` arm.

`emitE : TExpr t -> Option (VExpr t)` covers `eBool`, `eBitsLit`, `eVar`,`eNot`,
`eAnd`, `eOr`, `eXor`, `eUNot`, `eUBin`, `eBitSel`, `eSlice`, `eWord1`,
`eConcat`, `eResize`, `eMux`; every other constructor emits `None` (honest
fallback, design doc 2.1/2.4).  The emission rules are `optMapOne`/
`optPairMap`/`optTripleMap` of the operand emissions, i.e. `None` propagates.

## 2. What is proven

All of the following are in the example file; the proof terms normalise to
`refl` and are printed by the `println`s at the end of the file.

### 2.1 L-c rules (definitional, `rfl`)

`L_eNot`, `L_eAnd`, `L_eOr`, `L_eXor`, `L_eUNot`, `L_eUBin`,
`L_eBitSel`, `L_eSlice`, `L_eWord1`, `L_eConcat`, `L_eResize`, `L_eMux`,
each stated as

```
Eq (veval (v<op> operands) env) (<the core helper cirEval uses>)
```

e.g. `Eq (veval (vUBin op a b) env) (ubinVal op (veval a env) (veval b env))`.
They are rfl because `veval`'s arm *is* the helper applied to the operand
values: this is the seal (no context width, no passthrough).

`ubinValBits` proves the bit-level view of `ubinVal` (`vValBits (ubinVal op va
vb) = ubinBits op (vValBits va) (vValBits vb)`) by case analysis on the two
`vBits` values.  `L_eUBinBits` lifts it through `L_eUBin`, and the six
`L_eUBin_ubAdd`/`ubSub`/`ubMul`/`ubAnd`/`ubOr`/`ubXor` state the result in
terms of `bitsAdd`/`bitsSub`/`natToBits[w] (bitsToNat x * bitsToNat y)`/
`bitsAnd`/`bitsOr`/`bitsXor` (rfl: `ubinBits ubAdd = bitsAdd`, etc.).

### 2.2 Option-level link rules

`vevalOptOneBool`, `vevalOptOneBits`, `vevalOptOneBitsToBool`,
`vevalOptOneBitsToBits`, `vevalOptOneBoolToBits`, `vevalOptPairBool`,
`vevalOptPairBits`, `vevalOptPairConcat`, `vevalOptTripleMux`:

```
Eq (vevalOpt (optMap.. f operands) env) (optMap.. g (vevalOpt operands env))
```

given the node rule `h : forall operands, Eq (veval (f ..) env) (g (veval ..))`.
The proof is a case analysis on the Option operands (`cong (z => Some z)` in
the `Some` branches, `rfl` in the `None` branches), independent of any `TExpr`
induction.  In the main theorem the rule argument is instantiated with
`(x => rfl)` / `(x => y => rfl)` / `(x => y => z => rfl)` — the L-c rules.
`optOneMapCong`/`optPairMapCong`/`optTripleMapCong` rewrite the two operand
equalities under the map.

### 2.3 Printability propagation (no trusted, uses 0=1 absurdity)

`optSomeOne`, `optSomePairL`, `optSomePairR`, `optSomeTripleL`,
`optSomeTripleM`, `optSomeTripleR`:

```
Eq (optIsSome (optMap.. f operands)) true -> Eq (optIsSome operand) true
```

By case analysis on the Option operands.  The branches where the parent map
is `None` (so the premise is `Eq false true`) are closed by
`falseNotTrue : Eq false true -> Void` (a `subst` along a Boolean motive
`boolIsFalseType` that computes to `Void` on `true`) and `absurd`.  This is
the prelude's existing refutation idiom (`natZeroNotSucc`/`htypeRefuteBoolBits`),
not a new axiom.

### 2.4 Main theorem `emitPreserves`

```
def emitPreserves[t: HType](e: TExpr t, env: CoreEnv,
        h: Eq (optIsSome (emitE e)) true):
    Eq (vevalOpt (emitE e) env) (Some (cirEval e env))
```

Structural induction over all 40 `TExpr` constructors.  The 15 supported arms
derive the operands' printability (2.3), recurse on each operand, and apply the
matching link lemma (2.2) composed with the L-c rule (2.1); the 25 unsupported
arms have `emitE e = None`, so `h` reduces to `0 = 1` and the arm closes with
`absurd (falseNotTrue h)`.  The statement is quantified over *arbitrary*
`CoreEnv`, so it is the general denotation-preservation result for the modelled
expression layer, not just for the printed instances.

### 2.5 Wire/atom indirection (explicit hypothesis)

`wireIndirection : Eq (env t name) (veval e env) -> Eq (veval (vVar name) env)
(veval e env)` states the ANF wire equation as an explicit hypothesis (the
`h` is used directly), matching the design doc's `rho`/atom requirement.

### 2.6 Closed end-to-end instances (all `rfl`)

`exAdd`, `exSub`, `exMul`, `exAnd`, `exOr`, `exXor` (parametric in
`a b : Vec[Boolean] 4`), `exResize`, `exConcat`, `exMux` (wire condition),
`exNot`, `exBitSel`, `exSlice`, `exWord1` (parametric in the input vector),
`exWrapCtx` (the design doc 2.2.1 `wrapCtx` example:
`eResize(eUBin[4](ubAdd, a, b), 8)`, whose VExpr denotation equals
`Some (cirEval ...)`), plus `exThmNot`/`exThmMux` which are the general theorem
instantiated, and `exAddClosed_correct` whose numeric check prints `8` for
13 + 11 at width 4.

## 3. Why no wake / natDecEq was needed

The statements never decide an equality between widths: width stays an index
(`hBits w`), and every Eq is at the `Option (HVal t)` level, so no
`hTypeDecEq`/`natDecEq` appears in any statement.  The only Boolean decision is
`optIsSome`, which is a match on an Option that is either already a constructor
or is turned into the operand hypotheses of the supported arms; the remaining
`None` branches are the 0=1 absurdity of 2.3.  Hence the neutral-width wake
technique (`natDecEq_same`/`hTypeDecEqBitsSame`, docs/hdl-param-adder-design.md
sec 2, doc 32) was not required.

## 4. What is assumed / limits (honest)

1. **Expression layer only.**  The proof covers `emitE` producing a `VExpr`
   tree and `veval` evaluating it with operands as values.  The product
   printer (`coreVAnf`/`coreVL`) flattens that tree into one same-width temp
   wire per compound node; each emitted `assign` line is exactly one sealed
   node, so the semantics of each line is the L-c rule.  The flattening pass
   itself, and the String `render`/parse layer (design doc 3.4 route B), are
   NOT mechanised here.  What is proven is
   `Eq (vevalOpt (emitE e) env) (Some (cirEval e env))`, i.e. the VExpr
   denotation equals the core denotation, not `print M = coreDenot M` over
   parsed text.
2. **2-state model.**  `HVal` has no x/z.  IEEE 1364 sizing/signedness rules
   are not modelled; the seal (context width == node width) is the model's
   invariant.  The printer's text is claimed to realise it by construction
   (design doc 2.2.1); this file does not verify the text.
3. **Range premises are not in the theorem.**  `eBitSel` (idx < w) and
   `eSlice` (lo <= hi < w) are `Printable` conditions (design doc 2.4) that
   matter for real Verilog (`x` out of range); the 2-state helpers
   `bitsBitAt`/`bitsSlice` are total, so the Eq holds model-theoretically
   without them.  A text-layer theorem must add them, otherwise it would
   claim Verilog `x` equals `false`.
4. **Subset only.**  `eEq`/`eNeq`/`eUCmp`, all `SInt` ops, shifts, div/rem,
   `eInstOut`, and the `eUIntLit`/`eSIntLit` literal constructors emit `None`
   in this model and are closed by absurdity.  The product printer supports
   many of those (SInt, shifts, div/rem guards), but they are not proven here.
5. **Concrete prints use `envZero`.**  The main theorem is `forall env`,
   but the printed instances instantiate the env with the zero environment
   (which reduces to `vBool false` / `zeros`).  Constructing a concrete
   `CoreEnv` from a fixed `Vec[Boolean]` for neutral `w` hits the known
   `natDecEq` neutral-width issue (docs/hdl-param-adder-design.md sec 4); it
   is not needed by the quantified theorem.
6. `exWord1` projects the Bool with `vValBool` because `word1Bits` takes a
   Boolean; the witness value `some`-shape is the same as `vValWord1`'s match.

## 5. Still open (natural next slices)

- Module layer (design doc 4.1 P2): `emitModule` (ports + assigns + ANF wire
  names) and `vden` on the whole netlist, using `emitPreserves` per def and
  the atom equations (`wireIndirection` for each operand).
- Text layer: `render : VExpr t -> String` plus `parseV (render e) = Some e`
  and the IEEE size rules; then `print = render o emit`.
- Constructors outside this slice: `eEq`/`eUCmp`, SInt subset, shifts with the
  N2 shift-amount bridge, div/rem guards.
- Instance/hierarchy (`eInstOut` + `coreInstOut`), which the product printer
  already has (`moduleTreeVLFromCore`), needs the child theorem + conn
  semantics (design doc 3.3 N6).
- A text-level theorem must carry the `Printable` range premises of limit 3.

## 6. Verification commands and results

All commands were run in `F:\projects\hermes\elaboration-zoo-lsp`.

1. Build:

```
cargo build --features l13a --bin l13a
# Finished `dev` profile [unoptimized + debuginfo] target(s)  (pre-existing warnings only)
```

2. Check the example with the full prelude:

```
target/debug/l13a.exe check examples/hdl_printer_subset_proof.typort --full-prelude --json
# verdict=Ok  parse_errors=0  error=""
# 17 output lines; line 1 is "printer subset proof ok"
# 10 lines are Eq[Option[HVal(...)]]::refl(...) proof values (all normalise to refl)
#   e.g. Eq[Option[HVal(HType::hBool)]]::refl(...HVal::vBool(Boolean::true))
#   and  Eq[Option[HVal(HType::hBits(4))]]::refl(... vBits(4, <bits of 8>))
# "Option[VExpr(HType::hSInt(4))]::None"  (eSIntNeg is outside the subset)
# "Option[VExpr(HType::hBits(4))]::None"    (eUDiv is outside the subset)
# "Option[VExpr(HType::hBits(4))]::Some(VExpr::vUBin([4], UBinOp::ubAdd, ...))"
# last numeric line: 8   (13 + 11 mod 16)
```

3. The new L13a suite (only this suite was run):

```
cargo test --test hdl_printer_subset_tests
# running 2 tests
# test printer_subset_proofs_hold_on_l13a ... ok
# test printer_subset_example_reports_no_errors_on_l13a ... ok
# test result: ok. 2 passed; 0 failed; 0 ignored; ... finished in 4.24s
```

4. Reference-engine compatibility sanity check (prelude untouched):

```
$env:RUST_MIN_STACK='67108864'; cargo test --lib L13_namespace::legacy_tests::test_examples_hdl_dir
# test result: ok. 1 passed; 0 failed; 0 ignored; 1538 filtered out; finished in 73.06s
```

5. Working tree: `git status --short` shows `examples/hdl_printer_subset_proof.typort`
   and `tests/hdl_printer_subset_tests.rs` as new untracked files; there is no
   diff under `src/prelude/**` (no prelude edits), no commit/push.

## 7. Typort gotchas hit while writing this file

- `Option[X]` must be written with **square brackets**.  `Option X` or
  `Option (X)` parses but then errors with the confusing
  `can't unify (x: ?A) -> ?B x == Type 0`; `Option[VExpr[t]]` gives
  `icit mismatch Impl Expl` — the inner type application must be written
  without brackets: `Option[VExpr t]`.
- A def's **return type must stay on one source line** before `=`.  Splitting
  an `Eq ...` type over a continuation line and ending that line with `=`
  yields `parse error: leftover token def` reported at the *next* definition.
  Parameter lists may span lines; the return type may not.
- Match arms must be newline-separated (no one-line `case a => x case b => y`).
- Congruence/elimination lemmas whose value arguments are unbracketed need all
  of them explicitly: `optPairMapCong f oa1 oa2 ob1 ob2 e1 e2`; passing only
  the equality proofs mis-elaborates as `Option[...] == Eq[...]`.
- `word1Bits` takes a Boolean, not an `HVal`; project with `vValBool`.
- `Void`/`absurd` plus `subst` along a Boolean motive are the supported way to
  close impossible `Eq false true` branches (same idiom as
  `natZeroNotSucc`).