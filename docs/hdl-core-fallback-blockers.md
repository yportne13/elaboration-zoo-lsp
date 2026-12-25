# Core-first printer fallbacks: exact blockers for 18/19/22/25

Status: read-only diagnosis (task-34). No product code, examples or tests were modified;
the only repository change is this document. Measured on 2026-12-25 at repo HEAD
`b24f16c9` ("hdl: core printer records ports with the emitter's port-precedence rule").
Line numbers below are HEAD line numbers: a concurrent task was editing
`src/prelude/hdl/hdl-seq-core.typort` while this was written, so those numbers drift in
the working tree even though the *function names* cited are stable.

> **Status update 2026-12-25 (task-35, landed).** §2 (`19-stream`) and §3
> (`22-widthadapter`) are FIXED: `vecAtUIntHelp` now emits the typed `UInt === Nat`
> comparator, and `toCoreBool` gained the legacy Bool-operator whitelist
> (`!` / `||` / `&&` / `^` / `==` / `!=`) plus the `Bool` -> `Bits[1]` `eWord1`
> bridge in `toCoreBits`. Both files are CORE in
> `docs/hdl-core-printer-coverage.md` (28 -> CORE 21 / FALLBACK 4 / SKIP 3). The
> measurements below are kept as the original diagnosis.
>
> **Status update 2026-12-25 (task-36, landed).** §1 (`18-utils`) is FIXED by the
> producer-side route recommended below: `reverseBitsExpr` and
> `propagateOnesTo{Lsb,Msb}Expr` emit typed nodes (`eBitSel` / `eWord1` /
> `eUBin(ubOr)` / `eConcat`) whenever the operand converts (`toCoreBitsOp`), and
> keep the legacy bit builders (`catBits` / `orFrom` / `propLsbAt` / `propMsbAt`)
> as the fallback. The node set was chosen so the legacy (`moduleTreeVL`)
> REFERENCE text stays byte-identical: the per-bit OR is the one-bit BITWISE
> `eUBin(ubOr)` node, NOT the hBool `eOr` (which would print `||` where the
> reference printed `|` and churn every consumer of these helpers). `utilsRev`
> lowers through the comb core (260 ANF temps, zero registers); measured totals
> 28 -> CORE 22 / FALLBACK 3 / SKIP 3. The residual shapes that still fall back
> are listed at the end of §1. §4 (`25-verilog-reset`) remains open.
>
> **Status update 2026-12-25 (task-37, landed).** `16-counter` (first module
> `counterFree`) is FIXED, though it was never one of the four sections below: its
> blocker was the PRELUDE HELPER, not a converter/printer hole. `counter` /
> `counterInc` (`src/prelude/hdl/hdl-signals.typort`) now emit the typed surface
> operators (`v + 1` / `v.not === 0` / `enable && ...`) instead of the raw legacy
> `binary` / `unary` trees, so `counterFree` lowers through `SeqCore`
> (28 -> CORE 23 / FALLBACK 2 / SKIP 3). The original legacy nodes stay the
> fallback INSIDE `tcoreUBin` / `tcoreCmp` / `tboolBin` whenever an operand does
> not convert, so the reference `moduleTreeVL` text is byte-identical (zero-churn
> twin pinned by `hdl_counter_keeps_the_legacy_printer_text_byte_identical`; the
> raw-legacy-body module stays a verbatim fallback, also pinned). The old
> Reference-engine `DanglingLevel` blocker is gone because the Reference engine is
> sealed (`l13-ref`, default off); only L13a matters. See
> `docs/hdl-seq-core-impl.md` §10.5 and the new section of
> `docs/hdl-core-printer-coverage.md`.

> **Status update 2026-12-25 (task-39, landed).** §4 (`25-verilog-reset`) is
> FIXED. The explicit asynchronous active-low reset branch is now recognised and
> lowered as a SeqReset, the ActiveLow polarity gate is open, and the compat-fold
> clk/rst_n ports are deduped exactly like the legacy emitter. `vCntAsync` prints
> through the seq core as a real ASYNC reset (sensitivity list
> `posedge clk or negedge rst_n`, reset arm `q <= (!rst_n ? 8'd0 : cv0)`).
> Measured totals 28 -> CORE 24 / FALLBACK 1 / SKIP 3 (only `12-memory` still
> falls back). The measurements and staged proof below are kept as the original
> diagnosis; the resolution section at the end of §4 records what actually landed.

Goal: for each of `examples/hdl/18-utils.typort` (`utilsRev`), `19-stream.typort`
(`streamPipe`), `22-widthadapter.typort` (`vecIndex`) and the file the coverage table
calls "25-compose", determine the EXACT reason `lowerCombCore` (and, where the module
carries state, `lowerSeqCore`) returns `None`, with measured evidence rather than guesses.

> Naming note: there is no `25-compose.typort` at HEAD. The FALLBACK row #25 in
> `docs/hdl-core-printer-coverage.md` is `examples/hdl/25-verilog-reset.typort`, first
> module `vCntAsync`; that is what is diagnosed below. (The older prose list
> "utils/stream/misc/widthadapter/compose/assert" is stale for slot 25.)

## Method (probe under `target/`, reusing the earlier bundle-fix technique)

A probe harness links the library rlib directly, appends a Typort tail to the example
text, and runs it through the L13a full prelude, so the tail can read the builder state
(`ModuleDef.core`) and call the same predicates `lowerCombCore` / `lowerSeqCore` use:

```text
target/fb-probe/harness.rs        # rustc-linked driver: file + module -> run_with_full_prelude
target/fb-probe/tail.typort        # the probe tail (MODNAME placeholder)
target/fb-probe/tail_micro.typort  # converter micro-probes (toCore* on hand-built Exprs)
```

Build / link / run (Windows, pinned MSVC linker):

```powershell
$env:CARGO_TARGET_X86_64_PC_WINDOWS_MSVC_LINKER='C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Tools\MSVC\14.44.35207\bin\Hostx64\x64\link.exe'
cargo build --lib
# rustc <harness.rs> --edition 2024 -L target/debug/deps -L <windows_x86_64_msvc-0.52.6/lib> \
#   --extern elaboration_zoo_lsp=target/debug/libelaboration_zoo_lsp.rlib \
#   -C linker=<...>\link.exe -C debuginfo=0 -o target/fb-probe/probe.exe
target/fb-probe/probe.exe examples/hdl/18-utils.typort utilsRev
```

The probe prints, for the first module: `md.core.supported`, whether the builder saw
unbalanced `frames` / instances, `coreInstCountMatches`, then each predicate of
`lowerValidatedCore` (`coreSigsWellFormed`, `coreDefsWellFormed`, `coreDefsTyped`,
`coreDefsRefsDeclared`, `coreDefsInstOK`, `coreInstsWellFormed`, `coreAcyclicC`), the
sig/def lists with each def's `cirVL` RHS and read names, a *source-order replay* of the
commands through the same `coreRecordStmt` hook that produced `md.core` (printing
`supported` before -> after each statement plus the `exprVL` of the raw statement), and
for the sequential side: `seqDomainSupported`, `seqScanRegs`/`seqScanRegDecl`,
`seqStmtRejected`, `seqCombStep` replay, `seqUpdScan` with a per-write `RHS-REJECT`/
`LHS-NONE`/`COND-REJECT` reason, `seqBuildNexts`, and the individual `seqCoreValid`
conjuncts (`early regsDisjoint/singleDomain/sigsReserved/regsReserved`, `nexts:*`,
`combOK`, ...).

Measurement caveat: the probe binary was linked against the rlib built at 03:21:58 while
`git status` was clean at HEAD (only untracked `.local/`), so the baked-in prelude strings
are HEAD's, even though another agent later modified `hdl-seq-core.typort` in the shared
tree. The replay is faithful for the comb builder (the builder's own `coreRecordStmt`
calls are reproduced in source order); for modules with `when` chains the replay unwraps
the per-assignment `when(cond, rawStmt, None)` node to the raw statement and the separate
`when-cond` line reports the comb hook's `toCoreBool` result on the recorded accumulated
condition, which is what the hook itself would have had to convert.

## Shared conclusion (read this first)

All four modules fall outside the typed core for the same structural reason: the typed
core can only lower what the typed *factories* emit (`tcore` nodes / typed leaf shapes),
and the failing statements here carry legacy `Expr` operator trees built by prelude
helpers (`reverse`, `propagateOnes`, `vecAtUIntUInt`, the `Stream` pipe library) or by the
Verilog-compat front-end (`8'h00`, `d + 8'h01`). `toCore*` is a converter with a fixed
leaf/operator whitelist and it refuses everything else exactly once, setting the sticky
`supported=false` flag (`coreRecordStmt`, `src/prelude/hdl/hdl-core.typort:2831`);
`lowerCombCore` then returns `None` at its first arm (`hdl-core-sem.typort:468`).
Two secondary, reusable gaps appear behind that: a `Bool` <-> `Bits[1]` kind bridge
(`eWord1` exists but is not wired into `toCoreBits`) and the `sizedLiteral` leaf shape
(legal Verilog sized constants) missing from every `toCore*` whitelist.

None of the four is blocked by the port-precedence funnel (`coreAddSig`), by
`coreSigsWellFormed`'s shadowing rules, or by `eInstOut` handling. Two measured rows do
show `sigsWF=0`, but only as a *consequence* of `supported=false` (the rejected assignment
never produced a def, so an output stays undriven); it is not an independent root cause.

Duplicate detection, not guesswork: every statement below is quoted from the measured
probe run; the converter-level claims are backed by the `CONV|` micro-probes (see
"Converter micro-probes" at the end).

## 1. `18-utils.typort` / first module `utilsRev`

Module body (lines 14-25): four assignments, no registers:

```typort
input a = Bits[8]   output r = Bits[8]    input u = UInt[8]   output ru = UInt[8]
r := reverse(a)   ru := reverse(u)   p := propagateOnes(a, false)   p2 := propagateOnes(a, true)
```

Measured probe (`probe.exe examples/hdl/18-utils.typort utilsRev`):

```text
COMB| supported=0 framesNil=1 instsEmpty=1
COMB| sigsWF=0 defsWF=1 defsTyped=1
COMB| refsDecl=1 defsInstOK=1 instsWF=1
COMB| acyclic=1 instCnt=1 lowerCombCore=0
COMB| sigs=out p2:Bits[8] | out p:Bits[8] | out ru:Bits[8] | in u:Bits[8] | out r:Bits[8] | in a:Bits[8] |
COMB| defs=
COMB| statements (source order, replay from empty CoreCtl):
  stmt 1->1 : a   (and r, u, ru, p, p2 declarations all 1->1)
  stmt 1->0 :   assign r = {a[0], {a[1], {a[2], {a[3], {a[4], {a[5], {a[6], a[7]}}}}}}};
  stmt 0->0 :   assign ru = {u[0], ... u[7]} ...
  stmt 0->0 :   assign p  = {a[7], {(a[6] | a[7]), ... (a[0] | (a[1] | ... a[7]))}} ...
  stmt 0->0 :   assign p2 = {(a[0] | ...), ..., a[0]} ...
SEQ| cd clock=clk reset=reset config=Async edge=Rising polarity=ActiveHigh domainSupported=1
SEQ| regscan OK but zero registers
```

Rejected predicate: **`md.core.supported=false`**, i.e. `lowerCombCore` returns `None` at
its FIRST arm (`src/prelude/hdl/hdl-core-sem.typort:468-476`, `case false => None`),
before any of `lowerValidatedCore`'s predicates runs. The measured `sigsWF=0` is a
*consequence*: the rejected first assignment produced no `def`, so `r`, `ru`, `p`, `p2`
are undriven outputs (`coreSigsWellFormed` would also refuse) - but it is not the reason.

Offending shape. The first rejected statement is `r := reverse(a)`. `reverse` returns a
*legacy* bit tree built by `reverseBitsExpr` (`src/prelude/hdl/hdl-utils.typort:151-154`)
through `catBits` (`:84-92`): `binary(bitsel(a,0), "##", binary(bitsel(a,1), "##", ...))`.
`toCoreBits` never accepts `binary`/`bitsel` nodes (`hdl-core.typort:1858-1892`), so on the
first `##` node conversion stops and `coreRecordStmt` flips supported (`hdl-core.typort:2842-2846`).
`propagateOnes` (the `p`/`p2` assignments, once the first flip is fixed) adds two more
shapes: `orFrom` (`hdl-utils.typort:97-105`) builds `binary("|", bitsel(...), ...)` chains
and the false seed `unary("!", literal(1))`; `propagateOnesTo{Lsb,Msb}Expr` wrap them in
`binary(..., "##", ...)`. Same converter holes, larger trees.

Measured at the converter level (micro-probe, `CONV|` rows):

```text
CONV| toCore[hBits 8](cat of bitsel)=0
CONV| toCore[hBits 8](literal(0))=1          (control: plain literal converts)
```

Prelude slice that would have to grow. Two honest routes:

1. **Producer-side (recommended):** make the utils helpers emit typed nodes. `reverse`
   can be a `reverseCoreBits[w](Expr)` that converts the operand with
   `toCoreBitsOp[w]` and builds `eConcat(eBitSel(x,i), ...)` (widths are literal: 1 per
   bit, and the `Into[...]` impls already carry `width`); `propagateOnes` builds per-bit
   `eOr` folds of `eBitSel` lifted with `eWord1` and concatenates. Every needed
   constructor (`eConcat`, `eBitSel`, `eOr`, `eWord1`) already exists. Must keep the
   legacy fallback for non-convertible operands (the helper pattern is already
   `Some -> typed, None -> legacy`).
2. **Converter-side bit-tree bridge** also possible but harder: `binary(a,"##",b)` has no
   width annotation in the legacy `Expr`, so a sound bridge needs a structural width
   inference (bitsel/scalar -> 1, sizedLiteral -> its width, nested cat -> sum, ...) with
   an explicit refusal for shapes whose width is not inferable. Medium-large and easy to
   get subtly wrong; route 1 avoids it.

Cost: **medium** (three helpers, width-index nesting is the risk: the `eConcat` index is
`1 + (1 + ...)` and must reduce to the wrapper's `width`; the existing `tcoreCatBitsBits`
and `##` examples show this reduces, but it must be measured per helper).
Sequential side: `seqScanRegs` succeeds but the module has zero registers, so
`lowerSeqWith` returns `None` at `case lnil => None` (`hdl-seq-core.typort:1104-1106`) and
the file relies on the comb path. `coreAddSig` (port precedence) plays no role here.

### Landed implementation (task-36) and the residual shapes

The producer-side route (1) is landed in `src/prelude/hdl/hdl-utils.typort`:

- `reverseBitsExpr(w, e)` — `match toCoreBitsOp[w] e { None => catBits(0, succ t, e);
  Some(x) => reverseTypedAcc(...) }`. `reverseTypedAcc` prepends
  `eWord1(eBitSel(x, i))` on the left of a right-nested accumulator (`eConcat`),
  so the emitted shape is `{a[0], {a[1], ...}}` exactly like `catBits`.
- `propagateOnesToLsbExpr` / `propagateOnesToMsbExpr` — the same conditional shape,
  with `orFromTyped` (a right-nested one-bit OR chain) and `propLsbTypedAcc` /
  `propMsbTypedAcc` accumulating `eConcat` words in the legacy orientation.
- **Width index discipline.** The accumulator width `k` is a plain VALUE parameter
  and the next width is the definitional `1 + k` — exactly `eConcat`'s `l + r`
  index (`eConcat : TExpr (hBits l) -> TExpr (hBits r) -> TExpr (hBits (l + r))`).
  The `k + 1` spelling was MEASURED to fail: `nat_add k 1` reduces to `succ k`
  while `1 + k` is stuck on a neutral `k`, so the recursive call's expected
  accumulator type would not match the constructed concat's index. At the base
  case `corePack[hBits k]` packs the accumulated width; at elaboration `k` has
  evaluated to the concrete width, so the CoreBox HType is the exact declared
  width (the micro-probe rows pin `w = 4`; the assignment converter's
  `coreBoxAt` accepts it).
- **Zero text churn (reference-printer contract).** The per-bit OR is the one-bit
  BITWISE node `eUBin(ubOr, ...)` over `eWord1`-lifted `eBitSel` operands, NOT the
  hBool `eOr`: `eOr` renders `||`, the legacy tree rendered `|`, and
  `moduleTreeVL` is the REFERENCE output for every other consumer of these
  helpers. With `eUBin` the reference text is byte-identical, pinned by
  `core_utils_producers_keep_the_legacy_printer_text_byte_identical` (a
  `reverse`/`propagateOnes` module compared against a twin built from the
  ORIGINAL `catBits` / `propLsbAt` / `propMsbAt` builders). The core printer
  renders the same node in its own `$unsigned`-pinned one-bit form
  (`($unsigned(cv5) | $unsigned(cv7))`).
- The `unary("!", literal(1))` false seed from `orFrom` does NOT appear on the
  typed path for any width >= 1: every OR chain's innermost element is a single
  `eBitSel` and the empty range never occurs (`orFromTyped` n = 0 is only there
  to make the function total). Width 0 keeps the legacy `propLsbAt(0, 0, e)` /
  `propMsbAt(0, 0, e)` path.

RESIDUAL SHAPES (measured; still FALLBACK at module level and negative-pinned in
`core_printer_falls_back_for_utils_shapes_outside_the_typed_producers`):

1. **SInt operands.** `reverse` / `propagateOnes` on an SInt wrapper pass
   `createSIntInWidth` to the helper. `toCoreBitsOp` has no SInt leaf arm (the
   SInt leaf carries `hSInt`, not `hBits`), and even a converted tree would be an
   `hBits` box that the SInt assignment converter (`toCoreSInt`) rejects; a sound
   fix needs an `eSIntToBits` view on the operand plus an `eBitsToSInt` pack at
   the wrapper. Not done: the 18-utils first module only uses Bits/UInt.
2. **Non-convertible operands** (a legacy operator tree, e.g. a raw
   `binary(a, "&", b)` passed to `propagateOnes`): `toCoreBitsOp` returns `None`,
   so the helper keeps the legacy builder — the intended conditional contract.
3. **`napot`** still falls back: it wraps `setFromFirstOneExpr` with a raw
   `unary("~", ...)` operand that `toCoreBitsOp` rejects. `setFromFirstOne` on an
   already-convertible operand DOES take the typed path (same helper).

## 2. `19-stream.typort` / first module `streamPipe`

Module body (lines 14-27): two `Stream.mk` values pushed through
`streamM2sPipeUInt` / `streamS2mPipeUInt`, then the output ports driven from the last
stream's fields.

### Comb core: state is by design outside the slice

```text
COMB| supported=0 framesNil=1 instsEmpty=1
COMB| sigsWF=0 defsWF=1 defsTyped=1
COMB| acyclic=1 instCnt=1 lowerCombCore=0
COMB| sigs=in p2_ready:Bool | in push_data:Bits[8] | out push_ready:Bool | in push_valid:Bool |
  stmt 1->1 : push_valid / push_ready / push_data / p2_ready   (ports)
  stmt 1->0 : p1_valid
  stmt 0->0 : p1_data / p1_ready / p1_valid <= push_valid / p1_data <= push_data / assign push_ready = ...
```

The first flip is the register declaration `p1_valid` = `createRegWidthInit("p1_valid", 1,
literal(0))` emitted by `streamM2sPipeUInt` via `newBoolRegInitNatNamed`
(`hdl-signals.typort:340-342`). `coreRecordStmt` has declaration arms for
`create*Width`/`createInOut*` only, no `createReg*` (`hdl-core.typort:2852-2878`), so any
register declaration hits `case _ => coreUnsupported`. That is the comb core's contract:
it lowers combinational modules; a stateful module is a SeqCore candidate, and the file
verdict therefore depends on the seq printer.

### Seq core (the real blocker)

```text
SEQ| cd clock=clk reset=reset config=Async edge=Rising polarity=ActiveHigh domainSupported=1
SEQ| regscan OK; regs: p1_valid:Bits[1] dir=int init=0 | p1_data:Bits[8] dir=int init=none | ...
SEQ| seqcomb final supported=0 framesNil=1 instsEmpty=1
SEQ| seqcomb dupLhs=0 seqCombOf=0 lowerSeqCore=0
  seqcomb 1->1 : <ports>, p1_valid, p1_data, p1_ready, <two clock-when nodes>
  seqcomb 1->0 :   assign push_ready = (p1_ready || !p1_valid);
  upd| UPD-REJECT RHS-REJECT ty=Bits[1] :     if (push_ready) begin   (p1_valid <= push_valid)
  upd| GOOD p1_data :     if (push_ready) begin
```

Two independent measured blockers, both in the typed-core converter layer:

1. **`seqCombOf` returns `None`** (`hdl-seq-core.typort:722-728`) because the comb-part
   replay (`seqCombStep` -> `coreRecordStmt`, `:700-709`) hits
   `assign push_ready = (p1_ready || !p1_valid)`. Its RHS is a legacy Bool tree:
   `streamM2sPipeUInt`/`streamS2mPipeUInt` build raw `binary(outReady, "||",
   unary("!", rValid))` (`hdl-stream.typort:106,118,130,167,186,205`). `toCoreBool`
   (`hdl-core.typort:1832-1856`) accepts `tcore`, `mux`, Bool declaration leaves,
   `literal`, `subSignal` - no `binary`/`unary` arm - so it returns `None` and the fold
   flips `supported=false`. (`outValid`/`outData` later in the body carry the same kind
   of tree; fixing only the first assignment would just move the flip.)
2. **First clocked write rejected at RHS conversion**: `p1_valid` is a `SeqReg` of type
   `hBits 1` (`seqRegInit`, `hdl-seq-core.typort:520-529`), but the written value
   `push_valid` is a *Bool port leaf* (`createIn`). `toCore[hBits 1]` has no arm that
   lifts a Bool leaf (`eWord1` is not wired in), so `seqUpdKindOf` -> `toCore[r.ty] rhs`
   (`:738-741`) returns `None` -> `seqUpdBad`.

Measured converter rows backing both:

```text
CONV| toCoreBool(binary a || b)=0
CONV| toCoreBool(unary ! a)=0
CONV| toCoreBool(createWidth x 1)=0
CONV| toCore[hBits 1](createIn push_valid)=0
CONV| toCore[hBits 1](createInWidth x 1)=1   (control: the width-carrying leaf does convert)
```

Prelude slice that would have to grow:

- **`toCoreBool` legacy Bool-operator arm** (small): whitelist the exact legacy shapes the
  prelude helpers and the when-context emit - `unary("!")`, `binary` with `&&`/`||`/`&`/
  `|`/`^` (and possibly `==`/`!=` under the width rule below) - and map them to the
  existing `eNot`/`eAnd`/`eOr`/`eXor`/`eEq`/`eNeq` nodes when BOTH operands convert; any
  other operator stays `None` (never guess). This is the same semantics as `tboolBin` /
  `tboolUn` (`hdl-core.typort:2195-2209`) and the typed `Bool &&| ||| !` impls
  (`hdl-ops.typort:372-379`); only the converter arms are missing.
- **`Bool` <-> `Bits[1]` kind bridge** (small): `toCoreBits[1]` should accept Bool leaves
  (`create`/`createIn`/`createOut`, 1-bit `create*Width`, `createReg`/`createRegWidth(,1)`)
  via `eWord1`; symmetrically `toCoreBool` should accept a 1-bit width leaf via
  `eBitSel(eVar,0)`. `eWord1` and `coreRegBoolLeaf` already exist
  (`hdl-core.typort:1789-1793`), so this is wiring, not new semantics.
- Alternative (bigger): rewrite the ~15 `Stream` pipe helpers to use the typed Bool
  wrapper operators instead of raw `binary`; that duplicates the mapping in every helper
  and keeps the same holes for other callers, so the converter arms are the cheaper fix.

Cost: **small-medium** (two converter slices; after them the remaining `seqCoreValid`
checks look satisfiable for this module, but re-measure - the probe cannot reach the
`valid:` lines while `seqCombOf` is `None`). Semantics note: no reduction operator is
involved (`eRed` reduces a whole vector; the `||` chain is a 2-input Bool tree, so `eRed`
does not cover it).

## 3. `22-widthadapter.typort` / first module `vecIndex`

Module body (lines 8-20):

```typort
let arr = cons a0 (cons a1 (cons a2 (cons a3 nil)))
let picked = vecAtUInt(arr, sel, UInt.mk(None, literal(0)))
out := picked
```

Measured probe (`probe.exe examples/hdl/22-widthadapter.typort vecIndex`):

```text
COMB| supported=0 framesNil=1 instsEmpty=1
COMB| sigsWF=0 defsWF=1 defsTyped=1
COMB| acyclic=1 instCnt=1 lowerCombCore=0
COMB| sigs=int picked:Bits[8] | in sel:Bits[2] | in a3:Bits[8] | in a2:Bits[8] | in a1:Bits[8] | in a0:Bits[8] |
  stmt 1->1 : a0 / a1 / a2 / a3 / sel / picked   (declarations)
  stmt 1->0 :   assign picked = ((sel == 0) ? a0 : ((sel == 1) ? a1 : ((sel == 2) ? a2 : ((sel == 3) ? a3 : 0))));
  stmt 0->0 : out /   assign out = picked;
SEQ| cd clock=clk reset=reset config=Async edge=Rising polarity=ActiveHigh domainSupported=1
SEQ| regscan OK but zero registers
```

Rejected predicate: **`md.core.supported=false`** again -> `lowerCombCore` returns `None`
at the first arm. `sigsWF=0` only reflects that the internal wire `picked` (and `out`)
never got a def because the `picked` assignment - the one the `let picked = vecAtUInt(...)`
desugars to (`nameWire`) - was rejected.

Offending shape: exactly ONE construct - the mux **condition**. `vecAtUIntHelp`
(`src/prelude/hdl/hdl-ops.typort:730-736`) builds
`binary(idx.zz_expr, "==", literal(depth))` and wraps it in a legacy `Expr.mux` chain.
`toCoreBits[hBits 8]` accepts `mux` (`hdl-core.typort:1861-1864`) and both branches convert
(input leaves / `literal 0` -> `eBitsLit`), but it must convert the condition with
`toCoreBool`, and `toCoreBool` has no `binary` arm -> `None` (`hdl-core.typort:1835-1838`).

Measured converter rows (this is the sharpest evidence of the four files):

```text
CONV| toCore[hBits 8](mux legacy eq cond)=0
CONV| toCore[hBits 8](mux typed-cond control)=1   (same mux, tcore hBool condition)
CONV| toCoreBool(binary sel == 0)=0
```

Prelude slice that would have to grow: none - the rule already exists and is merely bypassed.
`UInt === Nat` (`hdl-ops.typort:298-303`) emits the typed comparison
`tcoreCmp[hBits width] this.expr (literal that) false "=="`, exactly the node the probe
control shows converts. Fix `vecAtUIntHelp` to build `idx === depth` (a typed `Bool`) and
feed `isSel.zz_expr` to `Expr.mux`; the legacy mux then lowers through the existing `mux`
arm, recursively, for every level of the tree. Register this as the producer-side wiring
rule: **prelude helpers that sit behind typed wrappers must use the typed operators**, not
raw `binary`/`unary` Expr constructors.

Cost: **small** - about 3 lines in one helper. One measured risk to check while doing it:
the compare's literal converts with `natToBits[w]` (`toCoreBitsOp`), where `w` is the
`UInt[iw]` wrapper width and the value is the recursion index `depth`/`depth + 1`; the
computed Nat reduces definitionally at elaboration, but the edit must be measured on the
example (the recursion pushes a non-literal index one step in). After it, `picked` and
`out` both get defs, `sigsWF/defsWF/defsTyped/refsDecl/instsWF/acyclic/instCnt` are all
vacuously true (no instances, acyclic tree), and `lowerCombCore` returns `Some`. The module
has no registers, so `lowerSeqCore` stays `None` (zero regs, `hdl-seq-core.typort:1104-1106`);
the file verdict flips to CORE through the comb path. **Recommended first fix**, also
because it is the cheapest end-to-end validation of the probe method.

## 4. `25-verilog-reset.typort` / first module `vCntAsync` — FIXED (task-39)

Module body (Verilog-compat, lines 23-35):

```verilog
module vCntAsync(input clk, input rst_n, input [7:0] d, output reg [7:0] q);
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) q <= 8'h00; else q <= d + 8'h01;
    end
endmodule
```

Measured probe (`probe.exe examples/hdl/25-verilog-reset.typort vCntAsync`):

```text
COMB| supported=0 framesNil=1 instsEmpty=1
COMB| sigsWF=1 defsWF=1 defsTyped=1        (vacuous: no defs)
COMB| sigs=in d:Bits[8] | in rst_n:Bool | in clk:Bool |
  stmt 1->1 : clk / rst_n / d
  stmt 1->0 : q                              (output-reg declaration)
  stmt 0->0 :     q <= 8'd0;
  stmt 0->0 :     q <= (d + 8'd1);
  when-cond ok: !rst_n
  when-cond REJECT: !!rst_n body=    q <= (d + 8'd1);
SEQ| cd clock=clk reset=rst_n config=Async edge=Rising polarity=ActiveLow domainSupported=0
SEQ| regs:q:Bits[8] dir=out init=none
  scan| REG q : q
  scan| clock-when : if (!rst_n) begin / if (!!rst_n) begin
SEQ| seqcomb final supported=1 framesNil=1 instsEmpty=1
SEQ| seqcomb dupLhs=0 seqCombOf=1 lowerSeqCore=0
  upd| UPD-REJECT RHS-REJECT ty=Bits[8] : if (!rst_n) begin
  upd| UPD-REJECT RHS-REJECT ty=Bits[8] : if (!!rst_n) begin
  early regsDisjoint=1 singleDomain=1
  early sigsReserved=1 regsReserved=0
  early defReadsClean=1
  assemble: seqScanUpds NONE
```

### Comb core (by design; plus one measured converter hole)

The first flip is the `output reg [7:0] q` declaration (`createOutRegWidth`):
`coreRecordStmt` has no register declaration arm (`hdl-core.typort:2852-2878`), so the
combinational builder rejects every stateful module. A register is exactly the categorical
boundary between the two printers; the file's coverage verdict therefore depends entirely
on SeqCore.

The measured `when-cond REJECT: !!rst_n` is a *second*, separate CombCore hole worth
recording: the when-context (`wrapWithWhenContext`/`negatePrev`, `hdl-core.typort:2996-3110`)
folds the `otherwise` branch into the accumulated condition `!(!rst_n)` =
`unary("!", unary("!", rst_n))`, and the comb hook's `tboolOf`/`toCoreBool` refuses
legacy `unary`. This is the same missing `toCoreBool` legacy-Bool-operator arm identified
for 19-stream - one converter slice would fix both.

### Seq core: three measured blockers, one semantic trap

(a) `seqDomainSupported=0` rejects the module before any scan. `seqDomainSupported`
(`hdl-seq-core.typort:514-515`) = `seqConfigOK` (`:499`) && `seqEdgeOK` (`:504`) &&
`seqPolarityOK` (`:509`), i.e. only Async + RisingEdge + **ActiveHigh** is accepted, while
the compat fold builds an Async / ActiveLow domain (`rst_n` folded as an ActiveLow reset).
The gate is *stricter than the printer it guards*: `seqRstEff` (`:834-837`) already produces
the ActiveLow reset predicate `eNot (eVar reset)` and `seqVResetInSensitivity` (`:1195-1198`)
already puts the reset edge in the sensitivity list for Async domains. So a module whose
reset polarity is ActiveLow can be printed correctly by the existing printer code - but
ONLY if the reset value/condition actually reaches `SeqReset`.

(b) After permitting the domain, **both clocked writes fail RHS conversion**
(`upd| UPD-REJECT RHS-REJECT ty=Bits[8]`; note the reason is RHS-, not COND- or LHS-,
so the when conditions convert fine through `seqCondOf`, `hdl-seq-core.typort:457-476`).
The shapes:

- `q <= 8'h00` is `sizedLiteral(0, 8)` (the parser/compat desugar, `sizedLit`,
  `hdl-verilog-compat.typort:68`). No `toCore*` has a `sizedLiteral` arm; `literal` is
  accepted (`literal` -> `eBitsLit`), `sizedLiteral` is not.
- `q <= d + 8'h01`: `UInt + UInt` does go through `tcoreUBin` (`hdl-core.typort:2226-2233`),
  but its operands convert with `toCoreBitsOp`, which also lacks `sizedLiteral`, so the
  typed add FALLS BACK to a legacy `binary(lhs, "+", rhs)`; then `toCore[hBits 8]`
  rejects the legacy binary. (This is why the rejected shape looks like a plain legacy
  add even though the operator path exists.)

Measured converter rows:

```text
CONV| toCore[hBits 8](sizedLiteral(0,8))=0
CONV| toCoreBitsOp[8](sizedLiteral(1,8))=0
CONV| toCore[hBits 8](literal(0))=1                 (control)
CONV| toCore[hBits 8](binary(d,+,sizedLit1))=0
```

Fix: add a `sizedLiteral(v, w)` arm to `toCoreBits`/`toCoreBitsOp`/`toCoreUInt`/
`toCoreSInt` that mirrors the `literal` arm with a `natDecEq w expected` width check
(exactly as the `createWidth` arm does) - a `eBitsLit`/`eUIntLit`/`eSIntLit` of the same
bits. `sizedLiteral` carries its width in the node (`sizedLitStr`, `hdl-verilog.typort:102`),
so this is sound. Tiny change; it unblocks both writes.

(c) `early sigsReserved=1`. The Verilog-compat fold registers `clk` and `rst_n` as real
`dIn` sigs (the emitted header needs them) while `md.cd.clockName/resetName` are the same
names; `seqSigNamesReserved` (`hdl-seq-core.typort:1023-1025`) reports true and V6 of
`seqCoreValid` (`:1070-1071`) refuses the core. Also `seqVExtraPorts` (`:1265-1270`) would
emit a SECOND `input wire clk` line on top of the sig port. The honest fix is a dedupe
rule: SeqCore's implicit clock/reset ports exist only when the sig list does not already
carry the same-named `dIn` port, and V6 should reject a *conflicting* (non-dIn) same-name
sig rather than any same-name sig. Small, but needs to be decided at the design level (
the alternative - not registering the folded ports - would change the legacy header).

### The semantics trap (read before implementing anything here)

The source is an **asynchronous** reset: `always @(posedge clk or negedge rst_n)` with
`if (!rst_n) q <= 0`. SeqCore's current model folds every clocked write into a next-state
mux with an optional `SeqReset` selector, and the selector exists only when a register
carries an `init` value (`seqAnyInit`/`seqNextOf`, `hdl-seq-core.typort:845-957`). Here
`q` has no `init` (compat `output reg`), so folding the two branches as muxes would print
`always @(posedge clk)` + `q <= (rst_n ? d+1 : 0)` - a **silently synchronous** reset where
the source had an asynchronous one. That is a semantics change, not a coverage improvement.

The correct slice is therefore **explicit reset-branch recognition -> `SeqReset`** (a new
SeqCore pass): detect the `when(resetCond) { r <= initValue } otherwise { r <= body }`
(or the compat-translated equivalent) shape for the module's domain, build
`SeqReset { cond = seqRstEff cd, value = initValue }` and print it through the already
existing Async sensitivity machinery (`seqVResetInSensitivity`). Only after that is it
honest to relax `seqPolarityOK` for ActiveLow. Cost **medium** - this is the bulk of the
25 work; the two converter/port items above are small.

Cost: **medium** overall (small + small + medium). Do not implement 25 by just flipping
`seqPolarityOK`.

### Resolution (task-39, landed 2026-12-25)

The slice landed in three verified stages; every stage was measured by a
.typort probe (example text + a tail calling the prelude predicates directly,
run through target/debug/l13a.exe check <probe> --full-prelude). The probe tails
live under target/rp/ (untracked, rebuilt per stage).

**Stage A - reserved-port dedupe (hdl-seq-core.typort, validation + printer).**

- New helpers seqSigIsIn (does the comb sig list carry an INPUT port of this
  name?) and seqImplicitReserved (a domain clock/reset name that the module
  does NOT declare as an input).
- V6 (seqSigNamesReserved) now rejects a reserved-name sig only when its
  direction is NOT dIn; a same-named dIn port is the clock/reset wire
  (exactly the legacy emitter's clk_out/reset_out precedence rule).
- read-clean checks (seqNoReservedReads/seqDefReadsClean/seqNextReadsClean)
  take the sig list and forbid only IMPLICIT reserved reads.
- seqVExtraPorts emits the implicit clock/reset port only when no same-named
  dIn sig exists (no duplicate input wire clk).

Measured on 25/vCntAsync with the domain gate still closed:

```
PROBE| clock=clk reset=rst_n cfg=Async pol=ActiveLow domSup=0 lowerSeqCore=0 inRst=1
STAGE| inClk=1 inRst=1 sigReserved=0
STAGE| valid=1 sr=0 dr=1 nr=1
ports:   input wire [7:0] d, input wire rst_n, input wire clk, output reg [7:0] q
```

i.e. the hand-built core (seqLowerParts, domain gate bypassed) was VALID with no
reserved-name conflict and exactly one declaration per clock/reset port. Its
printed text was the trap: always @(posedge clk) with the reset folded into
muxes - proof that opening the polarity gate at that point would print a silently
synchronous reset.

**Stage B - async reset-branch recognition + strict rejections (gate still closed).**

seqSplitResets is the new pass: gather every clocked update, classify its enable
STRUCTURALLY against the domain's effective reset predicate (seqRstEff: eVar reset
for ActiveHigh, eNot(eVar reset) for ActiveLow) and its exact complement
(eNot(resetEff)), and split the update list:

- a reset-gated write is lowered to SeqReset { cond = seqRstEff cd, value } only
  when it is a WHOLE-register write with a closed printed literal and the
  register carries no declaration init;
- the complement-gated write stays as the reset ternary's false arm with its
  enable DROPPED (the update remains, so the body is its value);
- any unmodelled reset-gated write (non-literal RHS, partial write, two branches
  for one register, register with an init), a complement write on a register with
  no branch, or ANY other enable that reads the reset name REJECTS the module.

seqNextOf/seqBuildNexts thread the collected values into SeqReset; hasRst becomes
seqAnyInit regs || rsts != [] (a valid branch is a reset port even without a
declaration init).

Measured with seqPolarityOK still ActiveHigh-only:

```
25/vCntAsync : UPD q role=BRANCH | UPD q role=OTHERWISE | SPLIT bodyUpds=1 rsts=1 vals=q=0;
               BYPASS valid=1 anyRst=1 | domSup=0 lowerSeqCore=0   (stays FALLBACK)
               text: always @(posedge clk or negedge rst_n) q <= (!rst_n ? 8'd0 : cv0)
ActiveHigh variant: domSup=1 lowerSeqCore=1 (same async shape, faithful to legacy)
non-literal branch value      -> SPLIT NONE + seqLowerParts NONE (reject)
partial reset write (q[3:0])  -> SPLIT NONE (kind full=0)        (reject)
register with init + branch   -> SPLIT NONE                      (reject)
two reset branches per reg    -> SPLIT NONE                      (reject)
if (rst_n) as ActiveLow reset -> role=no, enRstRead=1 -> SPLIT NONE (reject)
```

**Stage C - open ActiveLow.**

seqPolarityOK accepts ActiveLow (and ActiveHigh) now that the recognition
exists; the gate's comment records the ordering constraint. vCntAsync flips to
seq CORE:

```
module vCntAsync (
  input wire [7:0] d,
  input wire rst_n,
  input wire clk,
  output reg [7:0] q
);
  wire [7:0] cv0;
  assign cv0 = ($unsigned(d) + $unsigned(8'd1));
  always @(posedge clk or negedge rst_n) begin
    q <= (!rst_n ? 8'd0 : cv0);
  end
endmodule
```

measured totals 28 files -> CORE 24, FALLBACK 1 (only 12-memory), SKIP 3;
coverage floor raised from CORE >= 22 to CORE >= 23.

**Pinned regression coverage.** examples/hdl_seq_core.typort gained five compat
cases and tests/hdl_seq_core_tests.rs pins their exact text / lowering:

| case | pin |
|---|---|
| seqAsyncRstLow | lowers (rfl true); text has negedge rst_n in the sensitivity list and q <= (!rst_n ? 8'd0 : cv0); exactly one always block; clk port declared once |
| seqAsyncRstNonLit | non-literal reset RHS -> rejected (rfl false) + legacy text verbatim |
| seqAsyncRstPartial | partial reset write -> rejected + legacy text verbatim |
| seqAsyncRstTwo | two reset branches -> rejected + legacy text verbatim |
| seqSyncRstPlain | plain synchronous reset -> CORE, but always @(posedge clk) + reset folded as muxes (no negedge / no reset ternary) |

The user-declared clock-port pin (seqLegacyUserClk) had to change honestly: an
explicit same-named dIn port is DEDUPED (legacy parity), so it now lowers
(seqUserClkPort, pinned CORE text with input wire clk exactly once). A NON-dIn
reserved-name sig still rejects: the new negative pin seqLegacyOutClk (output clk)
pins V6 rejection + legacy fallback verbatim.

## Converter micro-probes (measured, normalized)

These were run with `target/fb-probe/tail_micro.typort` against hand-built legacy `Expr`
values (`probe.exe mini.typort <any> tail_micro.typort`), isolating the converter predicate
itself from the builder state. `1` = the `toCore*` call returned `Some`, `0` = `None`.
Control rows are marked `(control)`.

| call | result |
|---|---|
| `toCore[hBits 8](sizedLiteral(0,8))` | 0 |
| `toCoreBitsOp[8](sizedLiteral(1,8))` | 0 |
| `toCore[hBits 8](literal(0))` | 1 (control) |
| `toCore[hBits 8](binary(d, "+", sizedLiteral(1,8)))` | 0 |
| `toCore[hBits 1](createIn("push_valid"))` | 0 |
| `toCore[hBits 1](createInWidth("x",1))` | 1 (control) |
| `toCoreBool(createWidth("x",1))` | 0 |
| `toCoreBool(binary(a, "\|\|", b))` | 0 |
| `toCoreBool(unary("!", a))` | 0 |
| `toCoreBool(binary(sel == 0))` | 0 |
| `toCore[hBits 8](binary(bitsel(a,0), "##", bitsel(a,1)))` | 0 |
| `toCore[hBits 8](mux(legacy eq cond, a0, literal(0)))` | 0 |
| `toCore[hBits 8](mux(tcore cond, a0, literal(0)))` | 1 (control) |
| `toCoreBool(tcore(eOr(eBool(true),eBool(false)))` | 1 (control) |

The two controls pin the diagnosis: the *same* `mux` node converts once the condition is a
`tcore` node (22's one-line fix), and a `tcore` Bool node converts (`toCoreBool`'s `tcore`
arm, `hdl-core.typort:1834`), so 19's Bool-op bridge only needs the legacy-operator arms,
no new semantics.

## Rules that already exist and should be reused (not reinvented)

| gap | existing rule / node to reuse | where |
|---|---|---|
| 22 mux condition | typed `UInt === Nat` -> `tcoreCmp[hBits w] eEq`; `eUCmp`; `tCoreCmp` | `hdl-ops:298-303`, `hdl-core:2218-2225` |
| 19 Bool operator trees | `tboolBin`/`tboolUn` -> `eAnd/eOr/eXor/eNot`; typed `Bool &&`/`\|\|`/`!` impls | `hdl-core:2195-2209`, `hdl-ops:372-379` |
| 19 `Bool` -> `Bits[1]` | `eWord1` (already used by `tcoreBoolToBits`) | `hdl-core:2084-2093` |
| 25 sized literal | `literal` arm pattern (`natDecEq` + `eBitsLit`), `sizedLiteral` carries width | `hdl-core:1865`, `hdl-verilog:102` |
| 25 ActiveLow reset condition | `seqRstEff` already emits `eNot (eVar reset)` | `hdl-seq-core:834-837` |
| 25 Async reset sensitivity | `seqVResetInSensitivity` already distinguishes Async/Sync | `hdl-seq-core:1195-1198` |
| 19/25 clocked-write Kind | `seqRegInit` hBits-1, `coreRegBoolLeaf` | `hdl-seq-core:520-529`, `hdl-core:1789-1793` |
| 18 reverse / propagateOnes | `eConcat`, `eBitSel`, `eOr`, `eWord1` (all exist as typed nodes) | `hdl-core:96-98,108-119,65-70` |

Explicitly NOT the blocker in any of the four: the port-precedence funnel `coreAddSig`
(`hdl-core:2735-2755`), `eUBin`/`eUCmp` misuse, `eInstOut` hierarchy handling
(`defsInstOK`/`instsWF` measured 1), cycles (`acyclic=1`), duplicate instance counts
(`instCnt=1`), unbalanced `when` frames (`framesNil=1`), and def/sig type agreement
(`defsWF=defsTyped=1`). Also note `eRed` (whole-vector reduction) does NOT cover
`propagateOnes` (a per-bit OR of slices) nor the `\|\|` 2-input Bool trees.

## Recommended order

| order | file | estimated cost | why here | expected effect |
|---|---|---|---|---|
| 1 | 22-widthadapter (`vecIndex`) | **small** | one helper, existing typed comparator, comb-only, no seq machinery | comb CORE; file CORE (zero regs) |
| 2 | 19-stream (`streamPipe`) | **small-medium** | two converter slices (legacy Bool ops + `Bool`<->`Bits[1]`); also fixes 25's comb `!!rst_n` hole | seq CORE; file CORE |
| 3 | 18-utils (`utilsRev`) | **medium** | comb-only, but needs typed rewrites of `reverse`/`propagateOnes`; width-index reduction risk | comb CORE; file CORE (zero regs) |
| 4 | 25-verilog-reset (`vCntAsync`) | **medium** | the only one needing a design decision (explicit-reset-branch -> `SeqReset`); two small converter/port fixes ride along | **DONE (task-39)**: seq CORE with a real async reset (`negedge rst_n` in the sensitivity list); file CORE |

Rationale for the order: 22 is a 3-line validation of the whole diagnosis/measurement
loop. 19's Bool-op converter arm is the most reused slice (it also fixes the measured
`!!rst_n` comb hole in 25 and is the same class as the stream helper trees). 18 is
comb-only - no SeqCore involvement at all - so it can land independently while the Seq
work for 19/25 is in flight. 25 must come last because relaxing the domain gate without
the reset-branch recognition would emit semantically wrong (sync-instead-of-async) Verilog.

Each fix must stay honest: producer-side typed emission or converter arms that map to
existing typed nodes with an explicit operator/shape whitelist, and a `None` for everything
else (never a guessed width or kind). Keep the legacy printer fallback intact; these are
slice extensions, not replacements.

## Artifacts and reproduction

```text
target/fb-probe/harness.rs        rustc-linked driver (file + module -> run_with_full_prelude)
target/fb-probe/tail.typort        probe tail (MODNAME placeholder; comb + seq + converter checks)
target/fb-probe/tail_micro.typort  converter micro-probes (CONV| rows)
target/fb-probe/{18,19,22,25}.out  captured probe runs quoted above
```

All artifacts live under `target/` and are untracked; the only tracked change of task-34
is the new doc file `docs/hdl-core-fallback-blockers.md`. No product code, example or test
was modified, so the five gates are untouched by this task.

## Caveats and boundaries

- Only the FIRST module of each file is diagnosed (that is the coverage probe's contract).
  Later modules of 18/19 need further slices (e.g. 18's `delay`/`history`/`timeout` are
  stateful; 19's FIFO/arbiter paths use more helpers) and are out of scope here.
- The comb replay is exact for statement-level `coreRecordStmt` calls; for `when` bodies it
  unwraps the recorded `when(cond, rawStmt, None)` node to the raw statement and reports the
  condition conversion separately. That is faithful to the builder's hooks for the cases
  measured here (the comb `when` hooks only affect `cur`/`frames`, and the hook-visible
  condition is the raw branch condition, which the probe's `when-cond` line converts).
- Measurements were taken against the prelude baked into the rlib built at HEAD while the
  tree was clean; a concurrent task later edited `hdl-seq-core.typort`, so re-running the
  probe after `cargo build --lib` will measure that working tree instead - re-baseline if
  that edit lands before the fixes.
- `25-compose.typort` does not exist at HEAD; slot 25 is `25-verilog-reset.typort`
  (`vCntAsync`). The stale name in the coverage prose list should be corrected when the
  coverage table is next updated (separate task).

## Summary one-liner per file

| file | first module | rejected predicate | offending construct | missing slice | cost |
|---|---|---|---|---|---|
| 18-utils | `utilsRev` | `md.core.supported=false` (lowerCombCore arm 1) — **FIXED (task-36)** | legacy `binary("##")` cat / `binary("\|")` / `unary("!")` bit trees from `reverse`/`propagateOnes` | typed rewrites of those helpers: LANDED as eConcat/eBitSel/eWord1/eUBin(ubOr) with byte-identical legacy text | medium |
| 19-stream | `streamPipe` | comb: `supported=false` at first reg decl; seq: `seqCombOf=None` (seqCombStep) | legacy Bool `binary("\|\|")`/`unary("!")` from `Stream` helpers; plus `p1_valid` (hBits 1) written from a Bool leaf | `toCoreBool` legacy Bool-op arms + `Bool`<->`Bits[1]` bridge (`eWord1`) | small-medium |
| 22-widthadapter | `vecIndex` | `supported=false` at the `picked` assignment | mux condition = legacy `binary(sel, "==", literal)`, built in `vecAtUIntHelp` | none new - use the existing `UInt === Nat` typed comparator in the helper | small |
| 25-verilog-reset | `vCntAsync` | **FIXED (task-39)**: was comb `supported=false` at `q` reg decl + seq `seqDomainSupported=false` (ActiveLow) | async-reset branch + `sizedLiteral` RHS / `sizedLiteral` in `+` operand / `clk`,`rst_n` sigs shadowing cd names | LANDED: `seqSplitResets` (structural async branch recognition -> `SeqReset`, strict rejects), `sizedLiteral` bridge (task-38/4d277fad), reserved-port dedupe; ActiveLow gate opened last | medium |
