# HDL core-first printers: staged design for `12-memory` (the Mem slice)

Status: **staged design, read-only**. Measured 2026-12-25 at repo HEAD `95ec86d8`. Only this doc is added; product code, examples, tests untouched. Probes live in `target/mem-probe/` (untracked).

Printers: `moduleTreeVLFromCore` (`src/prelude/hdl/hdl-core-sem.typort`) and `moduleTreeVLFromSeqCore` (`src/prelude/hdl/hdl-seq-core.typort`). Coverage (`tests/hdl_core_coverage_tests.rs`, floor `CORE_FLOOR = 23`, measured 24) has exactly one FALLBACK left: `12-memory`, i.e. its **first** module `memWriteRead` (`examples/hdl/12-memory.typort:16-26`).

Evidence marking used below: **[P]** = probe-confirmed by a rebuilt `.typort` tail run through the real elaborator; **[S]** = source-read from HEAD (exact files/lines quoted).

## 1. The target module

```typort
module memWriteRead {
    input addr = UInt[8]
    input d = UInt[8]
    input en = Bool
    output out = UInt[8]
    let myRam = memUInt(8, 64)        // createMem(name, wordCount=64, width=8)
    myRam.write(addr, d, en)          // clocked write port
    let rd = myRam.readSync(addr)     // register + clocked mem read
    out := rd
}
```

`memUInt(8, 64)` = `createMem(name, 64, 8)` (`hdl-clock.typort:206-208`; width first in the factory, **word count first in the node**). `readSync` emits `createRegWidth(bn, w)` + `regAssign(reg, memRead(mem, addr))` (`hdl-clock.typort:112-116`). The other three modules of the example (`memAsyncRead`, `memMixedTypes`, `memReadInWhen`) are design input for stages B/C; only the first is needed for the coverage row.

## 2. Measured rejection chain

Method **[P]**: example text + `target/mem-probe/tail4.typort` appended, run through the real elaborator:

```text
target/debug/l13a.exe check target/mem-probe/pw4.typort --full-prelude
```

The tail replays every module statement through the **same hook the builder used** (`coreRecordStmt`, `seqCombStep`), calls every `lowerValidatedCore` predicate, runs the seq reader's per-statement classification (`seqScanRegDecl` / `seqClockWhen` / `seqSimAssertion` / `seqStmtRejected`, `seqScanRegs`, `seqCombOf`, `seqScanUpds`), and micro-probes `toCore*` on hand-built `Expr`s.

**Probe caveat (carry into the next round):** the older tails under `target/rp/` are **stale** - commit `95ec86d8` changed `seqBuildNexts` / `seqNextOf` / `seqDefReadsClean` / `seqNextReadsClean` signatures, so replaying them is an immediate parse/type error. The working tail was rebuilt against HEAD. Two typort parser constraints found while rebuilding: `let` bindings need a trailing `;`, and `println(...)` may not appear inside a `match` arm (arms must return `String`).

### 2.1 `memWriteRead`: the measured block **[P]**

```text
COMB| supported=0 framesNil=1 instsEmpty=1
COMB| sigsWF=0 defsWF=1 defsTyped=1
COMB| refsDecl=1 acyclic=1 instCnt=1 lowerCombCore=0
COMB| sigs= out:out:Bits[8] in:en:Bool in:d:Bits[8] in:addr:Bits[8]
COMB| defs=
COMB| replay from emptyCoreCtl (the same coreRecordStmt hook the builder used):
  replay| sup 1 -> 1 node=createInWidth : addr
  replay| sup 1 -> 1 node=createInWidth : d
  replay| sup 1 -> 1 node=other : en
  replay| sup 1 -> 1 node=createOutWidth : out
  replay| sup 1 -> 0 node=createMem : myRam        <-- FIRST comb rejection
  replay| sup 0 -> 0 node=memWrite :     if (en) begin ... end
  replay| sup 0 -> 0 node=createRegWidth : rd
  replay| sup 0 -> 0 node=regAssign :     rd <= myRam[addr];
  replay| sup 0 -> 0 node=assign :   assign out = rd;
SEQ| clock=clk reset=reset config=Async polarity=ActiveHigh domainSupported=1
SEQ| statement scan (source order):
  scan| ... (ports skip)
  scan| STMT-REJECT node=createMem : myRam          <-- FIRST seq rejection
  scan| STMT-REJECT node=memWrite :     if (en) begin ... end
  scan| REG-OK rd node=createRegWidth : rd
  scan| SKIP(comb/upd pass) node=regAssign :     rd <= myRam[addr];
  scan| SKIP(comb/upd pass) node=assign :   assign out = rd;
SEQ| seqScanRegs = NONE   seqCombOf=0 lowerSeqCore=0
SEQ| update scan:
  upd| UPD-REJECT :     rd <= myRam[addr];          <-- second seq blocker
===== CONVERTER MICRO =====
CONV| toCore[hBits 8](literal 0) = 1
CONV| toCore[hBits 8](createRegWidth rd 8) = 1
CONV| toCore[hBits 8](createInWidth addr 8) = 1
CONV| toCoreBool(createIn en) = 1
CONV| toCore[hUInt 8](createInWidth addr 8) = 1
CONV| toCore[hBits 8](memRead(createMem m 64 8, createInWidth addr 8)) = 0
CONV| toCore[hBits 8](createMem m 64 8) = 0
REC| coreRecordStmt(empty, createMem m 64 8) sup=0
REC| coreRecordStmt(empty, memWrite) sup=0
REC| coreRecordStmt(empty, createRegWidth rd 8) sup=0      <-- registers too, see 2.3
REC| coreRecordStmt(empty, regAssign(rd, memRead)) sup=0
TEXT| core==legacy: 1   seq==legacy: 1
```

Measured conclusions (not inferred):
1. The comb builder's **first** flip is the `createMem` declaration; it is sticky, everything after replays `0 -> 0`.
2. The seq reader's **first** rejection is also `createMem` (`seqScanRegs` returns `NONE`).
3. With the declaration accepted, the sync read `regAssign(rd, memRead(...))` is still rejected: `seqUpdKindOf` converts the whole-register RHS at the register type and `toCore[hBits 8](memRead...) = 0`.
4. The **leaves already convert** (`addr`, `d`, `en`, register read `rd`). The gap is exactly the memory declaration and the two memory statements, not the surrounding datapath.
5. The comb builder also rejects a bare register declaration (`createRegWidth rd 8` flips `supported`), so the comb printer can never own this module: SeqCore is the only path.
6. Today the fallback is the **legacy text verbatim** (`core==legacy: 1`, `seq==legacy: 1`).

### 2.2 Rejecting arms **[S]**

Comb builder, `hdl-core.typort:2929-2977` (`coreRecordStmt`): there is **no** `createMem`, `memWrite`, `createRegWidth` or `regAssign` arm - they land in `case _ => coreUnsupported c` (`:2976`); only `case memRead(_, _) => c` (`:2974`) is special-cased (a pure expression, ignored). The declaration still reaches this hook: `createSignalExpr` records `createMem` into the tree (`:3309-3311`) and `coreRecord` (`:2989`) runs it through `coreRecordStmt` first.

Seq reader, `hdl-seq-core.typort:644-659` (`seqStmtRejected`): `case when(_,_,_) => true` (`:645`), `case createMem(_,_,_) => true` (`:647`), `case memWrite(_,_,_,_) => true` (`:648`). `seqScanRegs` (`:696-712`) routes every statement that is neither a register declaration nor a clocked register `when` (`seqClockWhen`, `:500-512`, accepts only `when(flatCond, regAssign(regLvalue, rhs), None)`) into that predicate, so the first `createMem` returns `None`. The sync read dies one layer later in `seqUpdKindOf` (`:794-798`) because no `toCore*` has a `memRead` arm (`toCoreBits` `:1929-1982`, dispatch `:2280-2286`, both end `case _ => None`).

### 2.3 The other three modules **[P]**

| module | comb first flip | seq first rejection | second blocker |
|---|---|---|---|
| `memWriteRead` (12a) | `createMem` | `seqStmtRejected(createMem)` | `regAssign(rd, memRead)` -> measured UPD-REJECT |
| `memAsyncRead` (12b) | `createMem` | `seqStmtRejected(createMem)` | none (0 registers; if the scan were OK, `seqLowerWith` would return `None`) |
| `memMixedTypes` (12c) | `createMem` (`myBits`) | `seqStmtRejected(createMem)` | both `rd <= mem[addr]` writes UPD-REJECT |
| `memReadInWhen` (12d) | `createMem` | `seqStmtRejected(createMem)` | its write is recorded as `when(en, memWrite, None)` (measured `seqClockWhen=0`, `seqStmtRejected=1`), rejected by the `when` arm before `memWrite` is ever consulted |

## 3. Legacy RTL is the semantic reference **[P]**

Exact `moduleTreeVL` strings (probe `TEXT| legacy`; identical to the example's own `println`s):

```verilog
module memWriteRead (
  input wire [7:0] addr,  input wire [7:0] d,  input wire en,
  output wire [7:0] out,  input wire clk
);
  reg [7:0] rd;
  reg [7:0] myRam [0:63];
  assign out = rd;
  always @(posedge clk) begin
    if (en) begin
      myRam[addr] <= d;
    end
    rd <= myRam[addr];
  end
endmodule

// 12b memAsyncRead: combinational read, NO clock port
  wire [7:0] rd;   reg [7:0] myRam [0:31];   assign rd = myRam[addr];   assign out = rd;

// 12c memMixedTypes: Bits[4] memory + 1-bit Bool memory; literal-1 enable drops the guard
  reg [3:0] brd;   reg frd;   reg [3:0] myBits [0:15];   reg myFlag [0:15];
  always @(posedge clk) begin
    myBits[baddr] <= bd;      brd <= myBits[baddr];
    if (fen) begin  myFlag[faddr] <= fd;  end
    frd <= myFlag[faddr];
  end

// 12d memReadInWhen: when-gated write + combinational read (note the NESTED guards)
  wire [7:0] rd;   reg [7:0] myRam [0:15];   assign rd = myRam[addr];
  always @(posedge clk) begin
    if (en) begin
    if (en) begin                     // the when wrapper AND the write enable
      myRam[addr] <= d;
    end
    end
  end
```

Structural facts (**[S]** `hdl-verilog.typort`):
- declaration `reg [w-1:0] name [0:wordCount-1];`, and plain `reg name [0:wordCount-1];` for 1-bit cells (`memDeclLine` `:500-501`, `widthRange` = "" at w=1); memories are emitted **after** register declarations and before assigns (`:2033`, body order `:2150`).
- write `if (enable) mem[address] <= data;` in the main clocked block (`memWriteLineRaw` `:154-159`); a literal-1 enable drops the guard (`isTrueLit` `:32-38`); `memWrite` is a **main-domain** clocked line (`collectClockLinesCd` `:1080-1115`, `hasRegAssign` true at `:3351`).
- sync read: one **nonblocking** `reg <= mem[address];` inside the **same** always block, source order; nonblocking sampling = pre-edge value (read-before-write).
- async read: continuous assign to an internal `wire`, memory declaration kept, no clock port.
- memories are **never reset**. The reset branch `if (rstCond) <inits> else <clocked lines>` exists only when the domain has initialized registers (`clockedBlockVL` `:1719-1777`); 12a has none, hence no `reset` port. An init-less read register in a domain with a reset **holds through reset**.
- 1-bit cells: `reg myFlag [0:15];` (no range) and a Bool read register is `reg frd;`; the declaration shape comes from the declared node, not from the width alone.

## 4. Slice design

### 4.1 One decision: a memory is STATE, not a value

Representing a memory as a new `HType`/`TExpr` value provably contains a trap: `SeqNext.body` is a `TExpr ty` and the seq printer ANFs every body **outside** the always block (`seqVAlwaysBody` `:1576-1585` calls `coreVAnf n.body acc k` before printing). A memory read as a `TExpr` would print as `wire [7:0] cv0; assign cv0 = myRam[addr];` - a **combinational** read hoisted out of the clock block, which is a different circuit from the legacy nonblocking pre-edge sample and silently alters read-during-write. Therefore: no `HType` for memories, no `memRead` `TExpr` node in slice A.

Memory joins the model at the same level as registers: registered state with dedicated statements. The legacy `Expr` already has those statement constructors (`createMem`/`memWrite`/`memRead`, `hdl-core.typort:1714-1719`), and **[P]** shows the surrounding datapath converts already. The slice is therefore **reader-side + model + printer**: no new `Expr` constructor, no new `TExpr` constructor, no producer change - which keeps the 49-example gate and every `moduleTreeVL` golden text byte-identical.

### 4.2 Model (`hdl-seq-core.typort`)

```typort
struct SeqMem { name: String   words: Nat   width: Nat }   // words = createMem arg 2, width = arg 3
struct SeqMemWrite { mem: String   addr: CoreBox   data: CoreBox   enable: Option[TExpr hBool] }
enum SeqNextBody { seqNextExpr(value: CoreBox)   seqNextMemRead(mem: String, addr: CoreBox) }
```

`SeqNext` becomes `{ target, ty, body: SeqNextBody, reset: Option[SeqReset] }`; `SeqCore` gains `mems: List[SeqMem]` and `mwrite: List[SeqMemWrite]`. `ty`/`reset` keep the whole Seq-0/1/2/3 machinery. `SeqNextBody` is the type-level statement of the invariant "a memory read can only be a whole register next value and never an operand", so it cannot be ANF'd, muxed, compared, widened, or reordered by any existing pass.

### 4.3 Reader changes (`lowerSeqCore` reads `md.expr` in source order)
1. **Pass 0 - declarations**: `createMem(name, words, width)` -> `SeqMem`; reject duplicate names, non-ground/zero `words`, and collisions with comb signals/registers. Remove `createMem` from `seqStmtRejected` (`:647`).
2. **Pass 1 - writes**: `memWrite(mem, addr, data, enable)` (and measured when-wrapped `when(cond, memWrite, None)`) -> `SeqMemWrite`; flattened enable = `seqCondOf(cond)` && `toCoreBool(enable)`. Reject: unknown memory, unconvertible addr/data/enable, enable reading the domain reset name (see I6), `when` with an else branch. Remove `memWrite` from `seqStmtRejected` (`:648`).
3. **Pass 2 - sync reads**: `readSync` emits `createRegWidth` / `createSIntRegWidth` / `createReg` + `regAssign(reg, memRead(mem, addr))`. `seqUpdKindOf` gains exactly one shape: whole-register RHS `memRead(knownMem, addr)` with a convertible `addr` and cell width matching the register width (hBits/hSInt, Bool at w=1). It yields `seqUpdMemRead`, and `seqNextOf` builds `SeqNextBody.seqNextMemRead`. A register with a mem-read update **must have that update only** (any ordinary write would need a priority mux legacy does not build) else reject. No converter arm is added; `toCore[hBits 8](memRead) = 0` is left alone.
4. **Comb-part replay** (`seqCombStep` `:750-766`): skip `createMem` and `memWrite` (state, not comb) like register declarations are skipped. Without this `seqCombFold` flips `supported=false` and `seqCombOf` returns `None` (measured `seqCombOf=0`).
5. **Validation** (`seqCoreValid` `:1388-1397`): every write names a declared `SeqMem`; data width == cell width, enable is `hBool`; every `seqNextMemRead` target is a declared register of the cell type; memory names disjoint from sigs/regs, declared once; no cross-domain memory port; memory names join the temp-collision set (`seqVUserNames` `:1647`).

### 4.4 Printer changes (`seqVL*` `:1450-1695`)
Body order: ports, comb inners + register declarations (`coreVInners`/`seqVRegInners`), **memory declarations**, ANF assigns, one always block - exactly the legacy order `wire_decls + reg_decls + mem_decls + assigns + clocked` (`hdl-verilog.typort:2150`).
In the always body: each `SeqMemWrite` in source order as `    if (en) begin` / `      mem[addr] <= data;` / `    end`, or guardless when the enable is the literal 1 (reuse `isTrueLit` so 12c's Bits write stays guardless); each `SeqNext` either through `seqVNextLine` or, for `seqNextMemRead`, `    <reg> <= mem[<addr>];` / `    <reg> <= (<rstCond> ? <hold> : mem[<addr>]);` with the address via `coreBoxVL`. **No ANF call** for a memory read: it never leaves the always body.
Declaration text: a small renderer next to `coreVRange`: `"  reg " + range(width) + name + " [0:" + dec(words-1) + "];\n"`, range(w) = "" at w=1, mirroring `memDeclLine` (`hdl-verilog.typort:500-501`). Reset selection reuses `seqVHasRst` / the Seq-3 hold rule; memories never create a reset port.
**Ordering:** writes print before register next lines. Safe for nonblocking assignments (all RHS sample the pre-edge state), and for 12a it is the legacy order, so the slice can be pinned **byte-identical**. Deeper interleavings stay semantically equal but not text-equal; the general pin is "semantics preserved + read inline", never "text equal".

### 4.5 Operand conversion: natural-type boxes, no width coercion
`memWrite`/`memRead` carry **erased** `Expr`s, so no expected address width exists. Add one converter next to `toCore` (`hdl-core.typort:2280`): `def toCoreAny(e: Expr): Option[CoreBox]` - leaves take their width from the declaration node, `tcore(box)` passes through, `mux` recurses, anything else is `None`.
- **address** is only an array index; Verilog indexes by value, not declared width, so no width is coerced and the rendered text is the source expression's own text. Any `hBits`/`hUInt`/`hSInt`/`hBool` box is bit-transparent; `None` otherwise.
- **data / enable**: same converter, then require data natural width (`CoreBox.ty`) `==` cell width (decidable via `natDecEq`) and enable ty `hBool`. Natural types keep text byte-identical: a Bool leaf data renders `fd`, not the `eWord1` lift `(fd)`.
- **read** target register ty must be `hBits w` / `hSInt w` / `hBool` (w=1) matching the cell width; the register supplies the type, the read contributes no expression.

### 4.6 Invariants
| # | invariant | enforced by |
|---|---|---|
| I1 | memory never reset/initialized | no init field on `SeqMem`; reset-named write enable rejected; legacy has no memory init |
| I2 | declaration order/shapes match legacy | `memDeclLine`-identical renderer, decl slot between regs and assigns, w=1 without range |
| I3 | write ports keep guards and order | flattened when-cond && enable; `SeqMemWrite` source order; `if` guard reused |
| I4 | sync read samples pre-edge, inline | `SeqNextBody.seqNextMemRead` is a statement printed inside the always body, never ANF'd |
| I5 | one clock, no Cd memory port | `memWrite` has no Cd variant; `seqScanRegDecl` rejects every `*Cd` form; pass 1 rejects Cd-wrapped writes |
| I6 | reset branch placement unchanged | a memory write gated by the domain reset name is rejected (legacy puts clocked lines in the reset `else`, so an enable-on-reset write is not reproducible yet) |
| I7 | cell/word argument order | `words` = arg 2, `width` = arg 3; probe pin `memUInt(8,64) -> reg [7:0] name [0:63]` |
| I8 | no name collisions | memory names disjoint from sig/reg names and joined to temp collisions |

### 4.7 Out of scope for the first slice (fallbacks that stay)
1. **Async read** (`readAsync`, 12b/12d and the existing negative pin `seqLegacyMem` `examples/hdl_seq_core.typort:397-406`): needs a typed memory-read expression plus a declaration slot in `CombCore`, i.e. arms in the ~19 `TExpr` match sites (`cirVL`, `coreVAnf`, `cirReads`, `cirKey`, `coreExprFacts`, `hdl-check*`). Slice B. Keeping `seqLegacyMem` verbatim after A is the honest outcome.
2. A memory read anywhere but a whole register next value (`rd := mem[a] + 1`, as a condition, two registers on one port): rejected, no guessed expression.
3. When-wrapped writes (12d): shape measured, but that module also needs the async read and the `seqStmtRejected` `case when` relaxation. Stage C; A may accept only flat `memWrite` (12a).
4. Cross-domain reads (`readSyncCCD` -> `createRegWidthCd`): `*Cd` declarations are already `seqRegBad`; unchanged.
5. SInt cells / Bool cells: the width-only validation admits them, but each needs its own pin (Bool `reg frd;` + w=1 shape; SInt `reg signed`). Unpinned shapes keep falling back.
6. Dead / write-only memories: legacy prints the declaration unconditionally; A may print it only if the pipeline admits declaration-only statements - pin it or reject explicitly.
7. Hierarchy (child with a memory), `initial` blocks, partial-word writes, Vec/Bundle aggregation, cross-clock write ports: all out.

### 4.8 SILENTLY-WRONG traps to forbid
| # | naive move | what breaks |
|---|---|---|
| T1 | fold a memory into registers (`rd <= en ? d : rd`, one reg per address, ...) | loses the array; every unfolded address is wrong |
| T2 | print a sync read as an async read (`assign rd = mem[addr]`) | changes timing/read-during-write; a register disappears |
| T3 | print an async read as sync (register it) | adds a cycle, invents state |
| T4 | hoist the read into an ANF wire outside the always body | combinational array read instead of nonblocking pre-edge sample |
| T5 | merge write ports (`mem[a] <= (a1==a) ? d1 : d2`) or reorder writes | last-wins source order lost; wrong data on same-address writes |
| T6 | drop a guard / take only the when-cond / only the node enable | writes fire when they must not (12d nested `if (en)` shows both guards are real) |
| T7 | reset the memory because the module has a reset | new hardware; legacy never resets a memory |
| T8 | read `createMem` args in factory order (width, words) | `reg [63:0] myRam [0:7]`; measured `memUInt(8,64) = createMem(name, 64, 8)` |
| T9 | resize/truncate the address to `log2(words)` | aliases addresses (`addr[5:0]`), wrong word accessed |
| T10 | let a converter width rule drive the declaration/register shape | the 1-bit cell kind (Bool vs Bits[1]) must come from the declared node |

## 5. Staged plan

### Stage A - sync read + clocked write, single domain (wins the coverage row)
Files: `src/prelude/hdl/hdl-seq-core.typort` (model + reader + printer + validation), `src/prelude/hdl/hdl-core.typort` (`toCoreAny`, ~15 lines), plus test/example additions.

Probe (same rebuilt tail, rerun) - expected deltas **[P] targets**:

```text
SEQ| seqScanRegs = OK regs: rd:Bits[8]
SEQ| seqCombOf=1 lowerSeqCore=1
TEXT| seq==legacy: 1     (the 12a text of section 3 is then printed by the SEQ path)
```

Pins:
- `examples/hdl_seq_core.typort`: new `seqMemWriteRead` (12a shape, UInt width 8, depth 64) with `def _Core: Option[SeqCore] = lowerSeqCore ...` / `_lowers: Eq (seqIsSome ...) true = rfl`; `tests/hdl_seq_core_tests.rs` pins the **exact text** (must equal legacy for 12a: `reg [7:0] rd;`, `reg [7:0] myRam [0:63];`, `assign out = rd;`, `if (en) begin` / `myRam[addr] <= d;` / `rd <= myRam[addr];` in one `always @(posedge clk)`), plus negative pins: `seqLegacyMem` (async read) stays verbatim, an unconvertible write address stays verbatim, a memory read in an expression stays verbatim.
- `examples/hdl_core_printer.typort`: one `cvMem` twin through `moduleTreeVLFromSeqCore` pinned in `tests/hdl_core_printer_tests.rs`; no `cv` temp may appear for the 12a shape (the canonical form has none), which turns the "no hoisted read" invariant into a test.
- Coverage gate: `tests/hdl_core_coverage_tests.rs` 28 files -> CORE 25 / FALLBACK 0 / SKIP 3; raise `CORE_FLOOR` 23 -> 24 (one file of slack). 12-memory flips via the seq path because its first module is `memWriteRead`.
- Gates that must stay untouched green: `--lib` (1077), `--tests` (155 suites), `hdl_l13a_examples_gate` (49 examples), `test_examples_hdl_dir` (legacy text of the whole `examples/hdl` directory) - the slice is reader-side, so every `moduleTreeVL` output stays byte-identical.

Cost: **medium**. ~300-500 lines across a 1700-line seq file, dominated by reshaping `SeqNext`/`SeqCore` (every seq pass and printer entry is revisited) and the validation conjuncts; estimate 1.5-2.5 focused days including per-substep probe re-measurement.
Risks: the `SeqNext.body` change touches `seqNextOf` / `seqFoldBox` / `seqResetValueOf` / `seqVAlwaysBody`; missing call sites are compile errors, but a wrong `seqVNextLine` reset branch would be **silent** - pin the `(rst ? rd : mem[addr])` case explicitly.

### Stage B - combinational (async) reads
Add a typed memory-read expression (an `eMemRead`-shaped `TExpr` carrying the memory name and a typed address) plus a memory declaration slot in the comb core, so 12b/12d's `assign rd = mem[addr]` prints through the core. Requires arms in every `TExpr` consumer (19 measured `case eVar(...)`-style match sites across `hdl-core`/`hdl-core-sem`/`hdl-seq-core`/`hdl-check`/`hdl-check-graph`) and a decision on `CombCore.mk` (new field vs separate table) touching every constructor call. Async read in a sequential module (12d) additionally needs the SeqCore comb part to own the read and the when-wrapped write (`seqStmtRejected` `case when` relaxation). Probe: 12b/12d and `seqLegacyMem` flip; pins exact text. Cost: **medium-large**, 2-3 focused days. Do not start with it.

### Stage C - remaining memory shapes
Bool (w=1) declaration + read register shape, SInt cells, multiple memories (12c), when-wrapped writes, dead memories, `readSyncCC`, then cross-domain `readSyncCCD` last. Each is its own probe+pin under `examples/hdl_seq_core.typort`; nothing here should change Stage A's model. Cost: **medium**, independent per shape.

### What still falls back after Stage A (honest list)
12b (async read), 12d (async read + when-wrapped write), `seqLegacyMem` (async read), cross-domain reads, memory reads inside expressions, SInt/Bool cells until pinned, and 12c's Bool cell even though its write/read statements would convert (the w=1 declaration/register shape is not pinned). Every other `examples/hdl/` file is already CORE (24), so coverage moves by exactly this one file.

## 6. Verification commands (Windows, pinned MSVC linker)

```powershell
$env:CARGO_TARGET_X86_64_PC_WINDOWS_MSVC_LINKER='C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Tools\MSVC\14.44.35207\bin\Hostx64\x64\link.exe'
cargo build --features l13a --bin l13a
target/debug/l13a.exe check target/mem-probe/pw4.typort --full-prelude    # Stage A before/after probe
l13a check examples/hdl/12-memory.typort --full-prelude                   # legacy text unchanged
cargo test --test hdl_seq_core_tests
cargo test --test hdl_core_printer_tests
cargo test --test hdl_core_coverage_tests -- --nocapture                  # 28 -> CORE 25 / FALLBACK 0 / SKIP 3
cargo test --test hdl_l13a_examples_gate
$env:RUST_MIN_STACK='67108864'; cargo test --lib
$env:RUST_MIN_STACK='67108864'; cargo test --tests
```

## 7. Evidence artifacts (`target/mem-probe/`, untracked)
| file | content |
|---|---|
| `tail4.typort` | the rebuilt probe tail (builder replay + predicates + seq classification + converter micro + printer texts) |
| `pw4.typort` / `pw4.out` | 12a probe source / measured output quoted in 2.1 |
| `p_memAsyncRead.typort`, `p_memMixedTypes.typort`, `p_memReadInWhen.typort` (+ `o_*.out`) | the other three modules (2.3, section 3) |
| `p_raw12d.typort` | raw (not unwrapped) statement classification proving `when(memWrite)` in 12d |
| `pw1..pw3.typort`, `k*.typort`, `tail1..3.typort` | failed attempts used to find the parser constraints (`;` on `let`, no `println` in an arm); archaeology only |

`target/rp/*` (previous task's tails) is stale after `95ec86d8`; do not reuse without re-basing the seq predicate signatures. All numbers above were taken from the rebuilt tail on the current HEAD working tree; re-run before implementing.

## 8. Open decisions for the implementation task
1. `SeqNext` reshape (`body: SeqNextBody`) vs a parallel `memreads` list keyed by register. Recommendation: reshape (smaller, keeps "one next equation per register" in the type).
2. Accept a write-only memory with no read? Recommendation: accept and pin - same code path.
3. Temp-collision policy for a memory literally named `cv0`. Recommendation: fold memory names into `seqVUserNames` (I8).
4. Whether the 12c Bool cell lands in A or C. Recommendation: C - the model is width-only, but the `reg` (no range) declaration and Bool read-register shape deserve their own pin.
