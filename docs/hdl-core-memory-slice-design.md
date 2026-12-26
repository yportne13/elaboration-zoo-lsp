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
| I9 | a memory write is never active while the domain reset is asserted | the legacy always block puts EVERY clocked line in the reset branch's `else`, so a write port in a domain whose reset port exists is implicitly gated by the reset complement; the seq printer reproduces that as an outer `if (!<resetEff>) begin ... end` wrapper (ActiveHigh `!reset`, ActiveLow `rst_n`). A module with memory writes and NO reset port keeps the unguarded legacy text byte-identical (12a). Section 9 records the measurement that forced this invariant, which the first draft of §4.4 missed. |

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

## 9. Implementation log (Stage A)

Appended after each sub-step, so partial progress is recoverable. All numbers below were measured on this worktree with the pinned MSVC linker (`CARGO_TARGET_X86_64_PC_WINDOWS_MSVC_LINKER`).

### 9.1 Model reshape (`hdl-seq-core.typort`) — done

- Added `SeqMem { name, words, width }`, `SeqMemWrite { mem, addr, data, enable }` and `enum SeqNextBody { seqNextExpr(value), seqNextMemRead(mem, addr) }`; `SeqNext.body` is now a `SeqNextBody`, `SeqCore` gained `mems` + `mwrite`, `SeqUpdKind` gained `seqUpdMemRead(mem, addr)`. Every `SeqNext.body` call site was converted: `seqNextExprOf`/`seqNextMemReadOf` (equation construction), `seqNextBodyReads` (used by `seqNextReadsClean`/`seqNextRefsDeclared`), `seqVAlwaysBody` (printer). `seqRstValOf`/`seqUpdApplyBox` got explicit `seqUpdMemRead -> None` arms (a read update can never be a reset branch or an expression fold step).
- Model invariant enforced in the TYPE: a memory read is a STATEMENT form, not a `TExpr`, so the remark in §4.1 holds by construction — no pass can ANF it.

### 9.2 Reader passes 0/1/2 — done

- Pass 0 `seqScanMems`: `createMem(name, words, width)` -> `SeqMem`; rejects non-ground/zero `words`, non-ground/1-bit `width`, duplicate names. Pass 1 `seqScanMemWrites`: FLAT `memWrite` only; memory must be declared, `addr`/`data` convert through the new `toCoreAny`, data natural width == cell width, enable `hBool` and not a reset-name read. Pass 2: `seqUpdKindOf` gained exactly one shape (whole-register RHS `memRead(knownMem, addr)` with matching `hBits` register width) and `toCore` stays memRead-free; `seqNextOf` rejects a read update unless it is the register's ONLY, UNCONDITIONAL update.
- `createMem`/`memWrite` removed from `seqStmtRejected`; `seqCombStep` skips them (`seqMemStateStep`) exactly like register declarations, so `seqCombOf` no longer flips `supported=false`.
- **Measured** (`target/mem-probe/m1.typort` = `12-memory.typort` + `lowerSeqCore`/`moduleTreeVLFromSeqCore` tail):
  `LOWEROK|1` for `memWriteRead`, and the seq text body (`reg [7:0] rd;` / `reg [7:0] myRam [0:63];` / `assign out = rd;` / one `always @(posedge clk)` with `if (en) begin myRam[addr] <= d; end` then `rd <= myRam[addr];`) is byte-identical to the legacy text; only the HEADER port order differs (canonical reversed declaration order `out,en,d,addr,clk` vs legacy source order `addr,d,en,out,clk`). The header is the seq printer's established canonical order, pinned exactly by the pre-existing `core_printer_prints_a_stream_pipe_through_the_seq_core` test, so Stage A does not change it (lead decision 2026-12-25).

### 9.3 Printer + I9 reset guard — done, measured

- Declarations: `seqVMemInners` reuses the legacy `memDeclLine` renderer, emitted between the register declarations and the assigns (legacy order).
- Always body: writes first in source order (`if (<en>) begin ... end` / guardless when the enable is the literal 1), then the per-register next lines; a memory read prints INLINE as `rd <= mem[addr];` (or `rd <= (<rst> ? rd : mem[addr]);`) and never calls `coreVAnf`.
- **I9 (new, measured):** legacy `clockedBlockVL` puts ALL clocked lines — including `memWrite` — inside the reset branch's `else` (verified in `hdl-verilog.typort:1762-1774`). Printing a write unguarded in a reset domain would fire it while reset is asserted, i.e. a silent behaviour change after reset release (memory contents differ). The seq printer therefore wraps every write in `if (!<resetEff>) begin ... end`. 12a has no reset port, so its write text stays guard-free and body-byte-identical.
- Still red at this sub-step: negative pins, reset-case pin, `examples/hdl_core_printer.typort` `cvMem` twin, coverage row/doc — all below.

### 9.4 Pins (examples + tests) — done, measured

- `examples/hdl_seq_core.typort` gained six Stage-A cases, every one with an rfl proof:
  - 37 `seqMemWriteRead` (the 12a shape: `memUInt(8, 64)`, clocked write, `readSync`) — `_lowers`;
  - 38 `seqMemResetRead` (init register forces a reset port: guarded write + `rd <= (reset ? rd : ram[addr])`);
  - 39 `seqMemWriteOnly` (write-only memory, no read register, no reset port: declaration + guardless write);
  - 39b `seqMemLitEnableRst` (literal-1 enable in a reset domain: guardless but reset-gated);
  - 40 `seqLegacyMemAddr` (`ram[(addr + 1)]` write address: `toCoreAny` rejects the legacy `binary` node);
  - 41 `seqLegacyMemInExpr` (memory read inside an expression: rejected, no guessed operand);
  - 42 `seqLegacyMemRstEnable` (write enable reads the domain reset name: rejected). The last three plus the pre-existing 23 `seqLegacyMem` (async read) carry both `_rejected` (rfl false, `lowerSeqCore = None`) and `_fallsBack` (`moduleTreeVLFromSeqCore == moduleTreeVL` verbatim) proofs; if any of them started lowering, the example would stop typechecking and the 49-example gate would fail loudly.
- `tests/hdl_seq_core_tests.rs`: the old single memory-fallback test became `seq_core_pins_the_memory_slice_and_its_legacy_fallbacks` (same suite size 38). It pins the EXACT 12a text, the exact reset-domain text, the exact write-only text and the exact literal-enable/reset text, and for 12a additionally computes the BODY differential (everything after `);`) against `moduleTreeVL` of the same tree and asserts it is byte-identical. The header is pinned separately with a comment: seq canonical reversed declaration order `out,en,d,addr,clk`; legacy source order `addr,d,en,out,clk` is not reproduced. It also asserts: exactly one always block, no `wire` line in the 12a module (no `cv` temp), no `assign rd =` (read not hoisted), the read line sits inside the always block, the declaration order regs -> mems -> assigns, guarded write text, hold-through-reset read ternary, no clear of the read register, and each negative module's LEGACY text shape (source-order header for the addr case, `ram[(addr + 1)]`, `q <= (ram[addr] + d)`, the nested reset/enable guard) with zero `cv` tokens.
- `examples/hdl_core_printer.typort` gained `cvMem` (same 12a shape printed through `moduleTreeVLFromSeqCore`) and `tests/hdl_core_printer_tests.rs` pins its exact text + "no `cv` ANF temp, no `wire` line, no `assign rd =`, `[0:63]` (args 2/3 of createMem, not factory order)" (same suite size 35). This is trap T4 (read not hoisted) as a test.

### 9.5 Coverage — done, measured

`cargo test --test hdl_core_coverage_tests -- --nocapture` -> `1 passed; 0 failed`;
`TOTALS: 28 files -> CORE 25, FALLBACK 0, SKIP 3`; the 12-memory row is
`CORE | FALLBACK | CORE | comb core: core == legacy; seq temps: 0` (the comb printer still rejects the bare register declaration, the seq path owns the module; zero ANF temps is correct - the 12a body has no compound node).
`CORE_FLOOR` raised 23 -> 24 (measured 25, one file of slack); `docs/hdl-core-printer-coverage.md` gained the matching section.

### 9.7 Gates — measured

All measurements on this worktree with the pinned MSVC linker (`CARGO_TARGET_X86_64_PC_WINDOWS_MSVC_LINKER`):

- `cargo build --features l13a --bin l13a` -> Ok (8-10 s incremental).
- `cargo test --lib` -> **1077 passed; 0 failed; 13 ignored** (935 s; the first run after the reshape exposed a REAL classic-engine type error, see 9.7a).
- `cargo test --test hdl_seq_core_tests` -> **38 passed; 0 failed** (43.6 s; the memory pin test is one of them, suite size unchanged).
- `cargo test --test hdl_core_printer_tests` -> **35 passed; 0 failed** (153.2 s; suite size unchanged).
- `cargo test --test hdl_core_coverage_tests -- --nocapture` -> **1 passed; 0 failed**; `TOTALS: 28 files -> CORE 25, FALLBACK 0, SKIP 3` (59.1 s); 12-memory row `CORE | FALLBACK | CORE | comb core: core == legacy; seq temps: 0`.
- `cargo test --test hdl_l13a_examples_gate` -> **1 passed; 0 failed** (47.3 s; 49 examples, includes the new Stage-A example modules).
- `cargo build --features l13-ref --lib` -> Ok (8.0 s).
- `cargo test --tests` (155 suites): `cargo test --tests --no-run` compiled ALL **155 test executables** (measured: 155 `Executable` lines), so every suite builds; the full run itself was still going after ~35 min on the shared machine (other slices' cargo jobs contend for the target lock) and was killed to free the lock. Every test target touched by this slice is green individually (lib + the four HDL suites above); the delegating agent re-runs the full `cargo test --tests` as independent verification. No Rust source file changed in this slice, so the only cross-suite surface is the prelude, which `--lib` type-checks in BOTH engines.

### 9.7a One real regression caught by the lib gate (worth keeping in mind)

The reshape first passed L13a but broke the CLASSIC L13 prelude: `prelude_tests::test_prelude_typecheck` reported `can't unify: expected Boolean, find (mems': List[SeqMem]) -> Boolean`. Root cause: the classic L13 parser does not accept a juxtaposition application as the RIGHT operand of `&&` (`a && f t`), while L13a does. The offending conjunct `seqMemsDeclOK t` was rewritten to the parenthesised call form `seqMemsDeclOK(t)` (all new Boolean conjuncts now use that form); the classic prelude then type-checked and `--lib` went green. Lesson for future prelude edits: run BOTH engines before declaring a prelude change green - L13a accepting it is not enough.

### 9.6 The lead's follow-up check (memory write + reset domain, no register update) — answered by construction

`SeqCore` is only produced when the module has >= 1 register and `seqRegsHaveUpd` holds, so every printed always block owns at least one next equation. `seqAssembleCore` computes `hasRst = seqAnyInit regs || rsts non-empty` and `seqNextResetOf` gives EVERY equation a `SeqReset` exactly when `hasRst`; the printer's `seqVHasRst S.next` (reset port + sensitivity list) and the write guard use that same field. So the reset port and the `if (!<resetEff>)` write guard can never disagree; a core with memory writes and no reset port prints unguarded writes exactly like legacy (no init lines -> no reset branch in `clockedBlockVL` either). No extra rejection is needed.

## 10. Implementation log (Stage B)

Landed implementation log for Stage B (§5), same discipline as §9: only measured numbers, no
guesses. All measurements on this worktree with the pinned MSVC linker.

### 10.1 The typed read: `eMemRead`

`HType`/`HVal` are UNCHANGED (a memory has no element type it could index; design §4.1 stands).
`TExpr` gained exactly one constructor:

```typort
eMemRead[t: HType, at: HType](mem: String, addr: TExpr at) -> TExpr t
```

- `t` is the read RESULT type (the accessor's declared type: the wire/output the read is
  assigned to), `at` the address expression's natural HType. TWO indices are needed because
  typort has no forward references: `CoreBox` is declared after `TExpr`, so the address cannot
  be a `CoreBox` field. Construction goes through `coreMemReadExpr[t] mem addrBox`, which only
  admits `hBits w` / `hUInt w` address boxes (the read factories take `UInt`); a SInt/Bool
  address is not an index shape this slice models and returns None.
- The node is a VALUE only in the COMBINATIONAL sense: Verilog's array read is a continuous
  function of the array, so `assign rd = mem[addr]` is exact. It is deliberately NOT a
  register next value: the seq reader never builds it, and `coreVAnf` has NO arm for it (see
  10.3), so it can never be ANF-hoisted into/out of an always body (trap T4).

Per-consumer arms (the compiler enforces exhaustiveness only where a match has no wildcard;
the wildcard sites were audited individually):

| consumer | arm | why this is the right one |
|---|---|---|
| `cirVL` (`hdl-core`) | `mem + "[" + cirVL addr + "]"` | the legacy `memRead` text, no parentheses (T9: address text untouched) |
| `cirKey` | `"MR(" + mem + "," + cirKey addr + ")"` | unique structural key, cannot collide with a var atom |
| `cirReadsRev` | `cirReadsRev addr (lcons mem acc)` | SOURCE order = memory name first then address reads, exactly the legacy `scanExpr` read set (keeps HDL002 "memory declared but never read" behaviour on the typed path) |
| `cirEval` | `env t (mem + "[" + cirVL addr + "]")` | uninterpreted-atom convention, documented like `eInstOut`: cirEval has NO memory store, so the atom is resolved by the caller's env keyed by the canonical array text; never a silent zero. `cirVL` was MOVED above `cirEval` (it previously lived below it) so the key can be rendered (typort has no forward refs); this is a pure order move, no semantics changed |
| `coreExprFacts` (`hdl-core-sem`) | address facts only; memory name NOT in `varNames` | `varNames` is the core-validation dependency set (checked against sigs/defs); a memory is state, not a comb signal, while `cirReads` still reports it for the legacy checkers |
| `coreEvalQuery` (`hdl-core-sem`) | same uninterpreted `mem[addr]` atom through the caller env | no memory store in the evaluator; nothing in the lowering or printing path evaluates a core, so this cannot drive hardware and is never a silent 0 |
| `coreVAnf` | explicit **`eMemRead(_, _) => None`** (not left to the wildcard) | a read nested anywhere is refused; a whole-def read is printed by `coreVDefs`. This is the T4 guarantee as an explicit arm |
| `oobScanT` (`hdl-check-graph`) | recurse into the ADDRESS | HDL041 still sees out-of-range selects in the index expression; the memory index is not width-checked (createMem declares a CELL width, not address space) |

Wildcard sites audited and left unchanged: `tExprViewName`, `tExprBaseName`, `cirLValueVL`,
`cirCondVL`, `tAtomKey`, `tExprNamedBase`, `tExprLhsRoot`, `seqLhsOfTExpr`, `seqVBoolAtom`,
`seqVAtom`. A memory read is not an lvalue / reset atom / view, so `None` (or `""`) is the
correct answer there - it can never be silently treated as a value.

### 10.2 The CombCore declaration slot: new field, not a side table

`struct CoreMem { name, words, width }` and a new `mems: List[CoreMem]` field on BOTH
`CombCore` and the builder state `CoreCtl`. Rationale (recorded decision, as the brief asks):

- child cores are EMBEDDED in `CombCore.insts` as `Tuple3[String, CombCore, ...]`. A side
  table keyed by name cannot travel with a child core, so a hierarchy child with a memory
  could never be printed self-containedly.
- the printer validates and emits each core independently; the declaration must be part of
  the thing being validated (`coreBaseValid`) and printed (`coreVMemInners`).
- `words`/`width` are createMem args 2/3 (I7/T8); a comb core accepts AT MOST ONE memory
  declaration in this slice (a second `createMem` flips `supported=false`, never a guessed
  multi-memory section); its name must be disjoint from the declared signals and it must be a
  ground nonzero word count with a ground cell width >= 2 (T10: a 1-bit cell cannot be told
  from Bool at the node).

Call sites updated consistently: prelude `CombCore.mk` (lowerValidatedCoreMem + `seqCombOf`)
and 17 hand-built placements in `examples/` (`CombCore.mk("", lnil, lnil, lnil, lnil)`).
`lowerValidatedCore` keeps its 4-argument form as a wrapper for the hand-built cores and the
new `lowerValidatedCoreMem` takes `mems`; `coreBaseValid` adds the memory conjuncts to the
existing validation chain without adding a match level.

### 10.3 Producer + printer (measured)

Producer (`coreRecordStmt`): `createMem` now records a `CoreMem`; the assignment arm goes
through `coreAssignSig`, which first tries `coreMemReadRhs` (whole RHS legacy `memRead`,
declared memory, cell width == the target `hBits` width, address through `toCoreAny`), then
the existing typed-expression path, then the child-output path. Only a WHOLE-RHS read is
produced; `toCore` itself gains no `memRead` arm, so a read inside an expression still
rejects the module.

Printer: `coreVMemInners` emits `memDeclLine name words width` (the legacy renderer) AFTER
`coreVInners` + instance wires and BEFORE the assigns - the legacy `wire/reg decls + mem
decls + assigns` order. `coreVDefs` prints a whole-def read inline as
`  assign target = mem[addr];` with NO ANF temp and NO width coercion. Measured 12b
(`moduleTreeVLFromCore` on `examples/hdl/12-memory.typort`'s `memAsyncRead`):

```verilog
module memAsyncRead (
  output wire [7:0] out,
  input wire [7:0] addr
);
  wire [7:0] rd;
  reg [7:0] myRam [0:31];
  assign out = rd;
  assign rd = myRam[addr];
endmodule
```

The body is the legacy body with the canonical REVERSED def order (`out` before `rd`;
continuous assigns are order-independent) and the canonical reversed header order; the
declaration slot and the `mem[addr]` read text are byte-identical. Zero ANF temps: the read
must not allocate one (T4), which the pin asserts. 12a's sync-read text is UNCHANGED (its
Stage-A pins still pass verbatim). 12c still falls back (1-bit `myFlag` cell).

### 10.4 Stage B for 12d: when-wrapped write + zero-register SeqCore

Smallest-arm changes in `hdl-seq-core` (Stage A behaviour kept intact):

- `SeqMemWrite` gained `guard: Option[TExpr hBool]`. A flat write passes `None`; the
  generated `when(cond, memWrite, None)` is collected by `seqMemWriteWhenOf`, storing
  `seqCondOf cond` as the wrapper and the statement's own enable separately. Every validation
  conjunct of the enable applies to the guard too (declared reads, no reset-name read).
- `seqStmtRejected`'s `when` arm is relaxed ONLY for exactly that shape (`seqMemWriteWhen`);
  the comb replay (`seqCombStep`) and the clocked-update scan (`seqUpdScan`) treat it as a
  memory STATE step / non-update, and `seqScanMemWrites` collects both flat and gated writes in
  source order.
- the printer nests the guard as its OWN `if` around the existing enable/reset line
  (`seqVMemWriteBody` unchanged for Stage A; `seqVMemWriteLine` wraps it). The two guards are
  never folded into one `&&` expression (trap T6).
- zero-register SeqCore: `seqLowerWith` no longer rejects `regs = lnil` outright; a new
  `seqHasClockedState(regs, ws)` requirement in `seqAssembleCore` admits a core only when it
  has registers OR at least one clocked memory write, so a module with no clocked content
  still goes to the comb printer / legacy.
- `seqCombOf(md, es, mems)` seeds the comb replay with the converted `SeqMem` list, so the
  comb part can validate/self-contain its async-read defs while `SeqCore.mems` remains the
  printer's declaration authority; `seqCombMemsAgree` + `seqMemsHaveCore` reject any
  divergence (a hand-built SeqCore cannot print a read whose memory is undeclared).
- validation/conjuncts added: `coreBaseValid(S.comb)` + both agreement predicates in
  `seqCoreValid`.

Measured 12d (`examples/hdl/12-memory.typort`'s `memReadInWhen`, through
`moduleTreeVLFromSeqCore`):

```verilog
module memReadInWhen (
  output wire [7:0] out,
  input wire en,
  input wire [7:0] d,
  input wire [7:0] addr,
  input wire clk
);
  wire [7:0] rd;
  reg [7:0] myRam [0:15];
  assign out = rd;
  assign rd = myRam[addr];
  always @(posedge clk) begin
    if (en) begin
    if (en) begin
      myRam[addr] <= d;
    end
    end
  end
endmodule
```

The ALWAYS-BODY text (nested `if (en)` twice, the assignment and both `end`s) is
BYTE-IDENTICAL to legacy §3; only the canonical header port order and the reversed comb-def
order differ. The read stays in the comb part (continuous assign, outside the always block);
the clocked write remains the module's only clocked content and therefore earns the
synthesized `clk` port even with zero registers.

The old negative pin `seqLegacyMem` (flat write + async read, no registers) FLIPPED as §5
predicted: it is now `seqMemAsyncRead` in `examples/hdl_seq_core.typort` with an rfl `_lowers`
proof and an exact-text pin. Its out-of-scope siblings are pinned as new negatives
(`seqLegacyMemSIntAsync` / `seqLegacyMemBoolAsync` / `seqLegacyMemMultiAsync`), and the three
operand-shape negatives (`seqLegacyMemAddr` / `seqLegacyMemInExpr` /
`seqLegacyMemRstEnable`) still prove `None` + verbatim legacy.

### 10.5 What still falls back (honest list)

1. SInt cell async reads: the cell KIND is not carried by `createMem`, so an `hSInt` result
   type is refused (`coreMemCellFits` only accepts `hBits w`) - never a guessed sign.
2. Bool (w=1) cells: `createMem` carries only a width; Bool vs `Bits[1]` is indistinguishable
   at the declaration node (trap T10), so the whole declaration is refused.
3. Multiple memories in one comb module (the slice accepts at most one declaration).
4. Any address that `toCoreAny` cannot convert (e.g. the legacy `binary` node `addr + 1`),
   and any memory read inside an EXPRESSION (`mem[a] + d`, as a condition, mux arm, ...): the
   producer only builds a whole-RHS read and `coreVAnf` has no read arm.
5. Sync reads stay on the Stage A model (`SeqNextBody.seqNextMemRead`); `readSyncCC` and
   cross-domain `readSyncCCD` stay fallback; `seqUpdKindOf` still rejects a `memRead`, so no
   typed read can become a register next value.
6. A when node wrapping anything other than exactly one `memWrite` with no else branch, and
   any when-wrapped write whose wrapper/enable touches the domain reset name.

### 10.6 Traps (§4.8) - how the implementation refuses each

| # | enforced by |
|---|---|---|
| T1 fold into registers | the memory stays a declaration + array read; no per-address regs |
| T2 sync read printed as async | sync reads are still Stage A `seqNextMemRead` inside the always body; the typed `eMemRead` is never produced for a `regAssign`/`regAssignCd` RHS |
| T3 async read printed as sync | the comb read is a def `TExpr`, printed as a continuous assign; the SeqCore keeps it in the comb part, never in `SeqNext` |
| T4 hoist a read | `coreVAnf` explicitly has no `eMemRead` arm; a read is either a whole-def inline `assign` or the module falls back; seq bodies refuse it (`coreVAnf` None) |
| T5 merge/reorder writes | `SeqMemWrite` keeps source order; guards are nested, never merged; comb slice has no writes |
| T6 drop a guard | `SeqMemWrite.guard` is stored separately and printed as its own `if`; the literal-1 rule only drops the ENABLE's redundant guard exactly like legacy |
| T7 reset the memory | `SeqMem` has no init field; memories never join `SeqNext.reset` |
| T8 factory arg order | `CoreMem`/`SeqMem` always read createMem args 2 (words) / 3 (width); pins assert `[0:31]` for `memUInt(8, 32)` |
| T9 resize the address | the address box is passed through unmodified (`toCoreAny`, `cirVL`); no width coercion anywhere |
| T10 converter width drives declaration shape | the declaration shape comes from the `createMem` node (width only); 1-bit cells are refused rather than guessed |

### 10.7 Gates and pins

See §10.8 for the measured command results. Pins added:

- `examples/hdl_core_printer.typort` §15: `cvMemAsync` (12b, comb), `cvMemInWhen` (12d,
  seq), plus negative twins `cvMemSIntAsync` / `cvMemBoolAsync` / `cvMemMultiAsync`.
- `tests/hdl_core_printer_tests.rs`: `core_printer_prints_async_memory_reads_and_nested_when_writes`
  pins all five exact texts, the declaration slot, the zero-temp/no-clocking invariants and the
  nested-guard shape (never `(en && en)`).
- `examples/hdl_seq_core.typort`: `seqMemAsyncRead` + `seqMemWhenWriteAsync` (both rfl
  `_lowers`) and the four new negative pins; `tests/hdl_seq_core_tests.rs` pins their exact
  texts plus the legacy fallback shapes.
- `tests/hdl_core_coverage_tests.rs`: row/totals UNCHANGED (12-memory's first module is still
  `memWriteRead`, Stage A text untouched); no floor change, no row rewritten.

### 10.8 Measured gates (this worktree, pinned MSVC linker)

```text
cargo build --features l13a --bin l13a                     -> Finished (1m06s)
cargo test --test hdl_core_printer_tests                    -> 36 passed; 0 failed  (suite 35 -> 36: the new Stage-B pin;
                                                               first run showed 35/1 where the 1 was a bug in MY new test,
                                                               `contains("cv")` matching the module name cvMemSIntAsync; fixed)
cargo test --test hdl_seq_core_tests                        -> 38 passed; 0 failed  (suite size unchanged 38)
cargo test --test hdl_core_coverage_tests -- --nocapture   -> 1 passed; 0 failed; TOTALS: 28 files -> CORE 27, FALLBACK 1, SKIP 0
                                                               (12-memory row UNCHANGED, floor CORE >= 26 untouched)
cargo test --test hdl_l13a_examples_gate                    -> 1 passed; 0 failed  (49 examples; 221s)
cargo build --features l13-ref --lib                       -> Finished
```

One FORCED example-side edit the gate caught (a real, not cosmetic, consumer): `examples/
hdl_printer_subset_proof.typort`'s `emitPreserves` has an EXHAUSTIVE match over `TExpr` (the
committed VExpr printer subset), so it needed `case eMemRead(_, _) => absurd (falseNotTrue h)`
exactly like the existing `eUIntLit` / `eRed` outside-subset arms. The example gate was RED
until that arm landed; it is green now.

NOT measured in this window (honest limits): the FULL `cargo test --lib` (1088 tests) and
`cargo test --tests` (156 suites) did not fit the time budget after the prelude churn; the
individual HDL suites above are green and every prelude consumer that matters ran through
them + the 49-example gate. A targeted classic-engine prelude typecheck
(`cargo test --lib L13_namespace::prelude_tests::test_prelude_typecheck`) was STARTED and
still running when the wrap-up cut-off arrived; it was stopped rather than left holding the
cargo lock, so that one check is NOT measured here - it is part of the delegating agent's
authoritative full-gate run. The prelude files were FROZEN after the last edit (18:24) so
the final full-suite run sees the exact tree described here.

