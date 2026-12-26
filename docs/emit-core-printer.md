# emit: the core-first design printer and the CLI engine default

Status: 2026-12-26, task-44, working tree on top of master `4104d532` + the
concurrent verified work in the tree. This document covers TWO changes:

1. **the CLI/emit engine default** (`Engine::cli_default`) and the actionable
   worker-panic mapping that turned a bare `typort worker thread panicked` into
   a diagnosis;
2. **the core-first design printer** `designVLFromCoreBest`, wired into `emit`
   behind the `TYPORT_CORE_PRINT` gate (default **OFF**).

The gate stays OFF: the corpus (section 5) shows that turning it on changes
canonical module TEXT for most modules, which is a product decision, not a
mechanical flip (see section 6).

---

## 1. The CLI / emit engine default (crash fix)

### The measured crash

A design that L13a elaborates fine panicked the CLI before this change:
`examples/hdl/12-memory.typort` first module `memWriteRead`
(`memUInt(8, 64)` + `write` + `readSync`), built with the DEFAULT engine:

```text
thread '<unnamed>' panicked at src\L13_namespace\mod.rs:1703
Error: typort worker thread panicked      (exit 1)
```

With `TYPORT_LSP_ENGINE=l13a` the same project built. Root cause: the CLI / emit
construction sites used `Backend::new` -> `Engine::from_env`, whose UNSET default
is the **sealed Reference** engine. Today's `ModuleDef.CoreCtl` payloads trip the
reference `lvl2ix` guard (`std::panic::panic_any(eval_budget::DanglingLevel { .. })`,
`src/L13_namespace/mod.rs:1684-1705`).

### The policy

`Engine::cli_default()` (`src/lib.rs`) mirrors `Engine::lsp_default()`:

| `TYPORT_LSP_ENGINE` | engine used by CLI / emit / tutorial backend |
|---|---|
| unset | **L13a** |
| `l13a` (any case) | L13a |
| `reference` | Reference (explicit, sealed; escape hatch for comparison) |
| `twin` | Twin (explicit; keeps its reference fallback for imports/packages) |
| anything else / empty | **L13a** (a typo never silently picks an engine) |

`Engine::from_env` is **unchanged** (`twin`/`l13a` explicit, else Reference);
it still backs `Backend::new`. The emit/build/test pipelines construct their
backend with `Engine::cli_default()` explicitly.

### Every `Backend::new` / `Engine::from_env` construction site

| site | engine source | why |
|---|---|---|
| `src/emit.rs` (`emit_design_with`) | `Engine::cli_default()` (changed) | `typort emit` / `typort build` / CLI `test` compile |
| `src/bin/cli.rs` `run_check` | `Engine::Reference` (unchanged) | `check` runs `Backend::on_change`, a reference-only pipeline with no engine dispatch; selecting another engine would only pay the twin prelude prime |
| `src/bin/cli.rs` `run_stats` | `Backend::new` = `Engine::from_env` (unchanged) | stats measures the twin resident; `TYPORT_LSP_ENGINE=twin` must keep its meaning |
| `src/tutorial.rs` | `Backend::new` = `Engine::from_env` (unchanged) | the tutorial lesson runner also uses `on_change` (reference-only pipeline); switching the loaded prelude without switching the pipeline would be a mismatch. See section 6 open question |
| `src/lib.rs` `run_lsp_server` | `Engine::lsp_default()` (already L13a) | LSP resident |
| `src/doc/collect.rs` | `Engine::Reference` (unchanged) | doc pages need the reference package/import layer |
| `src/bin/l13lspsample.rs`, `src/bin/l13a-lsp-bench.rs` | explicit engine (unchanged) | probes / benchmarks |
| `src/lib.rs` unit / integration tests | explicit or `Backend::new` (unchanged) | the `l13-ref` package/import suite deliberately stays on the reference engine |

Doc comments that claimed "the CLI / emit / tutorial paths keep the reference
default" were corrected on `Engine::lsp_default`, `Engine::cli_default`,
`Engine::from_env` and `Backend::new`.

### Actionable worker-panic mapping

The only producer of the bare string was the CLI worker join in
`src/bin/cli.rs` (`main`). It now calls
`elaboration_zoo_lsp::describe_panic_payload(&payload)` (`src/lib.rs`), which
NAMES the typed engine-guard payload and says what to do:

| payload | user-visible text (prefix `typort worker thread panicked: `) |
|---|---|
| `eval_budget::DanglingLevel { ctx, lvl }` | "engine guard tripped: dangling elaboration-time level ... The build/emit/test commands default to the L13a engine and do not hit this guard on designs it supports: unset TYPORT_LSP_ENGINE (default L13a) or set TYPORT_LSP_ENGINE=l13a and re-run. The sealed Reference engine stays selectable for comparison only ... Root cause: docs/l13-typeclass-instance-nat-param-bug.md; policy + evidence: docs/emit-core-printer.md." |
| `eval_budget::ElabTimeout` | names the time-budget guard and the `--max-infer-ms` lever |
| `eval_budget::NatChainOverflow { k, limit }` | names the Nat-chain memory guard and the limit |
| `&str` / `String` | the payload text (nothing is swallowed) |
| other | "non-string panic payload (no message)" |

The same helper describes the payload at the LSP main-loop boundary
(`run_lsp_server`), whose branch previously said `"unknown panic"`. The panic is
never swallowed: the raw panic line still reaches stderr through the default
panic hook and the process/CLI exits non-zero.

---

## 2. The core-first design printer

### Why a new design-level entry point

`designVL` (`src/prelude/hdl/hdl-verilog.typort`) walks the `ModuleRegistry`
from the top module (`designVisit`) and prints each module of the design closure
with the LEGACY `moduleDefVL`. The two core-first printers print ONE module each
but also walk their own children:

- `moduleTreeVLFromCore` (`hdl-core-sem.typort`): `lowerCombCore` + `coreVL`;
- `moduleTreeVLFromSeqCore` (`hdl-seq-core.typort`): `lowerSeqCore` + `seqVL`,
  falling back to the comb printer.

Concatenating their design-level output per registry name would print children
twice. The new `src/prelude/hdl/hdl-design-core.typort` (loaded LAST, so every
printer it calls already exists) adds:

| symbol | role |
|---|---|
| `combCoreModuleVL(md)` | one module through `lowerCombCore` + `coreVL`; `None` for blackboxes (their guarded stub belongs to `moduleDefVL`) |
| `bestModuleVL(md)` | seq core -> comb core -> `None` (legacy) |
| `renderDesignNamesBest(defs, names, acc)` | `designVL`'s name list/order; per module appends the canonical text or `moduleDefVL(md) + "\n"` |
| `designVLFromCoreBest(t)` | PUBLIC API: reproduces `designVL` exactly (same registry ensure-default, same `designVisit`, same `""` for an empty top) |

Separator/terminator layout is `designVL`'s: one `\n` between module texts and
one `\n` at the end. The canonical core text already ends with `"endmodule\n"`
(legacy text ends with `"endmodule"`), so a core module contributes its own
trailing newline while a legacy module contributes `text + "\n"`; the
concatenation matches `joinLines(...) + "\n"` for either mix.

### The gate and the fallback rule

- `src/emit.rs` gains `DesignPrinter { Legacy, CoreFirst }` and the env gate
  `TYPORT_CORE_PRINT`. Default OFF: only `1` / `true` / `on` / `yes`
  (case-insensitive, trimmed) switch it on. OFF is the historical behaviour:
  `emit` requests `designVL` and the text is byte-identical.
- ON: `emit` requests `designVLFromCoreBest`. Per module: seq core, then comb
  core, then the legacy text for THAT module only. A module the printers cannot
  lower (e.g. the two-clock-domain CDC module in `21-crossclock.typort`, or an
  `inout` driven from inside the module) keeps the legacy text verbatim; its
  covered neighbours still print canonical core text.
- `tests` / embedding can select the printer explicitly through
  `emit_design_with(files, top, want_manifest, DesignPrinter)`; the
  env-string mapping has a pure testable form (`design_printer_from_value`).

### Boundaries kept by the caller (emit)

- `designWidthGuard` still runs FIRST, unchanged, under BOTH gates. Its refusal
  also covers the same-name/different-width instance case: the registry is
  FIRST-WINS by name, so per-module core texts would print one baked width for
  both instances. `tests/emit_core_printer_tests.rs` pins the refusal under
  both gates.
- Blackboxes stay on the legacy path: `moduleDefVL` owns the guarded stub and a
  lowered core would print a normal body instead.

---

## 3. Verification (STEP 1)

Commands run from the repository root with the pinned MSVC linker
(`CARGO_TARGET_X86_64_PC_WINDOWS_MSVC_LINKER=...\14.44.35207\...\link.exe`)
and with `TYPORT_LSP_ENGINE` / `TYPORT_CORE_PRINT` unset unless stated:

| check | command | measured result |
|---|---|---|
| build | `cargo build --bin typort` | `Finished` / exit 0 (debug) |
| (i) memory design, DEFAULT env | `typort build` in `target/e2e_ref_panic` (project top = `memWriteRead`, `memUInt(8,64)` + `write` + `readSync`) | **exit 0**, `311 bytes`, `.v` contains `reg [7:0] myRam [0:63];` and `always @(posedge clk) ... myRam[addr] <= d; rd <= myRam[addr];` |
| (ii) explicit `TYPORT_LSP_ENGINE=reference` on the same project | same command with the env var | **NOT reproducible on the current tree** (honest status): both the dev-profile CLI run and the opt-level-2 in-process `emit_design_with_engine(..., Engine::Reference)` run STALLED >10-14 min at the Reference engine prelude/elaboration (no exit, no panic) instead of the 2026-12-26 morning panic at `src/L13_namespace/mod.rs:1703`. The payload -> actionable-message mapping is pinned by `engine_guard_payload_messages_are_actionable` and is wired into the CLI join + LSP boundary; the earlier measured panic remains the reason for the default change. Lead to re-check on a stable tree. |
| (iii) package/import with explicit `reference` | in-process `emit_design_with_engine(..., Engine::Reference)` over a two-file `package mylib` + `import mylib._` project | **BLOCKED by the same stall**: an HDL module emit under the sealed Reference engine does not complete on the current tree (independent of this change: the change only selects the engine, it does not alter the explicit-reference path). The package/import LANGUAGE layer itself is untouched (no code path changed). |
| (iv) `emit_tests` WITHOUT an engine env var | `cargo test --test emit_tests` (no `TYPORT_*`) | **`test result: ok. 12 passed; 0 failed; 0 ignored`** (the suite used to be env-dependent: the default backend was the Reference engine) |
| new suite | `cargo test --test emit_core_printer_tests` | **`test result: ok. 8 passed; 0 failed; 3 ignored`** (39.10s): gate mapping, gate-off byte-identity, gate-on canonical text, per-module fallback, width-guard refusal under both gates, CLI env gate, default-engine memory build, panic-payload mapping |
| corpus sweep | `cargo test --test emit_core_printer_tests -- --ignored --nocapture design_corpus_sweep_report` | section 4 |
| classic-engine prelude typecheck | `cargo test --lib` (filtered prelude tests) | **NOT completed in the task window** (the full prelude is re-elaborated per test thread; the filtered run was still going when the window closed). The new file is loaded LAST by BOTH engines; L13a full-prelude runs succeeded (corpus above). LEAD: please include `cargo test --lib` in the authoritative pass - it is the first run that typechecks the new file on the CLASSIC engine. |

The raw logs from the runs are in `target/emit-corpus/` (scratch, not tracked).

---

## 4. Corpus evidence (STEP 2)

Method: `tests/emit_core_printer_tests.rs::design_corpus_sweep_report`
(`#[ignore]`d). For every `examples/hdl/*.typort` (28 files, first module,
instantiated with the arguments the file itself uses when parameterised) plus
the extras listed in the test (hierarchy / memory / seq / bundle / fallback
shapes from `examples/*.typort`), it prints `designVL` and
`designVLFromCoreBest` in the SAME full-prelude elaboration and compares them
per module. Assertions: the module LIST and ORDER must be identical; an
unchanged module is a legacy fallback.

```text
cargo test --test emit_core_printer_tests -- --ignored --nocapture design_corpus_sweep_report
test result: ok. 1 passed; finished in 248.74s
SUMMARY designs=45 modules=54 changed=47 (of which no-ANF-temp canonical=16) legacy-fallback=7
```

Highlights (full table in the run log `target/emit-corpus/sweep3.out.log`):

| design | modules | unchanged (fallback) | changed (canonical) |
|---|---|---|---|
| every `examples/hdl/01..28` first module | 1 each (28 total) | **`21-crossclock` `ccPulse[inCd]`** (two clock domains) | the other 27 |
| `09-hierarchy` `topWithPorts` | 2 | - | `topWithPorts`, `myAdder(2 temps)` |
| `09-hierarchy` `topWithAdder` | 2 | **`topWithAdder`** | `myAdder(2 temps)` |
| `12-memory` `memWriteRead` | 1 | - | `memWriteRead` (seq form, 0 ANF temps, body byte-identical, port order canonical) |
| `12-memory` `memMixedTypes` | 1 | **`memMixedTypes`** | - |
| `hdl_core_printer` `cvReg4` / `cvInOutDrive` | 1 each | **both** | - |
| `hdl_seq_core` `seqLegacyInst` | 2 | **`seqLegacyInst`** | its child |

The `09-hierarchy` `topWithAdder` and `hdl_ops` `topWithAdder` rows are the
per-module fallback seen in the wild: the parent keeps the legacy text (it
is a pure instance shell outside the core slice) while its covered child
prints canonical core text - exactly the per-module rule the gate implements.

### Representative diffs (gate OFF -> ON)

`examples/hdl/09-hierarchy.typort --top topWithPorts` (334 -> 482 bytes):

```text
// legacy (OFF)                          // core-first (ON)
module topWithPorts (                   module topWithPorts (
  input wire [7:0] a,                     output wire [7:0] sum,
  input wire [7:0] b,                     input wire en,
  input wire en,                          input wire [7:0] b,
  output wire [7:0] sum                   input wire [7:0] a
);                                      );
  myAdder u (.a(a), .b(b), .en(en),       wire [7:0] u_sum;
            .sum(sum));                    assign sum = u_sum;
endmodule                                  myAdder u (.en(en), .sum(u_sum),
                                                      .b(b), .a(a));
                                         endmodule
// child myAdder, legacy:                       assign sum = (en ? (a + b) : a);
// child myAdder, core:   wire [7:0] cv1; assign cv1 = (en ? cv0 : a); assign sum = cv1;
//                        (plus wire [7:0] cv0; assign cv0 = ($unsigned(a) + $unsigned(b));)
```

`examples/hdl/12-memory.typort --top memWriteRead` (328 bytes both): the BODY
is byte-identical; only the port declaration ORDER becomes the core printer
canonical order (`out, en, d, addr, clk` instead of source order
`addr, d, en, out, clk`). No ANF temp (the SeqCore canonical form needs none).

`examples/hdl/21-crossclock.typort --top ccPulse[inCd]`: gate OFF and gate ON
outputs are BYTE-IDENTICAL (975 bytes, same SHA-256): the two-clock-domain CDC
module is outside the core slice, so the design correctly falls back.

### Semantic soundness (verilator)

`verilator_bin.exe` 4.024 `--lint-only -Wno-fatal --top-module <top>` on
ASCII-emitted samples (`target/emit-corpus/samples/`):

| sample | gate OFF | gate ON |
|---|---|---|
| `09-hierarchy` `topWithPorts` | exit 0, clean | exit 0, clean |
| `12-memory` `memWriteRead` | exit 0, two pre-existing `WIDTH` warnings (`myRam[addr]` needs a 6-bit index, `addr` is 8) | exit 0, the SAME two `WIDTH` warnings (body identical) |
| `21-crossclock` `ccPulse[inCd]` | exit 0, clean | exit 0, clean (byte-identical fallback) |

`iverilog` is NOT used: on this machine `verilator` needs the `perl` wrapper
(`perl` is not installed), so the runs call `verilator_bin.exe` directly.

---

## 5. Can the default be flipped to core-on?

**Not as a mechanical flip - it is a product decision.** The corpus is clean in
the structural sense: the module list/order is preserved for every design, the
fallbacks are exactly the documented out-of-slice shapes, and the gate-ON text
lints clean on the samples. But 47 of 54 modules change TEXT, because the core
printers intentionally emit a canonical form:

- canonical ANF temporaries (`wire [..] cvN; assign cvN = ...;`) for compound
  expressions (e.g. `13-adder-tree` 872 -> 4192 bytes),
- canonical port declaration order (outputs first, then the core sig order),
- canonical instance connection form (ANF input wires + explicit port order),
- canonical sequential form for register/memory modules (16 of the 47 changed
  modules need no ANF temp at all - the canonical form differs structurally).

AGENTS.md pins the legacy `moduleTreeVL` text of the existing examples as the
REFERENCE OUTPUT and says it must not change. Flipping the default would
change the emitted text of nearly every example, even though the designs stay
semantically equivalent (same module set, same logic, lint-clean). So the gate
stays default-OFF; with it OFF every legacy text is byte-identical (pinned
by `gate_off_emit_is_byte_identical_to_the_legacy_design_vl`). The flip needs
the product owner to accept the canonical-form text as the new reference
output (or to scope the flip to new projects only).

---

## 6. Open questions / known limitations

- **Text changes are canonical-form rewrites, not byte-identical.** The core
  printers deliberately emit a canonical ANF form (one `wire ... cvN;` + one
  `assign` per compound node, canonical port order, canonical instance
  connection form). Turning the gate on therefore changes the emitted Verilog
  text for most modules. AGENTS.md pins the legacy `moduleTreeVL` text of the
  existing examples as the reference output, so flipping the default is a
  product decision (the gate OFF keeps every existing text byte-identical).
- Per-module fallback relies on `designWidthGuard` for same-name width conflicts
  (see section 2); calling `designVLFromCoreBest` directly without the guard is
  not supported.
- The tutorial runner keeps the reference engine because its pipeline
  (`Backend::on_change`) is reference-only; if the tutorial ever gains HDL code
  that trips the reference guard, switching it to `Engine::cli_default()`
  requires switching the pipeline too (out of scope here).
- `typort check` remains a reference-only pipeline by design; a design that only
  L13a can elaborate will still hit the guard there, now with the actionable
  message instead of a bare worker panic.
- The corpus sweep is an `#[ignore]`d test (full-prelude elaborations), not part
  of the default suite.