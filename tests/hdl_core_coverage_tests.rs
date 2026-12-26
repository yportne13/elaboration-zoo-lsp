//! Per-example coverage report for the core-first Verilog printers.
//!
//! The two core-first printers (`moduleTreeVLFromCore` in hdl-core-sem,
//! `moduleTreeVLFromSeqCore` in hdl-seq-core) are only exercised by a handful of
//! hand-written examples. This test walks EVERY `examples/hdl/*.typort`, builds a
//! probe that appends one print per printer for the file's FIRST module, runs it
//! through the L13a full prelude, and reports whether the core path actually
//! emitted ANF temporaries (`wire [..] cvN;`) or fell back to the legacy text.
//!
//! Run with `-- --nocapture` to see the table:
//!
//! ```text
//! cargo test --test hdl_core_coverage_tests -- --nocapture
//! ```
//!
//! Classification (per file):
//! - CORE     -> Ok and the probe section contains at least one ANF temp
//!               (`wire [..] cvN;`); the module was printed by the core printer.
//! - FALLBACK -> Ok but no ANF temp in the probe section (the design fell back to
//!               the legacy `moduleTreeVL` text, or is degenerate enough that no
//!               compound node needed a temp). A reference probe also prints the
//!               legacy `moduleTreeVL` text for the same tree, so the report can
//!               say whether the core output is byte-identical to it (the
//!               fallback contract) or differs with no temp (worth investigating).
//! - SKIP     -> the file's first module is parameterized (`.create` needs
//!               explicit arguments) or the probe itself failed to elaborate
//!               (some examples may use constructs the prelude rejects). Skips are
//!               recorded, never fatal.
//!
//! Parameterised first modules are measured when the file has an entry in
//! `FIRST_MODULE_CREATE_ARGS`: the probe instantiates the module with the SAME
//! concrete arguments the example itself uses, so the row gets a real verdict
//! instead of a guess. A parameterised module without an entry stays SKIP.
//!
//! The report is generated from the same run; the maintained copy lives in
//! `docs/hdl-core-printer-coverage.md`.

use std::path::PathBuf;

/// Conservative floor on the number of CORE files (27 measured after the
/// parameterised-first-module slice, task-43: `01-basics` / `09-hierarchy` /
/// `21-crossclock` are now instantiated with the example's own `.create[...]`
/// arguments instead of being skipped; `basicDecls[8]` and `myAdder[8]` print
/// through a core printer, while `ccPulse[inCd]` - a two-clock-domain CDC
/// module outside the single-async-domain SeqCore slice - honestly stays
/// FALLBACK, so 27 of 28 files are CORE). The gate keeps one file of slack so a
/// single example's shape change does not fail the build silently. A drop means
/// a silent regression in the core-first printers; raise it when coverage
/// improves, never lower it to make the test pass.
const CORE_FLOOR: usize = 26;

/// Explicit `.create[...]` arguments for files whose FIRST module is
/// parameterised. A `module name[w: Nat]` / `module name[inCd]` has no default
/// arguments, so the probe must instantiate it with a concrete value; inventing
/// one would measure a module the file does not demonstrate. Every entry mirrors
/// the instantiation the EXAMPLE itself uses for that module:
///
/// - `01-basics.typort`    -> `basicDecls.create[8]`   (the file's 01a print; the
///   module's `[w: Nat]` width, and every other module in the file uses 8),
/// - `09-hierarchy.typort` -> `myAdder.create[8]`     (the file instantiates
///   `myAdder` at width 8 in `topWithAdder` / `topWithPorts` / `buildMultiTree`),
/// - `21-crossclock.typort` -> `ccPulse.create[inCd]` (the file's `inCd` domain,
///   `ClockDomain.mk "clkA" "rstA" Async RisingEdge ActiveHigh`; the 21a print
///   instantiates with exactly this),
///
/// A parameterised first module WITHOUT an entry stays SKIP: its arguments must
/// not be guessed. Non-parameterised files never consult this table, so their
/// probe source is byte-identical to the historical runs.
const FIRST_MODULE_CREATE_ARGS: &[(&str, &str)] = &[
    ("01-basics.typort", "8"),
    ("09-hierarchy.typort", "8"),
    ("21-crossclock.typort", "inCd"),
];

/// The `.create[...]` argument list recorded for a file, if any.
fn create_args_for(file: &str) -> Option<&'static str> {
    FIRST_MODULE_CREATE_ARGS
        .iter()
        .find(|(name, _)| *name == file)
        .map(|(_, args)| *args)
}

/// `moduleTreeVLFromSeqCore` lives in the hdl-seq-core prelude; guard the seq
/// probe on the symbol actually being defined so the test degrades gracefully if
/// that file is split/renamed.
const SEQ_CORE_PRELUDE: &str = include_str!("../src/prelude/hdl/hdl-seq-core.typort");
const SEQ_CORE_SYMBOL: &str = "def moduleTreeVLFromSeqCore";

const CORE_MARKER: &str = "=== coverage-probe: core-first printer ===";
const SEQ_MARKER: &str = "=== coverage-probe: seq-core printer ===";
const LEGACY_MARKER: &str = "=== coverage-probe: legacy printer ===";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Verdict {
    Core,
    Fallback,
    Skip,
}

impl Verdict {
    fn label(self) -> &'static str {
        match self {
            Verdict::Core => "CORE",
            Verdict::Fallback => "FALLBACK",
            Verdict::Skip => "SKIP",
        }
    }
}

struct Row {
    file: String,
    module: String,
    core: Verdict,
    seq: Verdict,
    verdict: Verdict,
    reason: String,
}

/// Blanks out `//` line comments, `/* */` block comments and string-literal
/// bodies (newlines preserved) so the module scan sees only real code.
fn strip_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut chars = src.chars().peekable();
    // 0 = code, 1 = line comment, 2 = block comment, 3 = string literal
    let mut state = 0u8;
    while let Some(c) = chars.next() {
        match state {
            0 => {
                if c == '/' {
                    match chars.peek() {
                        Some(&'/') => {
                            chars.next();
                            state = 1;
                            out.push_str("  ");
                        }
                        Some(&'*') => {
                            chars.next();
                            state = 2;
                            out.push_str("  ");
                        }
                        _ => out.push('/'),
                    }
                } else if c == '"' {
                    state = 3;
                    out.push(c);
                } else {
                    out.push(c);
                }
            }
            1 => {
                if c == '\n' {
                    state = 0;
                    out.push('\n');
                } else {
                    out.push(' ');
                }
            }
            2 => {
                if c == '*' && chars.peek() == Some(&'/') {
                    chars.next();
                    state = 0;
                    out.push_str("  ");
                } else if c == '\n' {
                    out.push('\n');
                } else {
                    out.push(' ');
                }
            }
            3 => {
                out.push(c);
                if c == '\\' {
                    if let Some(next) = chars.next() {
                        out.push(next);
                    }
                } else if c == '"' {
                    state = 0;
                }
            }
            _ => unreachable!(),
        }
    }
    out
}

/// First `module <Name>` declaration in the (comment-stripped) file, plus whether
/// it carries a parameter list (`module name[w: Nat]`). Accepts the three header
/// shapes used by the examples: `module n {`, `module n[...] {`, `module n(`
/// (Verilog-style) and `module n` with the port list on following lines.
fn first_module(stripped: &str) -> Option<(String, bool)> {
    for line in stripped.lines() {
        let t = line.trim_start();
        let Some(rest) = t.strip_prefix("module") else {
            continue;
        };
        // Reject identifiers that merely start with `module`.
        if !rest.starts_with(|c: char| c.is_whitespace()) {
            continue;
        }
        let rest = rest.trim_start();
        let name_end = rest
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(rest.len());
        if name_end == 0 {
            continue;
        }
        let name = &rest[..name_end];
        let tail = rest[name_end..].trim_start();
        let parameterized = tail.starts_with('[');
        let accepted = tail.is_empty()
            || tail.starts_with('{')
            || tail.starts_with('(')
            || parameterized;
        if accepted {
            return Some((name.to_string(), parameterized));
        }
    }
    None
}

/// Original file text plus a legacy reference print and the
/// `println(moduleTreeVLFromCore(...))` / `println(moduleTreeVLFromSeqCore(...))` tail.
///
/// `create_args` is the recorded `.create[...]` argument list of a parameterised
/// first module, or `None` (non-parameterised: the probe keeps the exact
/// historical `<Name>.create` spelling).
fn probe_source(file_src: &str, module: &str, with_seq: bool, create_args: Option<&str>) -> String {
    let mut src = String::with_capacity(file_src.len() + 256);
    src.push_str(file_src);
    // `<Name>.create` or `<Name>.create[args]`; `None` renders exactly the
    // historical `.create` text, so non-parameterised probes do not change.
    let create = match create_args {
        Some(args) => format!("{module}.create[{args}]"),
        None => format!("{module}.create"),
    };
    // Reference: the legacy printer for the exact same tree. `moduleTreeVLFromCore`
    // falls back by returning this text verbatim, so equality is fallback evidence.
    src.push_str("\nprintln(\"");
    src.push_str(LEGACY_MARKER);
    src.push_str("\")\n");
    src.push_str("println(moduleTreeVL(");
    src.push_str(&create);
    src.push_str(".tree))\n");
    src.push_str("println(\"");
    src.push_str(CORE_MARKER);
    src.push_str("\")\n");
    src.push_str("println(moduleTreeVLFromCore(");
    src.push_str(&create);
    src.push_str(".tree))\n");
    if with_seq {
        src.push_str("println(\"");
        src.push_str(SEQ_MARKER);
        src.push_str("\")\n");
        src.push_str("println(moduleTreeVLFromSeqCore(");
        src.push_str(&create);
        src.push_str(".tree))\n");
    }
    // Honest CORE signal: did the lowering actually produce a core? A core-printed
    // module may emit ZERO ANF temps (a bare register equation), so the temp count
    // alone under-reports. These predicates are pure reads of the prelude entry points.
    src.push_str("\ndef boolToStr2(b: Boolean): String = match b {\n");
    src.push_str("    case true => \"1\"\n");
    src.push_str("    case false => \"0\"\n");
    src.push_str("}\n");
    src.push_str("def lowerOkComb(t: ModuleTree): Boolean = match lowerCombCore (headModuleDef t.data) {\n");
    src.push_str("    case None => false\n");
    src.push_str("    case Some(_) => true\n");
    src.push_str("}\n");
    src.push_str("def lowerOkSeq(t: ModuleTree): Boolean = match lowerSeqCore (headModuleDef t.data) {\n");
    src.push_str("    case None => false\n");
    src.push_str("    case Some(_) => true\n");
    src.push_str("}\n");
    src.push_str("println(\"COVDIRECT|\")\n");
    src.push_str("println((boolToStr2 (lowerOkComb(");
    src.push_str(&create);
    src.push_str(".tree))) + (boolToStr2 (lowerOkSeq(");
    src.push_str(&create);
    src.push_str(".tree))))\n");
    src
}

/// Number of core-printer ANF temporaries in a printed section: wire
/// declarations whose final token is exactly `cv<digits>` (e.g. `wire [3:0] cv2;`,
/// `wire signed [3:0] cv0;`, `wire cv0;`).
fn anf_temp_count(out: &str) -> usize {
    let mut count = 0;
    for line in out.lines() {
        let t = line.trim();
        if !t.starts_with("wire") {
            continue;
        }
        let Some(last) = t.split_whitespace().last() else {
            continue;
        };
        let Some(name) = last.strip_suffix(';') else {
            continue;
        };
        if let Some(digits) = name.strip_prefix("cv") {
            if !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit()) {
                count += 1;
            }
        }
    }
    count
}

/// Text after `marker` (the probe sections are appended in order).
fn after_marker<'a>(out: &'a str, marker: &str) -> Option<&'a str> {
    out.split_once(marker).map(|(_, rest)| rest)
}

/// Text strictly between `start` and `end` (the end may be absent for the last
/// probe section).
fn between<'a>(out: &'a str, start: &str, end: &str) -> Option<&'a str> {
    let after = after_marker(out, start)?;
    match after.split_once(end) {
        Some((mid, _)) => Some(mid),
        None => Some(after),
    }
}

/// Printed text of a probe section with the elaboration check warnings
/// (`[hdl][warning] ...` / `[typort][warning] ...`) removed, so the core and
/// legacy outputs of the SAME tree can be compared structurally.
fn probe_text(section: &str) -> String {
    section
        .lines()
        .filter(|l| !l.starts_with("[hdl][warning]") && !l.starts_with("[typort][warning]"))
        .collect::<Vec<_>>()
        .join("\n")
}

/// One-line, markdown-safe error text.
fn error_line(msg: &str) -> String {
    let first = msg.lines().next().unwrap_or("").trim();
    let mut s = String::from(first);
    let cap = 160;
    if s.chars().count() > cap {
        s = s.chars().take(cap).collect::<String>();
        s.push_str("...");
    }
    s.replace('|', "/").replace('\n', " ")
}

/// The prelude elaborates each file on a deep recursion stack; like
/// `with_big_stack_legacy` in the L13 lib tests, run on a 512 MiB thread so the
/// test does not depend on the ambient `RUST_MIN_STACK`.
fn with_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    match std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(f)
        .expect("spawn big-stack coverage thread")
        .join()
    {
        Ok(v) => v,
        Err(e) => std::panic::resume_unwind(e),
    }
}

fn run_report() -> Vec<Row> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("hdl");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("read_dir {} failed: {e}", dir.display()))
        .filter_map(|entry| entry.ok())
        .map(|entry| entry.path())
        .filter(|p| p.extension().map_or(false, |ext| ext == "typort"))
        .collect();
    files.sort();
    assert!(
        files.len() >= 25,
        "expected ~28 examples/hdl/*.typort files, found {} in {} (directory moved?)",
        files.len(),
        dir.display()
    );

    let with_seq = SEQ_CORE_PRELUDE.contains(SEQ_CORE_SYMBOL);
    let mut rows: Vec<Row> = Vec::new();
    for path in &files {
        let file = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("?")
            .to_string();
        let text = std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("read {} failed: {e}", path.display()));
        let Some((module, parameterized)) = first_module(&strip_comments(&text)) else {
            rows.push(Row {
                file,
                module: "-".to_string(),
                core: Verdict::Skip,
                seq: Verdict::Skip,
                verdict: Verdict::Skip,
                reason: "no `module` declaration found".to_string(),
            });
            continue;
        };
        // Parameterised modules are only measured with RECORDED arguments; a
        // parameterised module with no table entry keeps the historical SKIP.
        let create_args = if parameterized { create_args_for(&file) } else { None };
        if parameterized && create_args.is_none() {
            rows.push(Row {
                file,
                module: format!("{module}[...]"),
                core: Verdict::Skip,
                seq: Verdict::Skip,
                verdict: Verdict::Skip,
                reason: "parameterized first module: `.create` needs explicit arguments (step 5)".to_string(),
            });
            continue;
        }
        let module_label = match create_args {
            Some(args) => format!("{module}[{args}]"),
            None => module.clone(),
        };
        let probe = probe_source(&text, &module, with_seq, create_args);
        match elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(&probe, 0) {
            Ok(out) => {
                let legacy_section = between(&out, LEGACY_MARKER, CORE_MARKER).unwrap_or("");
                // The core section ends where the seq probe starts; otherwise the
                // seq printer's ANF temps would be counted as comb-core temps.
                let core_section = if with_seq {
                    between(&out, CORE_MARKER, SEQ_MARKER).unwrap_or("")
                } else {
                    after_marker(&out, CORE_MARKER).unwrap_or("")
                };
                let seq_section = if with_seq {
                    after_marker(&out, SEQ_MARKER).unwrap_or("")
                } else {
                    ""
                };
                let core_temps = anf_temp_count(core_section);
                let seq_temps = anf_temp_count(seq_section);
                // Fallback contract: `moduleTreeVLFromCore` returns `moduleTreeVL t`
                // verbatim, so identical text is positive evidence of a fallback.
                let core_matches_legacy = probe_text(core_section) == probe_text(legacy_section);
                // COVDIRECT|<comb>|<seq>: 1 = the lowering produced a core for this tree.
                // The flags are printed on the line AFTER the marker line.
                let direct = after_marker(&out, "COVDIRECT|")
                    .map(|t| {
                        t.trim_start_matches('\n')
                            .split('\n')
                            .next()
                            .unwrap_or("")
                            .trim()
                            .to_string()
                    })
                    .unwrap_or_default();
                let direct_comb = direct.starts_with('1');
                let direct_seq = with_seq && direct.chars().nth(1) == Some('1');
                let core = if direct_comb || core_temps > 0 { Verdict::Core } else { Verdict::Fallback };
                let seq = if !with_seq {
                    Verdict::Skip
                } else if direct_seq || seq_temps > 0 {
                    Verdict::Core
                } else {
                    Verdict::Fallback
                };
                let verdict = if core == Verdict::Core || seq == Verdict::Core {
                    Verdict::Core
                } else {
                    Verdict::Fallback
                };
                let fallback_evidence = if core_matches_legacy {
                    "core == legacy"
                } else {
                    "core != legacy (no-temp core print?)"
                };
                let reason = match (core, seq) {
                    (Verdict::Core, Verdict::Core) => format!(
                        "core temps: {core_temps}; seq temps: {seq_temps}"
                    ),
                    (Verdict::Core, Verdict::Fallback) => format!(
                        "core temps: {core_temps}; seq fell back"
                    ),
                    (Verdict::Fallback, Verdict::Core) => format!(
                        "comb core: {fallback_evidence}; seq temps: {seq_temps}"
                    ),
                    (Verdict::Fallback, Verdict::Fallback) => {
                        format!("no ANF temp: {fallback_evidence}")
                    }
                    (Verdict::Core, Verdict::Skip) => format!(
                        "core temps: {core_temps}; seq symbol unavailable"
                    ),
                    _ => format!("no ANF temp: {fallback_evidence}; seq symbol unavailable"),
                };
                rows.push(Row { file, module: module_label, core, seq, verdict, reason });
            }
            Err(e) => rows.push(Row {
                file,
                module: module_label,
                core: Verdict::Skip,
                seq: Verdict::Skip,
                verdict: Verdict::Skip,
                reason: format!("probe failed to elaborate: {}", error_line(&e.0)),
            }),
        }
    }
    rows
}

#[test]
fn every_example_reports_its_core_printer_coverage() {
    with_big_stack(|| {
        let t0 = std::time::Instant::now();
        let rows = run_report();
        let elapsed = t0.elapsed();
        let core = rows.iter().filter(|r| r.verdict == Verdict::Core).count();
        let fallback = rows.iter().filter(|r| r.verdict == Verdict::Fallback).count();
        let skip = rows.iter().filter(|r| r.verdict == Verdict::Skip).count();

        println!();
        println!("=== core-first printer coverage (examples/hdl) ===");
        println!();
        println!("| file                          | first module            | verdict | comb core | seq core | reason |");
        println!("|-------------------------------|-------------------------|---------|-----------|----------|--------|");
        for row in &rows {
            println!(
                "| {:<29} | {:<23} | {:<7} | {:<9} | {:<8} | {} |",
                row.file,
                row.module,
                row.verdict.label(),
                row.core.label(),
                row.seq.label(),
                row.reason
            );
        }
        println!();
        println!(
            "TOTALS: {} files -> CORE {}, FALLBACK {}, SKIP {}",
            rows.len(),
            core,
            fallback,
            skip
        );
        println!("Elapsed: {:.1}s (full prelude reloaded once per file)", elapsed.as_secs_f64());
        if skip > 0 {
            println!("SKIP reasons:");
            for row in &rows {
                if row.verdict == Verdict::Skip {
                    println!("  - {}: {}", row.file, row.reason);
                }
            }
        }

        let table = rows
            .iter()
            .map(|r| format!("{} {} {}", r.file, r.verdict.label(), r.reason))
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            core >= CORE_FLOOR,
            "core-first printer coverage regressed: {core} CORE file(s) < floor {CORE_FLOOR}.\n{table}"
        );
        assert_eq!(
            core + fallback + skip,
            rows.len(),
            "every discovered file must be classified exactly once"
        );
    });
}
