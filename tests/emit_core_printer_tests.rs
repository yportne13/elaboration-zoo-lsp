//! Tests for the emit core-first design printer (`TYPORT_CORE_PRINT` gate) and
//! for the CLI/emit engine default (`Engine::cli_default`) it rides on.
//!
//! Contract under test (docs/emit-core-printer.md):
//!
//! - gate OFF (default) -> `emit` requests legacy `designVL`; the text is the
//!   reference output, byte-identical to what the prelude printer returns for the
//!   same design (existing examples must not change text with the gate off).
//! - gate ON -> `emit` requests `designVLFromCoreBest`
//!   (`src/prelude/hdl/hdl-design-core.typort`): the SAME module list/order as
//!   `designVL`, each module printed through seq core -> comb core -> legacy.
//! - a module the core printers cannot lower keeps the LEGACY text for that
//!   module only (covered neighbours still print canonical core text).
//! - the width guard (`designWidthGuard`) runs FIRST under both gates and its
//!   refusal is unchanged.
//!
//! The corpus sweep (`design_corpus_sweep_report`) is `#[ignore]`d because it
//! elaborates every `examples/hdl/*.typort` with the full prelude; run it with
//! `cargo test --test emit_core_printer_tests -- --ignored --nocapture`.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use elaboration_zoo_lsp::emit::{
    design_printer_from_env, design_printer_from_value, emit_design_with,
    emit_design_with_engine, EmitError, DesignPrinter,
};
use elaboration_zoo_lsp::Engine;
use lsp_types::Url;

/// Path inside the repository.
fn repo_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(rel)
}

fn example(name: &str) -> (Url, String) {
    let path = repo_path(&format!("examples/hdl/{name}"));
    let text = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    (Url::from_file_path(&path).unwrap(), text)
}

fn example_root(name: &str) -> (Url, String) {
    let path = repo_path(&format!("examples/{name}"));
    let text = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    (Url::from_file_path(&path).unwrap(), text)
}

fn inline(name: &str, src: &str) -> (Url, String) {
    (
        Url::parse(&format!("file:///inline_{name}.typort")).unwrap(),
        src.to_string(),
    )
}

/// `TYPORT_CORE_PRINT` value mapping, without touching the process environment.
#[test]
fn gate_value_mapping_is_default_off_and_explicitly_on() {
    assert_eq!(design_printer_from_value(None), DesignPrinter::Legacy);
    assert_eq!(design_printer_from_value(Some("")), DesignPrinter::Legacy);
    assert_eq!(design_printer_from_value(Some("0")), DesignPrinter::Legacy);
    assert_eq!(design_printer_from_value(Some("off")), DesignPrinter::Legacy);
    assert_eq!(design_printer_from_value(Some("1")), DesignPrinter::CoreFirst);
    assert_eq!(design_printer_from_value(Some("true")), DesignPrinter::CoreFirst);
    assert_eq!(design_printer_from_value(Some("ON")), DesignPrinter::CoreFirst);
    assert_eq!(design_printer_from_value(Some(" yes ")), DesignPrinter::CoreFirst);
    // The live reader must agree with the pure mapping when the variable is
    // absent; the test suite never sets `TYPORT_CORE_PRINT` itself.
    if std::env::var_os("TYPORT_CORE_PRINT").is_none() {
        assert_eq!(design_printer_from_env(), DesignPrinter::Legacy);
    }
}

// ---------------------------------------------------------------- probe side
// Small copies of the full-prelude probe helpers used by
// tests/hdl_core_coverage_tests.rs (same big-stack thread, same warning filter).
const LEGACY_MARKER: &str = "@@emit-probe legacy@@";
const BEST_MARKER: &str = "@@emit-probe best@@";

fn with_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    match std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(f)
        .expect("spawn big-stack probe thread")
        .join()
    {
        Ok(v) => v,
        Err(e) => std::panic::resume_unwind(e),
    }
}

/// Strip the elaboration check warnings so the design text can be compared.
fn probe_text(section: &str) -> String {
    section
        .lines()
        .filter(|l| !l.starts_with("[hdl][warning]") && !l.starts_with("[typort][warning]"))
        .collect::<Vec<_>>()
        .join("\n")
        .trim_end()
        .to_string()
}

/// Elaborate `file_src` (plus one trailing probe) with the FULL prelude and
/// return the raw captured output.
fn run_probe_source(src: String) -> String {
    with_big_stack(move || {
        elaboration_zoo_lsp::L13a_hybrid::prelude::run_with_full_prelude(&src, 0)
    })
    .expect("probe elaborates on the full prelude")
}

/// Text of a `println(<call>)` probe in a captured output, after `marker`.
fn probe_section(out: &str, marker: &str) -> String {
    // `run_with_full_prelude` joins the `println` outputs with "\n", so the
    // section right after the marker line starts with one leading newline; drop
    // that channel separator (the design text itself starts at the module).
    let section = out
        .split_once(marker)
        .map(|(_, rest)| rest.strip_prefix('\n').unwrap_or(rest).to_string())
        .unwrap_or_default();
    probe_text(&section)
}

/// Elaborate `file_src` with the FULL prelude and return the text of one
/// `println(<call>)` probe.
fn prelude_probe(file_src: &str, marker: &str, call: &str) -> String {
    let mut src = String::with_capacity(file_src.len() + 96);
    src.push_str(file_src);
    src.push_str("\nprintln(\"");
    src.push_str(marker);
    src.push_str("\")\nprintln(");
    src.push_str(call);
    src.push_str(")\n");
    probe_section(&run_probe_source(src), marker)
}

fn prelude_design_vl(file_src: &str, create: &str) -> String {
    prelude_probe(file_src, LEGACY_MARKER, &format!("designVL({create}.tree)"))
}

/// Legacy `designVL` and `designVLFromCoreBest` text of ONE design, printed in
/// the SAME elaboration (same registry/closure for both printers).
fn prelude_design_pair(file_src: &str, create: &str) -> (String, String) {
    let mut src = String::with_capacity(file_src.len() + 160);
    src.push_str(file_src);
    src.push_str("\nprintln(\"");
    src.push_str(LEGACY_MARKER);
    src.push_str("\")\nprintln(designVL(");
    src.push_str(create);
    src.push_str(".tree))\nprintln(\"");
    src.push_str(BEST_MARKER);
    src.push_str("\")\nprintln(designVLFromCoreBest(");
    src.push_str(create);
    src.push_str(".tree))\n");
    let out = run_probe_source(src);
    // The legacy section runs from the legacy marker up to the best marker;
    // the best section runs to the end of the captured output.
    let after_legacy = out
        .split_once(LEGACY_MARKER)
        .map(|(_, rest)| rest.strip_prefix('\n').unwrap_or(rest))
        .unwrap_or("");
    let legacy = match after_legacy.split_once(BEST_MARKER) {
        Some((section, _)) => probe_text(section),
        None => probe_text(after_legacy),
    };
    let best = {
        let section = out
            .split_once(BEST_MARKER)
            .map(|(_, rest)| rest.strip_prefix('\n').unwrap_or(rest).to_string())
            .unwrap_or_default();
        probe_text(&section)
    };
    (legacy, best)
}

fn prelude_design_vl_best(file_src: &str, create: &str) -> String {
    prelude_probe(file_src, BEST_MARKER, &format!("designVLFromCoreBest({create}.tree)"))
}

// ------------------------------------------------------ module-level compare

/// Split emitted Verilog into `(module name, block text)` in order. A block runs
/// from its `module <name>` line through the closing `endmodule` line.
fn module_blocks(verilog: &str) -> Vec<(String, String)> {
    let mut blocks: Vec<(String, String)> = Vec::new();
    let mut cur: Option<(String, Vec<String>)> = None;
    for line in verilog.lines() {
        if let Some(rest) = line.strip_prefix("module ") {
            if let Some((name, body)) = cur.take() {
                blocks.push((name, body.join("\n").trim_end().to_string()));
            }
            let name = rest
                .split(|c: char| c.is_whitespace() || c == '(')
                .next()
                .unwrap_or("")
                .to_string();
            cur = Some((name, vec![line.to_string()]));
        } else if let Some((_, body)) = cur.as_mut() {
            body.push(line.to_string());
            if line.trim() == "endmodule" {
                let (name, body) = cur.take().unwrap();
                blocks.push((name, body.join("\n").trim_end().to_string()));
            }
        }
    }
    if let Some((name, body)) = cur.take() {
        blocks.push((name, body.join("\n").trim_end().to_string()));
    }
    blocks
}

fn module_names(blocks: &[(String, String)]) -> Vec<String> {
    blocks.iter().map(|(n, _)| n.clone()).collect()
}

fn block_text<'a>(blocks: &'a [(String, String)], name: &str) -> &'a str {
    blocks
        .iter()
        .find(|(n, _)| n == name)
        .map(|(_, b)| b.as_str())
        .unwrap_or_else(|| {
            panic!("no module block `{name}` in design: {:?}", module_names(blocks))
        })
}

/// Number of core-printer ANF temporaries (`wire ... cv<N>;`) in a module text.
fn anf_temp_count(text: &str) -> usize {
    let mut count = 0;
    for line in text.lines() {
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

// ------------------------------------------------------------------- tests

/// Gate OFF: emit must be the legacy `designVL` text, byte for byte.
#[test]
fn gate_off_emit_is_byte_identical_to_the_legacy_design_vl() {
    let (uri, src) = example("09-hierarchy.typort");
    let emitted = emit_design_with(
        &[(uri, src.clone())],
        "topWithPorts",
        false,
        DesignPrinter::Legacy,
    )
    .expect("legacy emit succeeds");
    let probe = prelude_design_vl(&src, "topWithPorts.create");
    assert_eq!(
        emitted.verilog.trim_end(),
        probe.trim_end(),
        "gate-off emit must be the legacy designVL text byte for byte"
    );
}

/// Gate ON: a fully covered design prints the canonical core text.
#[test]
fn gate_on_prints_core_text_for_a_covered_design() {
    let (uri, src) = example("13-adder-tree.typort");
    let legacy = emit_design_with(
        &[(uri.clone(), src.clone())],
        "adderTree8",
        false,
        DesignPrinter::Legacy,
    )
    .expect("legacy emit succeeds");
    let core = emit_design_with(
        &[(uri, src.clone())],
        "adderTree8",
        false,
        DesignPrinter::CoreFirst,
    )
    .expect("core-first emit succeeds");
    assert!(
        core.verilog.contains("wire [0:0] cv0;"),
        "expected the canonical ANF temp form under the gate, got:\n{}",
        &core.verilog[..core.verilog.len().min(600)]
    );
    assert_ne!(
        legacy.verilog, core.verilog,
        "the core printer must not be a no-op on a covered design"
    );
    assert_eq!(
        legacy.verilog.matches("endmodule").count(),
        core.verilog.matches("endmodule").count(),
        "the design closure must keep the same module count"
    );
    assert_eq!(
        module_names(&module_blocks(&legacy.verilog)),
        module_names(&module_blocks(&core.verilog)),
        "the design printer must keep the designVL module list and order"
    );
    // The emit request really resolves to the new prelude entry: its text is
    // exactly `designVLFromCoreBest` on the same tree.
    let probe = prelude_design_vl_best(&src, "adderTree8.create");
    assert_eq!(core.verilog.trim_end(), probe.trim_end());
}

// A design with ONE uncovered module: the top drives its `inout` port, a shape
// the combinational core deliberately refuses (a core `assign io = a;` would
// drive a bidirectional pin from inside the module), while the child it
// instantiates is a plain combinational add that the core printer handles.
const MIXED_SRC: &str = r#"module coveredAdd {
    input a = UInt[8]
    input b = UInt[8]
    output y = UInt[8]
    y := a + b
}

module legacyTop {
    input a = UInt[8]
    input b = UInt[8]
    output y = UInt[8]
    inout io = UInt[8]
    let u = coveredAdd.create
    u.a := a
    u.b := b
    y := u.y
    io := a
}
"#;

#[test]
fn uncovered_module_falls_back_for_that_module_only() {
    let (uri, src) = inline("mixed", MIXED_SRC);
    let legacy = emit_design_with(
        &[(uri.clone(), src.clone())],
        "legacyTop",
        false,
        DesignPrinter::Legacy,
    )
    .expect("legacy emit succeeds");
    let core = emit_design_with(
        &[(uri, src)],
        "legacyTop",
        false,
        DesignPrinter::CoreFirst,
    )
    .expect("core-first emit succeeds");
    let legacy_blocks = module_blocks(&legacy.verilog);
    let core_blocks = module_blocks(&core.verilog);
    assert_eq!(
        module_names(&legacy_blocks),
        module_names(&core_blocks),
        "the gate must not change the design module list/order"
    );
    // The uncovered module keeps the legacy text verbatim.
    assert_eq!(
        block_text(&core_blocks, "legacyTop"),
        block_text(&legacy_blocks, "legacyTop"),
        "an uncovered module must fall back to the legacy text verbatim"
    );
    // Its covered child is still printed by the core printer.
    let child = block_text(&core_blocks, "coveredAdd");
    assert_ne!(
        child,
        block_text(&legacy_blocks, "coveredAdd"),
        "the covered child must not fall back as well"
    );
    assert!(
        anf_temp_count(child) >= 1,
        "the covered child must print canonical ANF temps, got:\n{child}"
    );
}

// Same module name instantiated at two different ground widths: the registry is
// FIRST-WINS by name, so printing one width for both instances would be silent
// truncation. `designWidthGuard` (the FIRST emit request) refuses the whole
// design under BOTH gates.
const WIDTH_CONFLICT_SRC: &str = r#"module m[w: Nat] {
    input a = UInt[w]
    output y = UInt[w]
    y := a
}
module topTwo {
    input a8 = UInt[8]
    input a16 = UInt[16]
    output y8 = UInt[8]
    output y16 = UInt[16]
    let u8 = m.create[8]
    let u16 = m.create[16]
    u8.a := a8
    u16.a := a16
    y8 := u8.y
    y16 := u16.y
}
"#;

#[test]
fn width_guard_refusal_fires_under_both_gates() {
    for printer in [DesignPrinter::Legacy, DesignPrinter::CoreFirst] {
        let (uri, src) = inline("width_conflict", WIDTH_CONFLICT_SRC);
        let result = emit_design_with(&[(uri, src)], "topTwo", false, printer);
        let err = match result {
            Ok(_) => panic!("width conflict must be refused under {printer:?}"),
            Err(e) => e,
        };
        match &err {
            EmitError::Elaboration(msgs) => {
                let joined = msgs.join("\n");
                assert!(
                    joined.contains("refusing to emit Verilog"),
                    "expected the emit refusal wrapper, got:\n{joined}"
                );
                assert!(
                    joined.contains("module m") && joined.contains("different widths"),
                    "expected the width-conflict refusal naming module m, got:\n{joined}"
                );
            }
            other => panic!("expected an elaboration refusal, got {other:?}"),
        }
    }
}

/// End-to-end: the `typort emit` CLI defaults to the legacy printer and
/// `TYPORT_CORE_PRINT=1` switches it to the core-first one.
#[test]
fn cli_emit_defaults_to_legacy_and_gate_env_switches_to_core() {
    let bin = env!("CARGO_BIN_EXE_typort");
    let file = repo_path("examples/hdl/13-adder-tree.typort");
    let run = |gate: Option<&str>| {
        let mut cmd = Command::new(bin);
        cmd.args(["emit", file.to_str().unwrap(), "--top", "adderTree8"]);
        // The test must not depend on the ambient engine selection.
        cmd.env_remove("TYPORT_LSP_ENGINE");
        cmd.env_remove("TYPORT_CORE_PRINT");
        if let Some(value) = gate {
            cmd.env("TYPORT_CORE_PRINT", value);
        }
        let out = cmd.output().expect("spawn typort emit");
        assert!(
            out.status.success(),
            "typort emit failed (status {:?}):\n{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).expect("emit stdout is UTF-8")
    };
    let legacy = run(None);
    let core = run(Some("1"));
    assert!(
        !legacy.contains("cv0"),
        "the default (no TYPORT_CORE_PRINT) must be the legacy printer, got:\n{}",
        &legacy[..legacy.len().min(600)]
    );
    assert!(
        core.contains("wire [0:0] cv0;"),
        "TYPORT_CORE_PRINT=1 must request designVLFromCoreBest, got:\n{}",
        &core[..core.len().min(600)]
    );
}

// --------------------------------------------------------------- corpus sweep

// The two helpers below are the same text scan as
// `tests/hdl_core_coverage_tests.rs` (comment stripping + first `module`
// header). They only feed the report; keep them in sync with that suite.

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

/// First `module <Name>` declaration in the comment-stripped file, plus whether
/// it carries a parameter list. Accepts the four example header shapes.
fn first_module(stripped: &str) -> Option<(String, bool)> {
    for line in stripped.lines() {
        let t = line.trim_start();
        let Some(rest) = t.strip_prefix("module") else {
            continue;
        };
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

/// Recorded `.create[...]` arguments for files whose FIRST module is
/// parameterised; mirrors `FIRST_MODULE_CREATE_ARGS` in the coverage suite
/// (same example-internal instantiations).
const FIRST_MODULE_CREATE_ARGS: &[(&str, &str)] = &[
    ("01-basics.typort", "8"),
    ("09-hierarchy.typort", "8"),
    ("21-crossclock.typort", "inCd"),
];

fn create_args_for(file: &str) -> Option<&'static str> {
    FIRST_MODULE_CREATE_ARGS
        .iter()
        .find(|(name, _)| *name == file)
        .map(|(_, args)| *args)
}

struct SweepCase {
    file: String,
    creates: Vec<String>,
}

/// Corpus evidence for docs/emit-core-printer.md: for every `examples/hdl/*.typort`
/// (first module, instantiated with the file's own arguments when parameterised)
/// plus a set of hand-picked extra designs (hierarchy / memory / seq / bundle /
/// fallback shapes from `examples/*.typort`), print `designVL` and
/// `designVLFromCoreBest` in ONE full-prelude run per design and report which
/// modules change text. The module LIST and ORDER must stay identical (the entry
/// point reproduces `designVL`'s designVisit walk); a module whose text is
/// unchanged is a legacy fallback for that module.
#[test]
#[ignore = "corpus evidence: full-prelude sweep over examples; run with --ignored --nocapture"]
fn design_corpus_sweep_report() {
    let mut cases: Vec<SweepCase> = Vec::new();
    let dir = repo_path("examples/hdl");
    let mut files: Vec<PathBuf> = fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()))
        .filter_map(|entry| entry.ok())
        .map(|entry| entry.path())
        .filter(|p| p.extension().map_or(false, |ext| ext == "typort"))
        .collect();
    files.sort();
    assert!(
        files.len() >= 25,
        "expected ~28 examples/hdl/*.typort files, found {} in {}",
        files.len(),
        dir.display()
    );
    for path in &files {
        let file = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("?")
            .to_string();
        let text = fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
        let Some((module, parameterized)) = first_module(&strip_comments(&text)) else {
            println!("SKIP {file}: no module declaration found");
            continue;
        };
        let create = match (parameterized, create_args_for(&file)) {
            (false, _) => format!("{module}.create"),
            (true, Some(args)) => format!("{module}.create[{args}]"),
            (true, None) => {
                println!("SKIP {file}: parameterized first module without recorded args");
                continue;
            }
        };
        cases.push(SweepCase { file: format!("examples/hdl/{file}"), creates: vec![create] });
    }
    // Extra designs that exercise hierarchy / memory / seq / fallback shapes.
    let extras: &[(&str, &[&str])] = &[
        ("examples/hdl/09-hierarchy.typort", &["topWithPorts.create", "topWithAdder.create"]),
        ("examples/hdl/12-memory.typort", &["memMixedTypes.create", "memReadInWhen.create"]),
        (
            "examples/hdl_core_printer.typort",
            &[
                "cvTop.create",
                "cvReg4.create",
                "cvMem.create",
                "cvBundleNested.create",
                "cvInOutDrive.create",
            ],
        ),
        (
            "examples/hdl_seq_core.typort",
            &["seqCounter.create", "seqMemWriteRead.create", "seqLegacyInst.create"],
        ),
        ("examples/hdl_inline_hierarchy.typort", &["inlineTop.create"]),
        ("examples/hdl_hierarchy_builder.typort", &["builderTop.create"]),
        ("examples/hdl_ops.typort", &["topWithAdder.create"]),
        ("examples/hdl_compose_proof.typort", &["composeTop.create"]),
        ("examples/alu.typort", &["simpleALU.create"]),
    ];
    for (path, creates) in extras {
        cases.push(SweepCase {
            file: path.to_string(),
            creates: creates.iter().map(|s| s.to_string()).collect(),
        });
    }

    let mut designs = 0usize;
    let mut modules_total = 0usize;
    let mut changed_total = 0usize;
    let mut unchanged_total = 0usize;
    let mut changed_no_temp = 0usize;
    let mut all_changed: Vec<String> = Vec::new();
    println!("=== design corpus sweep: designVL vs designVLFromCoreBest ===");
    for case in &cases {
        let text = fs::read_to_string(repo_path(&case.file))
            .unwrap_or_else(|e| panic!("read {}: {e}", case.file));
        for create in &case.creates {
            let (legacy, best) = prelude_design_pair(&text, create);
            let legacy_blocks = module_blocks(&legacy);
            let best_blocks = module_blocks(&best);
            assert!(
                !legacy_blocks.is_empty(),
                "{} [{create}]: designVL printed no module (probe failed?)",
                case.file
            );
            assert_eq!(
                module_names(&legacy_blocks),
                module_names(&best_blocks),
                "{} [{create}]: module list/order changed between designVL and designVLFromCoreBest",
                case.file
            );
            let mut changed: Vec<String> = Vec::new();
            for (name, legacy_text) in &legacy_blocks {
                let best_text = block_text(&best_blocks, name);
                if legacy_text == best_text {
                    unchanged_total += 1;
                } else {
                    changed_total += 1;
                    let temps = anf_temp_count(best_text);
                    if temps == 0 {
                        changed_no_temp += 1;
                    }
                    changed.push(format!("{name}({temps} temps)"));
                    if all_changed.len() < 40 {
                        all_changed.push(format!("{} [{create}] {name}", case.file));
                    }
                }
            }
            modules_total += legacy_blocks.len();
            designs += 1;
            println!(
                "{} [{}] -> {} modules | unchanged {} | changed {}",
                case.file,
                create,
                legacy_blocks.len(),
                legacy_blocks.len() - changed.len(),
                changed.len()
            );
            if !changed.is_empty() {
                println!("    changed: {}", changed.join(", "));
            }
        }
    }
    println!(
        "SUMMARY designs={designs} modules={modules_total} changed={changed_total} \
         (of which no-ANF-temp canonical={changed_no_temp}) legacy-fallback={unchanged_total}"
    );
    println!("changed-module samples (first 40):");
    for sample in &all_changed {
        println!("  {sample}");
    }
    // The corpus must stay non-trivial: the entry point is exercised on the whole
    // examples/hdl set, it really reprints modules (so the gate is not a no-op),
    // and at least one module genuinely falls back (the fallback branch is live).
    assert!(designs >= 28, "corpus too small: {designs} designs");
    assert!(
        modules_total > designs,
        "expected hierarchical designs, got {modules_total} modules in {designs} designs"
    );
    assert!(changed_total >= 10, "core printer looks like a no-op: {changed_total} changed modules");
    assert!(
        unchanged_total >= 1,
        "no module fell back to the legacy text; the fallback branch is untested"
    );
}

// ------------------------------------------ engine policy / panic mapping pins

/// STEP-1 (a): the design the DEFAULT CLI engine used to panic on. The sealed
/// Reference engine trips its `lvl2ix` guard on today's `ModuleDef.CoreCtl`
/// payloads; the CLI/emit default is now L13a, so this build must succeed.
#[test]
fn default_engine_emits_memory_design_the_reference_engine_rejected() {
    let (uri, src) = example("12-memory.typort");
    let out = emit_design_with(
        &[(uri, src)],
        "memWriteRead",
        false,
        DesignPrinter::Legacy,
    )
    .expect("memory design must build on the default L13a engine");
    assert!(out.verilog.contains("module memWriteRead"), "got:\n{}", out.verilog);
    assert!(
        out.verilog.contains("reg [7:0] myRam [0:63];"),
        "expected the emitted memory declaration, got:\n{}",
        out.verilog
    );
    assert!(out.verilog.contains("always @(posedge clk)"));
}

/// STEP-1 (b): the engine-guard payloads are TYPED, so the process-boundary
/// mapping must name them and say what to do (the measured symptom was a bare
/// `typort worker thread panicked`). Fast: constructs the payloads directly.
#[test]
fn engine_guard_payload_messages_are_actionable() {
    use elaboration_zoo_lsp::L13_namespace::eval_budget::{
        DanglingLevel, ElabTimeout, NatChainOverflow,
    };

    let dangling: Box<dyn std::any::Any + Send> = Box::new(DanglingLevel { ctx: 0, lvl: 1 });
    let msg = elaboration_zoo_lsp::describe_panic_payload(&*dangling);
    assert!(msg.contains("DanglingLevel"), "must name the payload, got: {msg}");
    assert!(msg.contains("lvl2ix"), "must name the guard, got: {msg}");
    assert!(
        msg.contains("TYPORT_LSP_ENGINE=l13a"),
        "must say what to do, got: {msg}"
    );

    let timeout: Box<dyn std::any::Any + Send> = Box::new(ElabTimeout);
    let msg = elaboration_zoo_lsp::describe_panic_payload(&*timeout);
    assert!(msg.contains("ElabTimeout"), "got: {msg}");
    assert!(msg.contains("--max-infer-ms"), "got: {msg}");

    let overflow: Box<dyn std::any::Any + Send> =
        Box::new(NatChainOverflow { k: 10, limit: 4 });
    let msg = elaboration_zoo_lsp::describe_panic_payload(&*overflow);
    assert!(msg.contains("NatChainOverflow"), "got: {msg}");
    assert!(msg.contains("k: 10"), "got: {msg}");

    // Non-guard payloads still surface their text (nothing is swallowed).
    let text: Box<dyn std::any::Any + Send> = Box::new("boom".to_string());
    assert_eq!(elaboration_zoo_lsp::describe_panic_payload(&*text), "boom");
}

/// STEP-1 (c ii): explicit `Engine::Reference` on the memory design must fail
/// with the ACTIONABLE guard message, not silently and not with a bare worker
/// panic. This exercises the SAME emit request path as the CLI (`width guard +
/// design printer` appended to the file) through `emit_design_with_engine`,
/// and maps the payload exactly like the CLI worker join does.
///
/// Not runnable in the default suite: the sealed Reference prelude elaboration
/// costs minutes in this profile (measured ~13 min for two such runs), which is
/// exactly why the CLI/emit default moved to L13a in the first place.
#[test]
#[ignore = "loads the sealed Reference prelude (minutes); run with --ignored --nocapture"]
fn explicit_reference_engine_guard_maps_to_actionable_message() {
    with_big_stack(move || {
        let (uri, src) = example("12-memory.typort");
        let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            emit_design_with_engine(
                &[(uri, src)],
                "memWriteRead",
                false,
                DesignPrinter::Legacy,
                Engine::Reference,
            )
        }));
        match caught {
            Ok(Ok(_)) => panic!(
                "the sealed Reference engine emitted the memory design; the measured 2026-12-26 engine-guard regression no longer reproduces"
            ),
            Ok(Err(e)) => panic!(
                "Reference emit returned an error instead of hitting the typed engine guard: {e:?}"
            ),
            Err(payload) => {
                let msg = elaboration_zoo_lsp::describe_panic_payload(&*payload);
                eprintln!("reference guard payload mapped to: {msg}");
                assert!(msg.contains("DanglingLevel"), "must name the payload, got: {msg}");
                assert!(
                    msg.contains("TYPORT_LSP_ENGINE=l13a"),
                    "the guard message must say what to do, got: {msg}"
                );
            }
        }
    });
}