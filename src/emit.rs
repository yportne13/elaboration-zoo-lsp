//! `typort emit` — elaborate HDL sources and extract the generated Verilog.
//!
//! Verilog generation is a prelude library function: the legacy `designVL`
//! (`prelude/hdl/hdl-verilog.typort`) or, under the `TYPORT_CORE_PRINT` gate,
//! the core-first `designVLFromCoreBest`
//! (`prelude/hdl/hdl-design-core.typort`); the only way to get the text out was
//! scraping `println` diagnostics off stderr (the approach
//! `tools/spinalhdl-verify/verify.py` regexes). This module is the
//! machine-facing channel instead: elaborate the sources, then a synthetic
//! `println(designVL(<top>.create.tree))` appended to the last source
//! file, and pull the emitted text back out through the diagnostics pipeline.

use std::fmt;
use std::fs;
use std::path::PathBuf;
use std::sync::{Arc, Mutex};

use lsp_types::{Diagnostic, DiagnosticSeverity, MessageType, Url};

use crate::client::ClientLike;
use crate::{Backend, Engine};

/// Read source files into (canonical Url, text) pairs for elaboration.
pub fn load_source_files(paths: &[PathBuf]) -> Result<Vec<(Url, String)>, EmitError> {
    let mut sources = Vec::with_capacity(paths.len());
    for path in paths {
        let canonical = path.canonicalize().unwrap_or_else(|_| path.clone());
        let text = fs::read_to_string(path).map_err(|e| {
            EmitError::Elaboration(vec![format!("reading {}: {e}", path.display())])
        })?;
        let uri = Url::from_file_path(&canonical)
            .map_err(|()| EmitError::BadTop(path.display().to_string()))?;
        sources.push((uri, text));
    }
    Ok(sources)
}

/// Diagnostics captured from a throwaway backend, shared so the data
/// outlives the backend that produced it.
#[derive(Clone, Default)]
struct Capture(Arc<Mutex<Vec<(Url, Vec<Diagnostic>)>>>);

/// A `ClientLike` that records published diagnostics instead of rendering them.
struct CapturingClient {
    captured: Capture,
}

impl ClientLike for CapturingClient {
    fn publish_diagnostics(&self, uri: Url, diagnostics: Vec<Diagnostic>, _version: Option<i32>) {
        self.captured.0.lock().unwrap().push((uri, diagnostics));
    }
    fn show_message(&self, _typ: MessageType, _message: String) {}
    fn log_message(&self, _typ: MessageType, _message: String) {}
}

#[derive(Debug)]
pub enum EmitError {
    /// `--top` is not a module name or `name[args]` instantiation.
    BadTop(String),
    /// Elaboration failed; the diagnostic messages (no source context).
    Elaboration(Vec<String>),
    /// The top expression elaborated but produced no output.
    NoOutput,
}

impl fmt::Display for EmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EmitError::BadTop(top) => {
                write!(f, "invalid top module '{top}': expected a module name or name[args]")
            }
            EmitError::Elaboration(msgs) => {
                write!(f, "elaboration failed:\n{}", msgs.join("\n"))
            }
            EmitError::NoOutput => write!(f, "top module elaborated but emitted no Verilog"),
        }
    }
}

impl std::error::Error for EmitError {}

fn is_identifier(s: &str) -> bool {
    !s.is_empty()
        && s.chars().next().map(|c| c.is_alphabetic() || c == '_').unwrap_or(false)
        && s.chars().all(|c| c.is_alphanumeric() || c == '_')
}

/// `adder[8]` -> `adder.create[8]`, `adder` -> `adder.create`.
fn top_create_expr(top: &str) -> Result<String, EmitError> {
    let top = top.trim();
    match top.find('[') {
        Some(i) => {
            let (name, args) = (&top[..i], &top[i..]);
            if !args.ends_with(']') || !is_identifier(name) {
                return Err(EmitError::BadTop(top.to_string()));
            }
            Ok(format!("{name}.create{args}"))
        }
        None => {
            if !is_identifier(top) {
                return Err(EmitError::BadTop(top.to_string()));
            }
            Ok(format!("{top}.create"))
        }
    }
}

/// Module file stem for a `--top` argument (the part before the argument list).
pub fn top_module_name(top: &str) -> Result<&str, EmitError> {
    let top = top.trim();
    match top.find('[') {
        Some(i) if is_identifier(&top[..i]) => Ok(&top[..i]),
        Some(i) => Err(EmitError::BadTop(top[..i].to_string())),
        None if is_identifier(top) => Ok(top),
        None => Err(EmitError::BadTop(top.to_string())),
    }
}

/// Which prelude design-level printer `emit` requests.
///
/// `Legacy` is the reference output (`designVL` in hdl-verilog.typort): byte-identical
/// to the historical `moduleTreeVL`-based text, the contract existing examples pin
/// (AGENTS.md: legacy `moduleTreeVL` text of existing examples must not change).
///
/// `CoreFirst` requests `designVLFromCoreBest` (hdl-design-core.typort): the SAME
/// module list/order as `designVL`, printing each module through the canonical
/// core-first printers when they can lower it (seq core -> comb core -> legacy)
/// and falling back to the legacy text for the modules they cannot. The
/// separator/terminator layout is identical to `designVL`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DesignPrinter {
    Legacy,
    CoreFirst,
}

pub const DEFAULT_DESIGN_PRINTER: DesignPrinter = DesignPrinter::Legacy;

/// `TYPORT_CORE_PRINT` gate for [`DesignPrinter::CoreFirst`].
///
/// Default **OFF**: only `1` / `true` / `on` / `yes` (case-insensitive, trimmed)
/// switch it on; unset or any other value keeps the legacy path. The gate is
/// default-off until the corpus comparison in docs/emit-core-printer.md is
/// accepted by the product owner; flipping the default is a separate decision.
pub fn design_printer_from_env() -> DesignPrinter {
    design_printer_from_value(std::env::var("TYPORT_CORE_PRINT").ok().as_deref())
}

/// Pure part of [`design_printer_from_env`], split out so the env-string mapping
/// is unit-testable without mutating the process environment.
pub fn design_printer_from_value(value: Option<&str>) -> DesignPrinter {
    match value {
        Some(v)
            if matches!(
                v.trim().to_ascii_lowercase().as_str(),
                "1" | "true" | "on" | "yes"
            ) =>
        {
            DesignPrinter::CoreFirst
        }
        _ => DEFAULT_DESIGN_PRINTER,
    }
}

/// What one emit run produced. `manifest` is the design metadata JSON
/// (ports / clock domains / instances) when requested.
pub struct EmitOutput {
    pub verilog: String,
    pub manifest: Option<String>,
}

/// Elaborate `files` (in order) and return the Verilog (and optionally the
/// design manifest) for the `top` instantiation. The Verilog covers the top
/// module plus every registered module it transitively instantiates.
///
/// The emit requests are appended to the LAST file, not a separate unit:
/// elaboration state (meta variables, the ModuleTree side-effect chain) is
/// per-file, so the design printer must run in the same file as the module
/// definitions — the same shape as the examples' trailing
/// `println(moduleTreeVL(...))`. Among that file's INFORMATION diagnostics
/// the appended printlns are the last ones (println jobs run in decl order).
///
/// Printer selection: the `TYPORT_CORE_PRINT` gate
/// ([design_printer_from_env]) — default OFF, i.e. `designVL`, byte-identical
/// legacy text. The width guard request always runs FIRST and unchanged.
pub fn emit_design(
    files: &[(Url, String)],
    top: &str,
    want_manifest: bool,
) -> Result<EmitOutput, EmitError> {
    let printer = design_printer_from_env();
    emit_design_with(files, top, want_manifest, printer)
}

/// [`emit_design`] with an explicit design printer (tests / embedding; the CLI
/// uses the `TYPORT_CORE_PRINT` gate through [`emit_design`]).
pub fn emit_design_with(
    files: &[(Url, String)],
    top: &str,
    want_manifest: bool,
    printer: DesignPrinter,
) -> Result<EmitOutput, EmitError> {
    emit_design_with_engine(files, top, want_manifest, printer, Engine::cli_default())
}

/// [`emit_design_with`] with an explicit engine too. The CLI uses the default
/// engine ([Engine::cli_default]: L13a unless `TYPORT_LSP_ENGINE` explicitly
/// selects `reference`/`twin`); this entry point exists for embedding/tests that
/// must pin an engine (e.g. verifying that an explicitly-selected Reference
/// engine still builds package/import projects).
pub fn emit_design_with_engine(
    files: &[(Url, String)],
    top: &str,
    want_manifest: bool,
    printer: DesignPrinter,
    engine: Engine,
) -> Result<EmitOutput, EmitError> {
    if files.is_empty() {
        return Err(EmitError::Elaboration(vec!["no input files".to_string()]));
    }
    let expr = top_create_expr(top)?;
    // Leading newline terminates a trailing `//` comment in the source file.
    // The width guard runs FIRST: a module whose width-carrying declarations are not
    // ground Nats would be emitted with silently truncated (1-bit) signals — the
    // parameterised-module width freeze (docs/l13-typeclass-instance-nat-param-bug.md).
    // It answers "OK" or a one-line refusal; anything else abort the emit.
    let mut request = format!("\nprintln(designWidthGuard({expr}.tree))\n");
    // The width guard stays FIRST and unchanged under both printers: its refusal
    // also covers the same-name/different-width instance case that per-module core
    // texts would otherwise print once (see docs/emit-core-printer.md).
    // `designVLFromCoreBest` 只在 **L13a 的 prelude**（hdl-design-core.typort 是
    // L13a-only：装进参考引擎会让其封印前的逐 decl 精化非终止，实测 `typort check`
    // 300 s 不返回）。参考/孪生引擎下打开 `TYPORT_CORE_PRINT` 会解析不到该符号——
    // 显式拒绝，绝不静默回退到与请求不符的打印器。
    if matches!(printer, DesignPrinter::CoreFirst) && !matches!(engine, Engine::L13a) {
        return Err(EmitError::Elaboration(vec![format!(
            "core-first printing (TYPORT_CORE_PRINT) requires the L13a engine; selected engine is {engine:?}"
        )]));
    }
    let printer_symbol = match printer {
        DesignPrinter::Legacy => "designVL",
        DesignPrinter::CoreFirst => "designVLFromCoreBest",
    };
    request.push_str(&format!("println({printer_symbol}({expr}.tree))\n"));
    let expected = if want_manifest {
        request.push_str(&format!("println(designManifestVL({expr}.tree))\n"));
        3
    } else {
        2
    };
    let last_uri = files.last().unwrap().0.clone();

    let captured = Capture::default();
    // [`Engine::cli_default`]: L13a unless `TYPORT_LSP_ENGINE` explicitly selects
    // `reference`/`twin`.  `Backend::new` would use `Engine::from_env` whose unset
    // default is the SEALED Reference engine, which panics on today's
    // `ModuleDef.CoreCtl` payloads (lvl2ix / DanglingLevel) for designs L13a
    // elaborates — measured on `12-memory`'s `memWriteRead`.  See
    // docs/emit-core-printer.md.
    let backend = Backend::new_with_engine(
        CapturingClient { captured: captured.clone() },
        engine,
    );
    backend.load_prelude();

    for (uri, text) in files {
        let text = if uri == &last_uri {
            format!("{text}{request}")
        } else {
            text.clone()
        };
        backend.process_file(uri, &text, None);
    }

    let mut errors = Vec::new();
    let mut outputs = Vec::new();
    for (uri, diags) in captured.0.lock().unwrap().iter() {
        for d in diags {
            // Anything that is not a warning/note-class diagnostic (including
            // an unset severity, which is how bare parse errors arrive) fails
            // the emit.
            let is_error = !matches!(
                d.severity,
                Some(DiagnosticSeverity::WARNING)
                    | Some(DiagnosticSeverity::INFORMATION)
                    | Some(DiagnosticSeverity::HINT)
            );
            if is_error {
                errors.push(format!("{}: {}", uri.as_str(), d.message));
            } else if d.severity == Some(DiagnosticSeverity::INFORMATION) && *uri == last_uri {
                outputs.push(d.message.clone());
            }
        }
    }
    if !errors.is_empty() {
        return Err(EmitError::Elaboration(errors));
    }
    if outputs.len() < expected {
        return Err(EmitError::NoOutput);
    }
    let ours: Vec<String> = outputs[outputs.len() - expected..].to_vec();
    let guard = ours[0].trim().to_string();
    if guard != "OK" {
        return Err(EmitError::Elaboration(vec![format!(
            "refusing to emit Verilog: {guard}"
        )]));
    }
    let verilog = ours[1].clone();
    let manifest = if expected == 3 { Some(ours[2].clone()) } else { None };
    Ok(EmitOutput { verilog, manifest })
}

/// Verilog-only convenience wrapper.
pub fn emit_verilog(files: &[(Url, String)], top: &str) -> Result<String, EmitError> {
    emit_design(files, top, false).map(|out| out.verilog)
}
