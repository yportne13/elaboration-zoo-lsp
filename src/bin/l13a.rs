//! `l13a` —— L13a 混合层（L13 parser + L12 编译器）的可执行入口。
//!
//! 子命令：
//! ```text
//! l13a check <file.typort>...            # 跑 L13a，打印 Ok/Err + 桥记账
//! l13a ref   <file.typort>...            # 跑 L13 参考版（带 prelude），基线用
//! l13a matrix <manifest.tsv> --out <csv> # 批量跑两版，落判定矩阵
//! ```
//!
//! `check` / `ref` 的 `--json` 输出机器可读结果；`matrix` 总是追加写 CSV
//! （进程崩了也能保留已完成的行），并支持 `--start N` 续跑。

use std::io::Write;
use std::panic::AssertUnwindSafe;

use elaboration_zoo_lsp::L13a_hybrid;
use elaboration_zoo_lsp::L13_namespace;

// 与 typort / LSP 主程序同口径：小节点分配密集，mimalloc 在 Windows 默认堆
// 上明显更快（见 src/main.rs、src/bin/cli.rs）。`l13a` 基准二进制此前漏挂，
// 导致 release 端到端数字与真实 LSP 路径不可直接比较。
#[cfg(not(target_arch = "wasm32"))]
#[global_allocator]
static ALLOC: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn short(s: &str) -> String {
    let first = s.lines().next().unwrap_or("").trim();
    let mut out: String = first.chars().take(160).collect();
    if first.chars().count() > 160 {
        out.push('…');
    }
    // CSV 安全：逗号/引号/换行替换掉，理由列永远是单行单字段。
    out.replace(',', ";").replace('"', "'")
}

fn panic_msg(p: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        short(s)
    } else if let Some(s) = p.downcast_ref::<String>() {
        short(s)
    } else {
        "non-string panic".to_owned()
    }
}

#[derive(Clone, Debug)]
enum Verdict {
    Ok,
    Err(String),
}

impl Verdict {
    fn tag(&self) -> &'static str {
        match self {
            Verdict::Ok => "Ok",
            Verdict::Err(_) => "Err",
        }
    }
    fn detail(&self) -> &str {
        match self {
            Verdict::Ok => "",
            Verdict::Err(m) => m,
        }
    }
}

// ── L13a 引擎 ────────────────────────────────────────────────────────────────

struct L13aResult {
    verdict: Verdict,
    /// 未截断的错误文本（`--full` 诊断用）。
    full_error: Option<String>,
    /// 输出（Ok 时）或错误附带的部分输出。
    output: String,
    parse_errors: usize,
    parse_error_samples: Vec<String>,
    bridge_summary: String,
    decls_parsed: usize,
    decls_bridged: usize,
}

/// prelude 模式：0 = 不装，1 = core（15 文件），2 = full（core+hdl+show，35 文件）。
fn run_l13a(src: &str, prelude_mode: u8) -> L13aResult {
    let rep = std::panic::catch_unwind(AssertUnwindSafe(|| {
        match prelude_mode {
            // 带 prelude：装载 **真实 core prelude**（15 个文件）后再精化用户源。
            1 => L13a_hybrid::prelude::run_with_core_prelude(src, 0),
            // 全量 prelude（core + HDL + show，35 文件）：HDL 示例必须走这条。
            2 => L13a_hybrid::prelude::run_with_full_prelude(src, 0),
            _ => L13a_hybrid::run(src, 0),
        }
    }));
    // 新 L13a 已无 bridge：`bridge_summary` 固定为 no-bridge，decls 计数不再分开统计。
    match rep {
        Ok(Ok(output)) => L13aResult {
            verdict: Verdict::Ok,
            full_error: None,
            output,
            parse_errors: 0,
            parse_error_samples: Vec::new(),
            bridge_summary: "no-bridge".to_owned(),
            decls_parsed: 0,
            decls_bridged: 0,
        },
        Ok(Err(e)) => L13aResult {
            verdict: Verdict::Err(short(&e.0)),
            full_error: Some(e.0.clone()),
            output: String::new(),
            parse_errors: 0,
            parse_error_samples: Vec::new(),
            bridge_summary: "no-bridge".to_owned(),
            decls_parsed: 0,
            decls_bridged: 0,
        },
        Err(p) => L13aResult {
            verdict: Verdict::Err(format!("panic: {}", panic_msg(p))),
            full_error: None,
            output: String::new(),
            parse_errors: 0,
            parse_error_samples: Vec::new(),
            bridge_summary: "n/a (panic)".to_owned(),
            decls_parsed: 0,
            decls_bridged: 0,
        },
    }
}
fn run_ref(src: &str, budget_ms: Option<u64>) -> Verdict {
    // `run_with_prelude` 在词法失败时 `.unwrap()` 会 panic；先探一次 lex。
    let pre = L13_namespace::preprocess(src);
    if L13_namespace::parser::parser_with_macros(&pre, 0, &Default::default()).is_none() {
        return Verdict::Err("lex-error".to_owned());
    }
    let _budget = budget_ms.map(L13_namespace::eval_budget::scope);
    match std::panic::catch_unwind(AssertUnwindSafe(|| L13_namespace::run_with_prelude(src))) {
        Ok(Ok(_)) => Verdict::Ok,
        Ok(Err(e)) => Verdict::Err(short(&e.0.data)),
        Err(p) => Verdict::Err(format!("panic: {}", panic_msg(p))),
    }
}

/// 同一条 L13 参考管线，但**不装 prelude**（`L13_namespace::run`：空宏表 +
/// 空 decl 表）。“纯语法面”基线：它 Ok 的程序说明不依赖 prelude，L13a 与它
/// 的对比才是「L12 编译器吃 L13 语法」的干净读数。
fn run_ref_noprelude(src: &str, budget_ms: Option<u64>) -> Verdict {
    let pre = L13_namespace::preprocess(src);
    if L13_namespace::parser::parser_with_macros(&pre, 0, &Default::default()).is_none() {
        return Verdict::Err("lex-error".to_owned());
    }
    let _budget = budget_ms.map(L13_namespace::eval_budget::scope);
    match std::panic::catch_unwind(AssertUnwindSafe(|| L13_namespace::run(src, 0))) {
        Ok(Ok(_)) => Verdict::Ok,
        Ok(Err(e)) => Verdict::Err(short(&e.0.data)),
        Err(p) => Verdict::Err(format!("panic: {}", panic_msg(p))),
    }
}

// ── 子命令 ──────────────────────────────────────────────────────────────────

fn cmd_check(files: &[String], json: bool, full: bool, prelude_mode: u8) -> i32 {
    let mut code = 0;
    for f in files {
        let src = match std::fs::read_to_string(f) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("l13a: cannot read {f}: {e}");
                code = 2;
                continue;
            }
        };
        let r = run_l13a(&src, prelude_mode);
        if !matches!(r.verdict, Verdict::Ok) {
            code = 1;
        }
        if json {
            println!(
                "{}",
                serde_json::json!({
                    "file": f,
                    "verdict": r.verdict.tag(),
                    "error": r.verdict.detail(),
                    "parse_errors": r.parse_errors,
                    "parse_error_samples": r.parse_error_samples,
                    "bridge": r.bridge_summary,
                    "decls_parsed": r.decls_parsed,
                    "decls_bridged": r.decls_bridged,
                    "output": r.output,
                })
            );
        } else {
            println!("== {f}");
            match &r.verdict {
                Verdict::Ok => println!("Ok"),
                Verdict::Err(e) => {
                    if full {
                        // 诊断用：完整错误（`short` 会截到 160 字符）
                        println!("Err(\n{e}\n)");
                        if let Some(fe) = &r.full_error {
                            println!("--- full ---\n{fe}");
                        }
                    } else {
                        println!("Err({e})");
                    }
                }
            }
            println!(
                "  decls parsed={} bridged={}  parse_errors={}  bridge: {}",
                r.decls_parsed, r.decls_bridged, r.parse_errors, r.bridge_summary
            );
            for s in &r.parse_error_samples {
                println!("  parse: {s}");
            }
            if !r.output.is_empty() {
                print!("{}", r.output);
            }
        }
    }
    code
}

fn cmd_ref(files: &[String], json: bool, budget_ms: Option<u64>) -> i32 {
    let mut code = 0;
    for f in files {
        let src = match std::fs::read_to_string(f) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("l13a: cannot read {f}: {e}");
                code = 2;
                continue;
            }
        };
        let v = run_ref(&src, budget_ms);
        if !matches!(v, Verdict::Ok) {
            code = 1;
        }
        if json {
            println!(
                "{}",
                serde_json::json!({
                    "file": f,
                    "verdict": v.tag(),
                    "error": v.detail(),
                })
            );
        } else {
            println!("== {f}");
            match &v {
                Verdict::Ok => println!("Ok"),
                Verdict::Err(e) => println!("Err({e})"),
            }
        }
    }
    code
}

/// `matrix` 的清单行：`group \t case_id \t path`（也接受 `group,case_id,path`）。
fn parse_manifest(path: &str) -> Result<Vec<(String, String, String)>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {path}: {e}"))?;
    let mut out = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim_end_matches('\r');
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let sep = if line.contains('\t') { '\t' } else { ',' };
        let parts: Vec<&str> = line.split(sep).collect();
        if parts.len() != 3 {
            return Err(format!("manifest line {}: expected 3 fields, got {}", i + 1, parts.len()));
        }
        out.push((parts[0].to_owned(), parts[1].to_owned(), parts[2].to_owned()));
    }
    Ok(out)
}

fn cmd_matrix(
    manifest: &str,
    out: &str,
    start: usize,
    limit: Option<usize>,
    ref_budget_ms: Option<u64>,
    engine: &str,
    l13a_prelude: bool,
) -> i32 {
    let cases = match parse_manifest(manifest) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("l13a: {e}");
            return 2;
        }
    };
    let append = std::path::Path::new(out).exists() && std::fs::metadata(out).map(|m| m.len() > 0).unwrap_or(false);
    let mut f = match std::fs::OpenOptions::new().create(true).append(true).open(out) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("l13a: cannot open {out}: {e}");
            return 2;
        }
    };
    if !append {
        let _ = writeln!(f, "group,file,case_id,l13_verdict,l13a_verdict,reason");
    }
    let total = cases.len();
    let end = limit.map(|l| (start + l).min(total)).unwrap_or(total);
    let want_ref = engine != "l13a";
    let want_l13a = engine != "ref";
    for (idx, (group, case_id, path)) in cases.iter().enumerate().skip(start).take(end.saturating_sub(start)) {
        let src = match std::fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                let _ = writeln!(f, "{group},{path},{case_id},read-error,read-error,cannot read: {e}");
                continue;
            }
        };
        let rv = if want_ref {
            run_ref(&src, ref_budget_ms)
        } else {
            Verdict::Ok
        };
        // 无 prelude 参考基线：只在同时跑 L13a 时有意义。
        let np = if want_l13a {
            run_ref_noprelude(&src, ref_budget_ms)
        } else {
            Verdict::Ok
        };
        let la = if want_l13a { run_l13a(&src, if l13a_prelude { 1 } else { 0 }) } else { L13aResult { verdict: Verdict::Ok, full_error: None, output: String::new(), parse_errors: 0, parse_error_samples: vec![], bridge_summary: "n/a".into(), decls_parsed: 0, decls_bridged: 0 } };
        let parse_note = la
            .parse_error_samples
            .first()
            .map(|s| s.as_str())
            .unwrap_or("");
        let reason = format!(
            "l13={}; np={}; l13a={}; bridge={}; parse_errs={}{}; decls={}/{}",
            if matches!(rv, Verdict::Ok) { "ok".to_owned() } else { rv.detail().to_owned() },
            if matches!(np, Verdict::Ok) { "ok".to_owned() } else { np.detail().to_owned() },
            if matches!(la.verdict, Verdict::Ok) { "ok".to_owned() } else { la.verdict.detail().to_owned() },
            la.bridge_summary.replace(',', ";"),
            la.parse_errors,
            if parse_note.is_empty() { String::new() } else { format!(" ({parse_note})") },
            la.decls_bridged,
            la.decls_parsed,
        );
        let _ = writeln!(
            f,
            "{group},{path},{case_id},{},{},\"{}\"",
            rv.tag(),
            la.verdict.tag(),
            reason.replace('"', "'")
        );
        let _ = f.flush();
        if (idx + 1) % 25 == 0 {
            eprintln!("[matrix] {}/{}", idx + 1, total);
        }
    }
    eprintln!("[matrix] done ({}..{})", start, end);
    0
}

fn usage() -> ! {
    eprintln!(
        "usage:\n  \
         l13a check <file.typort>... [--json] [--prelude|--full-prelude]\n  \
         l13a ref   <file.typort>... [--json] [--ref-budget-ms N]\n  \
         l13a matrix <manifest.tsv> --out <csv> [--start N] [--limit N] \
         [--engine both|l13a|ref] [--ref-budget-ms N] [--prelude]"
    );
    std::process::exit(2)
}

fn main() {
    // L12 的深递归（quote/eval）与 L13 的 HDL prelude 都需要大栈；`typort
    // check` 用 1024 MiB worker，这里对齐。业务对象全是 Rc（!Send），所以在
    // worker 内部创建，只把命令行参数搬进去。
    let args: Vec<String> = std::env::args().skip(1).collect();
    let handle = std::thread::Builder::new()
        .name("l13a".to_owned())
        .stack_size(1024 * 1024 * 1024)
        .spawn(move || run(args))
        .expect("spawn l13a worker");
    let code = handle.join().unwrap_or(101);
    std::process::exit(code);
}

fn run(args: Vec<String>) -> i32 {
    let Some(cmd) = args.first() else { usage() };
    let mut json = false;
    let mut full = false;
    let mut prelude_mode: u8 = 0;
    let mut out: Option<String> = None;
    let mut start = 0usize;
    let mut limit: Option<usize> = None;
    let mut engine = "both".to_owned();
    let mut ref_budget: Option<u64> = Some(10_000);
    let mut files: Vec<String> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        let a = &args[i];
        match a.as_str() {
            "--json" => json = true,
            // 诊断用：打印未截断的错误文本
            "--full" => full = true,
            "--out" => {
                i += 1;
                out = args.get(i).cloned();
            }
            "--start" => {
                i += 1;
                start = args.get(i).and_then(|s| s.parse().ok()).unwrap_or(0);
            }
            "--limit" => {
                i += 1;
                limit = args.get(i).and_then(|s| s.parse().ok());
            }
            "--engine" => {
                i += 1;
                engine = args.get(i).cloned().unwrap_or_else(|| "both".to_owned());
            }
            "--ref-budget-ms" => {
                i += 1;
                ref_budget = args.get(i).and_then(|s| s.parse().ok());
            }
            // 带 L13 权威 prelude 顺序装载后再精化（core 15 文件）。
            "--prelude" => prelude_mode = 1,
            // 全量 prelude（core + HDL + show，35 文件）：HDL 示例必须走这条。
            "--full-prelude" => prelude_mode = 2,
            "--no-ref-budget" => ref_budget = None,
            other => files.push(other.to_owned()),
        }
        i += 1;
    }
    match cmd.as_str() {
        "check" => {
            if files.is_empty() {
                usage()
            }
            cmd_check(&files, json, full, prelude_mode)
        }
        "ref" => {
            if files.is_empty() {
                usage()
            }
            cmd_ref(&files, json, ref_budget)
        }
        "matrix" => {
            let Some(manifest) = files.first() else { usage() };
            let Some(out) = out else {
                eprintln!("l13a: matrix requires --out <csv>");
                return 2;
            };
            cmd_matrix(manifest, &out, start, limit, ref_budget, &engine, prelude_mode > 0)
        }
        _ => usage(),
    }
}
