#![cfg(feature = "l13a")]
//! Team B · 开关消融矩阵（task-3）。
//!
//! 目标：判定 nat.typort 的 mul_distrib_left（默认装载首败）由哪个
//! 「卡住 match 组合」因子造成，并回答：
//!   Q1  force 侧组合是否为充分原因（关掉是否恢复 nat 全绿）；
//!   Q2  force-off 之后 unify 侧组合（L13A_NO_COMPOSE）还有没有价值；
//!   Q3  readback 门控（L13A_READBACK_GATE）能不能救回；fixpoint 能否双绿；
//!   Q4  force-off 后 mul_succ_left 是否仍过（a9410f00 的捷径是否已接管）。
//!
//! 开关都是进程级 LazyLock（src/L13a_hybrid/mod.rs 实验开关段），所以一个
//! 进程只能测一格。matrix_report 用 std::process::Command 把当前测试二进制
//! 按格重新拉起（子进程只跑 cell_runner），每格一个干净进程；子进程输出以
//! BREAD| 前缀回传，父测试汇总成矩阵 + 集合差。
//!
//! 运行：
//!   cargo test --features l13a --test team_b_ablation -- --nocapture
//! 报告同时写到 target/team_b_ablation-report.txt（原始逐格数据）。
//!
//! 每格度量：
//!   (a) core prelude（include_hdl=false）失败 decl 数、nat 首败与失败数、装载墙钟；
//!   (b) 四个 mini-prelude 单例：op+eq+nat[..目标 decl] + 目标 decl，走
//!       L13a_hybrid::check（首败即停，前缀先单独探一次以便归因）；
//!   (c) 相对默认格的新增/消除失败集合（逐条）。

use elaboration_zoo_lsp::L13a_hybrid;
use std::collections::BTreeMap;
use std::io::Read;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const OP: &str = include_str!("../src/prelude/core/op.typort");
const EQ: &str = include_str!("../src/prelude/core/eq.typort");
const NAT: &str = include_str!("../src/prelude/core/nat.typort");

const TARGETS: [&str; 4] = ["mul_succ_left", "mul_comm", "mul_distrib_left", "mul_assoc"];

// ── mini-prelude 构造 ─────────────────────────────────────────────────────

fn decl_start(name: &str) -> usize {
    let needle = format!("def {name}");
    let idx = NAT.find(&needle).unwrap_or_else(|| panic!("nat.typort 里找不到 {needle}"));
    assert!(idx == 0 || NAT.as_bytes()[idx - 1] == b'\n', "{needle} 不在行首");
    idx
}

/// 目标 decl 之前的所有 nat 声明（保留注释）。
fn nat_prefix_before(name: &str) -> &'static str {
    &NAT[..decl_start(name)]
}

/// 目标 decl 的正文：从 def name 到下一个顶格 def 之前（尾随注释一并保留，
/// 注释不影响精化）。
fn decl_text(name: &str) -> &'static str {
    let start = decl_start(name);
    let rest = &NAT[start..];
    let mut end = rest.len();
    let mut pos = 0usize;
    for line in rest.split_inclusive('\n') {
        if pos > 0 && line.starts_with("def ") {
            end = pos;
            break;
        }
        pos += line.len();
    }
    rest[..end].trim_end()
}

/// op + eq + nat[..name] + name：最小可判单例。nat 的前置声明都排在 op/eq
/// 之后，顺序与 L13 权威 prelude 一致（op -> eq -> nat）。
fn mini_source(name: &str) -> String {
    format!("{OP}\n{EQ}\n{}{}\n", nat_prefix_before(name), decl_text(name))
}

// ── 通用小工具 ───────────────────────────────────────────────────────────

fn safe(s: &str) -> String {
    s.replace('\n', " ")
        .replace('\r', " ")
        .replace('\t', " ")
        .replace('|', " ")
        .chars()
        .take(220)
        .collect::<String>()
        .trim()
        .to_owned()
}

/// 引擎调用一律 catch_unwind：消融期间引擎可能 panic，panic 也要变成一条
/// 可汇总的数据，而不是打断整格。
fn catch<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|payload| {
        if let Some(s) = payload.downcast_ref::<&str>() {
            format!("panic: {s}")
        } else if let Some(s) = payload.downcast_ref::<String>() {
            format!("panic: {s}")
        } else {
            "panic: <non-string payload>".to_owned()
        }
    })
}

// ── 子进程：跑一格 ───────────────────────────────────────────────────────

fn run_cell() -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let cell = std::env::var("TEAM_B_CELL").unwrap_or_else(|_| "?".to_owned());
    let force = std::env::var("L13A_FORCE_COMPOSE").unwrap_or_else(|_| "on".to_owned());
    let nocompose = std::env::var_os("L13A_NO_COMPOSE").is_some();
    let gate = std::env::var("L13A_READBACK_GATE").unwrap_or_else(|_| "envlen".to_owned());
    let mode = std::env::var("L13A_COMPOSE_MODE").unwrap_or_else(|_| "one".to_owned());
    out.push(format!(
        "BREAD|CELL|{cell}|force={force}|nc={}|gate={gate}|mode={mode}",
        if nocompose { "1" } else { "0" }
    ));

    // (a) 完整 core prelude（include_hdl=false），一次拿全失败账。
    let t0 = Instant::now();
    let pre = catch(|| {
        let mut infer = L13a_hybrid::Infer::new();
        L13a_hybrid::prelude_cxt_diag(&mut infer, false)
    });
    let load_ms = t0.elapsed().as_millis();
    match pre {
        Ok(Ok((_cxt, diags))) => {
            let mut failures: Vec<(String, usize, String, String)> = Vec::new();
            for d in diags {
                if let Some(e) = d.error {
                    failures.push((d.file, d.index, d.name, safe(&e)));
                }
            }
            out.push(format!(
                "BREAD|LOAD|ok|fails={}|ms={load_ms}",
                failures.len()
            ));
            let nat: Vec<_> = failures.iter().filter(|(f, ..)| f.contains("nat")).collect();
            match nat.first() {
                Some((f, i, n, e)) => out.push(format!("BREAD|NATFIRST|{f}|{i}|{n}|{e}")),
                None => out.push("BREAD|NATFIRST|none".to_owned()),
            }
            out.push(format!("BREAD|NATCOUNT|{}", nat.len()));
            for (f, i, n, e) in &failures {
                out.push(format!("BREAD|FAIL|{f}|{i}|{n}|{e}"));
            }
        }
        Ok(Err(e)) => out.push(format!("BREAD|LOAD|haderr|{}|ms={load_ms}", safe(&e))),
        Err(p) => out.push(format!("BREAD|LOAD|panic|{}|ms={load_ms}", safe(&p))),
    }

    // (b) 单例：先探 mul_succ_left 之前的前缀，再按依赖顺序逐个加目标 decl。
    // check 首败即停；第 k 个目标之前的前缀失败会被前一步先看到，已确定首败
    // 后，后续目标记为 Blocked（该环境下其依赖已缺失，无法被精化）。
    let prefix_src = format!("{OP}\n{EQ}\n{}", nat_prefix_before("mul_succ_left"));
    let mut first_fail: Option<String> = None;
    let t = Instant::now();
    match catch(|| L13a_hybrid::check(&prefix_src, 0)) {
        Ok(rep) => match rep.error {
            None => out.push(format!("BREAD|PREFIX|Ok|{}", t.elapsed().as_millis())),
            Some(e) => {
                let msg = safe(&e.0);
                out.push(format!("BREAD|PREFIX|Err|{}|{msg}", t.elapsed().as_millis()));
                first_fail = Some("<pre-mul_succ_left>".to_owned());
            }
        },
        Err(p) => {
            out.push(format!("BREAD|PREFIX|Panic|{}|{}", t.elapsed().as_millis(), safe(&p)));
            first_fail = Some("<pre-mul_succ_left>".to_owned());
        }
    }
    for name in TARGETS {
        if let Some(blocker) = &first_fail {
            out.push(format!("BREAD|TARGET|{name}|Blocked|0|by {blocker}"));
            continue;
        }
        let t = Instant::now();
        match catch(|| L13a_hybrid::check(&mini_source(name), 0)) {
            Ok(rep) => match rep.error {
                None => out.push(format!("BREAD|TARGET|{name}|Ok|{}|-", t.elapsed().as_millis())),
                Some(e) => {
                    let msg = safe(&e.0);
                    out.push(format!("BREAD|TARGET|{name}|Err|{}|{msg}", t.elapsed().as_millis()));
                    first_fail = Some(name.to_owned());
                }
            },
            Err(p) => {
                let msg = safe(&p);
                out.push(format!("BREAD|TARGET|{name}|Panic|{}|{msg}", t.elapsed().as_millis()));
                first_fail = Some(name.to_owned());
            }
        }
    }
    out.push("BREAD|END".to_owned());
    out
}

/// 子进程入口：只有 TEAM_B_CELL 存在时才真正干活，父进程里立即返回。
#[test]
fn cell_runner() {
    if std::env::var_os("TEAM_B_CELL").is_none() {
        return;
    }
    for line in run_cell() {
        println!("{line}");
    }
}

// ── 父进程：矩阵驱动 + 汇总 ──────────────────────────────────────────────

#[derive(Clone, Copy)]
struct Cell {
    force: &'static str,
    nocompose: bool,
    gate: &'static str,
    mode: &'static str,
}

impl Cell {
    fn id(&self) -> String {
        format!(
            "force={}/nc={}/gate={}/mode={}",
            self.force,
            if self.nocompose { "1" } else { "0" },
            self.gate,
            self.mode
        )
    }
}

fn cells() -> Vec<Cell> {
    let mut v = Vec::new();
    // 基线必须第一格：force=on / NO_COMPOSE 未设 / envlen / one == HEAD 默认。
    for force in ["on", "off"] {
        for nocompose in [false, true] {
            for gate in ["envlen", "always", "never"] {
                v.push(Cell { force, nocompose, gate, mode: "one" });
            }
        }
    }
    // 附加列：eager、fixpoint（含与 eager/off 的交叉）。
    v.push(Cell { force: "eager", nocompose: false, gate: "envlen", mode: "one" });
    v.push(Cell { force: "eager", nocompose: false, gate: "envlen", mode: "fixpoint" });
    v.push(Cell { force: "eager", nocompose: true, gate: "envlen", mode: "one" });
    v.push(Cell { force: "on", nocompose: false, gate: "envlen", mode: "fixpoint" });
    v.push(Cell { force: "off", nocompose: false, gate: "envlen", mode: "fixpoint" });
    v
}

#[derive(Default, Clone)]
struct CellResult {
    id: String,
    load_status: String,
    load_ms: u128,
    decls: usize,
    core_fails: usize,
    nat_fails: usize,
    nat_first: Option<(String, usize, String, String)>,
    prefix: String,
    targets: BTreeMap<String, String>,
    /// key = "file#index:name"
    fail_keys: BTreeMap<String, String>,
    raw: Vec<String>,
    child_wall_ms: u128,
    timed_out: bool,
}

fn kv<'a>(parts: &'a [&'a str], key: &str) -> Option<&'a str> {
    parts
        .iter()
        .find_map(|p| p.strip_prefix(key).and_then(|r| r.strip_prefix('=')))
}

fn parse_child(cell_id: &str, stdout: &str, stderr: &str, wall_ms: u128, timed_out: bool) -> CellResult {
    let mut r = CellResult {
        id: cell_id.to_owned(),
        child_wall_ms: wall_ms,
        timed_out,
        ..Default::default()
    };
    for line in stdout.lines() {
        if !line.starts_with("BREAD|") {
            continue;
        }
        r.raw.push(line.to_owned());
        let parts: Vec<&str> = line.split('|').collect();
        match parts.get(1).copied() {
            Some("LOAD") => {
                r.load_status = parts.get(2).copied().unwrap_or("?").to_owned();
                r.decls = kv(&parts, "decls").and_then(|x| x.parse().ok()).unwrap_or(0);
                r.core_fails = kv(&parts, "fails").and_then(|x| x.parse().ok()).unwrap_or(0);
                r.load_ms = kv(&parts, "ms").and_then(|x| x.parse().ok()).unwrap_or(0);
            }
            Some("NATFIRST") => {
                if parts.len() >= 6 && parts[2] != "none" {
                    r.nat_first = Some((
                        parts[2].to_owned(),
                        parts[3].parse().unwrap_or(0),
                        parts[4].to_owned(),
                        parts[5].to_owned(),
                    ));
                }
            }
            Some("NATCOUNT") => {
                r.nat_fails = parts.get(2).and_then(|x| x.parse().ok()).unwrap_or(0);
            }
            Some("PREFIX") => {
                r.prefix = format!("{} ({})", parts.get(2).copied().unwrap_or("?"), kv(&parts, "ms").unwrap_or("-"));
            }
            Some("FAIL") if parts.len() >= 6 => {
                let key = format!("{}#{}:{}", parts[2], parts[3], parts[4]);
                r.fail_keys.insert(key, parts[5].to_owned());
            }
            Some("TARGET") if parts.len() >= 4 => {
                let name = parts[2];
                let status = parts[3];
                let detail = parts.get(5).copied().unwrap_or("-");
                r.targets.insert(name.to_owned(), if detail == "-" { status.to_owned() } else { format!("{status}: {detail}") });
            }
            _ => {}
        }
    }
    if r.load_status.is_empty() {
        r.load_status = if timed_out {
            "timeout".to_owned()
        } else {
            format!(
                "no-load-line(stderr tail: {})",
                safe(&stderr.lines().rev().take(3).collect::<Vec<_>>().join(" / "))
            )
        };
    }
    r
}

fn spawn_child(exe: &std::path::Path, cell: &Cell) -> CellResult {
    let id = cell.id();
    let mut cmd = Command::new(exe);
    cmd.args(["cell_runner", "--exact", "--nocapture", "--test-threads", "1"]);
    for k in [
        "L13A_FORCE_COMPOSE",
        "L13A_NO_COMPOSE",
        "L13A_READBACK_GATE",
        "L13A_COMPOSE_MODE",
        "L13A_DBG_MM",
        "L13A_DBG_DECLS",
    ] {
        cmd.env_remove(k);
    }
    cmd.env("TEAM_B_CELL", &id);
    cmd.env("L13A_FORCE_COMPOSE", cell.force);
    if cell.nocompose {
        cmd.env("L13A_NO_COMPOSE", "1");
    }
    cmd.env("L13A_READBACK_GATE", cell.gate);
    cmd.env("L13A_COMPOSE_MODE", cell.mode);
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());

    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => {
            let mut r = CellResult { id, load_status: format!("spawn-fail: {e}"), ..Default::default() };
            r.raw.push("BREAD|END".to_owned());
            return r;
        }
    };
    let mut out_pipe = child.stdout.take().expect("stdout piped");
    let mut err_pipe = child.stderr.take().expect("stderr piped");
    let out_thread = std::thread::spawn(move || {
        let mut s = String::new();
        let _ = out_pipe.read_to_string(&mut s);
        s
    });
    let err_thread = std::thread::spawn(move || {
        let mut s = String::new();
        let _ = err_pipe.read_to_string(&mut s);
        s
    });

    let start = Instant::now();
    let mut timed_out = false;
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) => {
                if start.elapsed() > Duration::from_secs(150) {
                    timed_out = true;
                    let _ = child.kill();
                    let _ = child.wait();
                    break;
                }
                std::thread::sleep(Duration::from_millis(40));
            }
            Err(_) => break,
        }
    }
    let wall_ms = start.elapsed().as_millis();
    let stdout = out_thread.join().unwrap_or_default();
    let stderr = err_thread.join().unwrap_or_default();
    parse_child(&id, &stdout, &stderr, wall_ms, timed_out)
}

fn status_short(r: &CellResult, target: &str) -> String {
    match r.targets.get(target) {
        Some(s) => s.clone(),
        None => "?".to_owned(),
    }
}

#[test]
fn matrix_report() {
    if std::env::var_os("TEAM_B_CELL").is_some() {
        return;
    }
    let exe = std::env::current_exe().expect("current_exe");
    let cells = cells();
    let mut results: Vec<CellResult> = Vec::new();
    for (i, cell) in cells.iter().enumerate() {
        eprintln!("[team_b] cell {}/{}: {}", i + 1, cells.len(), cell.id());
        let r = spawn_child(&exe, cell);
        eprintln!(
            "[team_b]   -> load={} core_fails={} nat_fails={} first={} wall={}ms{}",
            r.load_status,
            r.core_fails,
            r.nat_fails,
            r.nat_first.as_ref().map(|(_, _, n, _)| n.as_str()).unwrap_or("-"),
            r.child_wall_ms,
            if r.timed_out { " TIMEOUT" } else { "" }
        );
        results.push(r);
    }

    // ── 汇总：矩阵表 ────────────────────────────────────────────────────
    let mut report = String::new();
    report.push_str("# Team B · L13a 开关消融矩阵（tests/team_b_ablation.rs 自动生成）\n\n");
    report.push_str("| # | 格 | load | core 失败 | nat 失败 | nat 首败 | msl | mcomm | mdistrib | massoc | 装载ms | 子进程ms |\n");
    report.push_str("|---|---|---|---|---|---|---|---|---|---|---|---|\n");
    for (i, r) in results.iter().enumerate() {
        let first = r
            .nat_first
            .as_ref()
            .map(|(f, idx, n, _)| format!("{f}#{idx} {n}"))
            .unwrap_or_else(|| "-".to_owned());
        report.push_str(&format!(
            "| {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} |\n",
            i + 1,
            r.id,
            r.load_status,
            r.core_fails,
            r.nat_fails,
            first,
            status_short(r, "mul_succ_left"),
            status_short(r, "mul_comm"),
            status_short(r, "mul_distrib_left"),
            status_short(r, "mul_assoc"),
            r.load_ms,
            if r.timed_out { "TIMEOUT".to_owned() } else { r.child_wall_ms.to_string() },
        ));
    }

    // 相对基线（第 1 格 = HEAD 默认）的失败集合差。
    let baseline = results.first().cloned().unwrap_or_default();
    report.push_str("\n## 相对基线（第 1 格 = HEAD 默认）的失败集合差\n\n");
    for (i, r) in results.iter().enumerate() {
        let mut added: Vec<(&String, &String)> =
            r.fail_keys.iter().filter(|(k, _)| !baseline.fail_keys.contains_key(*k)).collect();
        let mut removed: Vec<&String> =
            baseline.fail_keys.keys().filter(|k| !r.fail_keys.contains_key(*k)).collect();
        added.sort();
        removed.sort();
        report.push_str(&format!(
            "### {} · {}（新增 {}，消除 {}）\n",
            i + 1,
            r.id,
            added.len(),
            removed.len()
        ));
        for (k, v) in &added {
            report.push_str(&format!("  + {k} :: {v}\n"));
        }
        for k in &removed {
            report.push_str(&format!("  - {k}\n"));
        }
        if added.is_empty() && removed.is_empty() {
            report.push_str("  =（失败集合与基线完全相同）\n");
        }
        report.push('\n');
    }

    // 每格原始 BREAD 证据（供文档逐条引用）。
    report.push_str("\n## 每格原始 BREAD 证据\n\n");
    for r in &results {
        report.push_str(&format!("### {}\n~~~\n", r.id));
        for line in &r.raw {
            report.push_str(line);
            report.push('\n');
        }
        report.push_str("~~~\n\n");
    }

    // 结论键（机器可读摘要）。
    report.push_str("\n## 结论键（机器可读摘要）\n\n");
    for r in &results {
        let first = r
            .nat_first
            .as_ref()
            .map(|(f, idx, n, e)| format!("{f}#{idx} {n} :: {e}"))
            .unwrap_or_else(|| "none".to_owned());
        report.push_str(&format!(
            "- {} | load={} core_fails={} nat_fails={} nat_first={} | prefix={} | msl={} mcomm={} mdistrib={} massoc={}\n",
            r.id,
            r.load_status,
            r.core_fails,
            r.nat_fails,
            first,
            r.prefix,
            status_short(r, "mul_succ_left"),
            status_short(r, "mul_comm"),
            status_short(r, "mul_distrib_left"),
            status_short(r, "mul_assoc"),
        ));
    }

    print!("{report}");
    let _ = std::fs::create_dir_all("target");
    let _ = std::fs::write("target/team_b_ablation-report.txt", &report);
    eprintln!("[team_b] 报告写入 target/team_b_ablation-report.txt");

    // 只做结构断言：矩阵必须每格跑出 END（防止静默少跑格）。
    assert_eq!(results.len(), cells.len(), "矩阵格数不匹配");
    for r in &results {
        assert!(
            r.raw.iter().any(|l| l == "BREAD|END"),
            "格 {} 没有跑完（load_status={}）",
            r.id,
            r.load_status
        );
    }
}
