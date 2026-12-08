#![cfg(feature = "l13a")]
//! D 队 · 组合律（case-tree composition）的健全性矩阵与反例搜索。
//!
//! 目标：给出  Match(Match(u,cin),cout)  ==  Match(u, compose(cin,cout))  在本仓
//! 值模型下的【成立条件】，并用可复跑的程序逐一探测这些条件是否被现行实现
//! 检查。每个实验格在【独立子进程】里跑：L13A_* 开关是 LazyLock，进程内
//! 只读一次环境，同进程切换无效。
//!
//! 运行：cargo test --features l13a --test team_d_theory -- --nocapture
//!
//! 判据（AGENTS.md）：能证明「不健全」= 引擎接受了一个假命题（例如
//! Eq (succ zero) (succ (succ zero))），而不仅是某个真命题被判失败。

use std::panic::{catch_unwind, AssertUnwindSafe};
use std::process::Command;

use elaboration_zoo_lsp::L13a_hybrid as l13a;

// ── 引擎调用：大栈 + catch_unwind（L13 的 debug_assert 会 panic）────────────

/// 返回 Ok(()) = 引擎接受；Err(msg) = 拒绝（含 PANIC: 前缀）。
fn check_src(src: &str) -> Result<(), String> {
    let s = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            catch_unwind(AssertUnwindSafe(|| {
                let rep = l13a::check(&s, 0);
                match rep.error {
                    None => Ok(()),
                    Some(e) => Err(e.0.clone()),
                }
            }))
            .unwrap_or_else(|p| {
                let msg = p
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_else(|| "<non-string panic>".to_string());
                Err(format!("PANIC: {msg}"))
            })
        })
        .unwrap()
        .join()
        .unwrap()
}

fn verdict(src: &str) -> String {
    match check_src(src) {
        Ok(()) => "Ok".to_string(),
        Err(e) => {
            let one = e.replace('\n', " ");
            let cut: String = one.chars().take(72).collect();
            format!("Err[{cut}]")
        }
    }
}

// ── 自包含的语法积木（不用 prelude：check() 是无 prelude 入口）──────────────

const NAT: &str = "enum Nat {\n    zero\n    succ(x: Nat)\n}\n\n";

const EQ: &str = "enum Eq[A](x: A, y: A) {\n    refl(a: A) -> Eq a a\n}\n\ndef rfl[A][a: A]: Eq a a = refl a\n\n";

/// 一个 1 参数 def，其体是对参数本身的 match ⇒ inner m 强制出一个
/// 卡住 match，其捕获 env = [m]（长度 1）。
const INNER: &str = "def inner(m: Nat): Nat =\n    match m {\n        case zero => zero\n        case succ(j) => succ j\n    }\n\n";

/// 对【卡住 match】再做 match ⇒ pick m 的值是 Match(Match(m, ...), ...)。
/// 它的类型是箭头，所以「应用实参」会在值层累成 pending。
const PICK: &str = "def pick(m: Nat): Nat -> Nat =\n    match (inner m) {\n        case zero => k => k\n        case succ(i) => k => succ k\n    }\n\n";

// ── 实验程序 ────────────────────────────────────────────────────────────────

fn src_for(id: &str) -> String {
    match id {
        // 控制组：真命题必须 Ok。
        "ctrl_ok_refl" => format!("{NAT}{EQ}def t(x: Nat): Eq x x = rfl\n"),
        // 控制组：假命题必须 Err（若这条变 Ok，整个引擎都坏了）。
        "ctrl_false_ne" => format!("{NAT}{EQ}def t(x: Nat): Eq zero (succ zero) = rfl\n"),
        // 控制组：闭合假命题（无可用假设）必须 Err。
        "ctrl_false_closed" => {
            format!("{NAT}{EQ}def t(x: Nat): Eq (succ zero) (succ (succ zero)) = rfl\n")
        }
        // ★★ 闭环版：先把 pending 假等式证出来（pending_lie），再在 m:=zero
        // 处实例化——得到一个【闭合】的假定理 succ zero == succ (succ zero)。
        // 若这条 Ok，不健全性就不再依赖「对全称量化命题算不算假」的争论。
        "pending_lie_closed" => format!(
            "{NAT}{EQ}{INNER}{PICK}def t(m: Nat): Eq (pick m (succ zero)) (pick m (succ (succ zero))) = rfl\n\ndef bad(x: Nat): Eq (succ zero) (succ (succ zero)) = t zero\n"
        ),
        // ★ 核心反例：两侧只差 pending 实参。类型层完全一致（都是 Nat），
        // 所以这里没有任何「类型不匹配」可以兜住它。若 Ok ⇒ 证明了
        // succ zero == succ (succ zero)。
        "pending_lie" => format!(
            "{NAT}{EQ}{INNER}{PICK}def t(m: Nat): Eq (pick m (succ zero)) (pick m (succ (succ zero))) = rfl\n"
        ),
        // 同形态的真命题（两侧 pending 相同）⇒ 必须 Ok。
        "pending_true" => format!(
            "{NAT}{EQ}{INNER}{PICK}def t(m: Nat): Eq (pick m (succ zero)) (pick m (succ zero)) = rfl\n"
        ),
        // 跨 enum 重名：两个枚举共用构造子名 c（若被解析层拒绝，则
        // 「跨 enum 重名」这个前提在本仓语言面上不可构造）。
        "cross_enum_dup" => format!(
            "enum E1 {{\n    c\n    d\n}}\n\nenum E2 {{\n    c\n    e\n}}\n\n{NAT}{EQ}def t(x: Nat): Eq x x = rfl\n"
        ),
        // 跨 enum（不同名）嵌套 match：内层 match 产出 E2，外层在 E2 上再 match。
        "cross_enum_nest" => format!(
            "enum E1 {{\n    c1\n    d1\n}}\n\nenum E2 {{\n    c2\n    e2\n}}\n\n{NAT}{EQ}def f(x: E1): E2 =\n    match x {{\n        case c1 => c2\n        case d1 => e2\n    }}\n\ndef g(x: E1): E2 =\n    match (f x) {{\n        case c2 => c2\n        case e2 => e2\n    }}\n\ndef t(x: E1): Eq (g x) (g x) = rfl\n"
        ),
        // 外层 match 的分支在类型上不可达（z 永远返回 zero，succ 臂是死臂）。
        "dead_branch" => format!(
            "{NAT}{EQ}def z(m: Nat): Nat =\n    match m {{\n        case zero => zero\n        case succ(j) => zero\n    }}\n\ndef w(m: Nat): Nat =\n    match (z m) {{\n        case zero => zero\n        case succ(i) => i\n    }}\n\ndef t: Eq (w zero) zero = rfl\n"
        ),
        // ★ 内层/外层捕获 env 【长度不同】的形状：g 的 succ 臂 env_in 长 2
        // （head + j），而臂体里 inner j 展开出的卡住 match 捕获 env 长 1
        // （只有 j）。外层分支体被搬到内层 env 下求值时会 de Bruijn 错位
        // （L07 实测 unbound de Bruijn index）。
        "env_len_mismatch" => format!(
            "{NAT}{INNER}def g(m: Nat): Nat =\n    match m {{\n        case zero => zero\n        case succ(j) => match (inner j) {{\n            case zero => j\n            case succ(i) => i\n        }}\n    }}\n\ndef body(j: Nat): Nat =\n    match (inner j) {{\n        case zero => j\n        case succ(i) => i\n    }}\n\n{EQ}def t(q: Nat): Eq (g (succ q)) (body q) = rfl\n"
        ),
        other => panic!("unknown case {other}"),
    }
}

const CASES: &[&str] = &[
    "ctrl_ok_refl",
    "ctrl_false_ne",
    "ctrl_false_closed",
    "pending_lie_closed",
    "pending_lie",
    "pending_true",
    "cross_enum_dup",
    "cross_enum_nest",
    "dead_branch",
    "env_len_mismatch",
];

/// 配置矩阵：每个格子是一个独立进程。
const CFGS: &[(&str, &[(&str, &str)])] = &[
    ("head", &[]),
    ("force_off", &[("L13A_FORCE_COMPOSE", "off")]),
    ("no_compose", &[("L13A_NO_COMPOSE", "1")]),
    ("foff+nocomp", &[("L13A_FORCE_COMPOSE", "off"), ("L13A_NO_COMPOSE", "1")]),
    ("fixpoint", &[("L13A_COMPOSE_MODE", "fixpoint")]),
    ("eager", &[("L13A_FORCE_COMPOSE", "eager")]),
    ("rb_always", &[("L13A_READBACK_GATE", "always")]),
    // 组合关闭 + 强制走 quote 回读：检验【规范化器本身】是否也对 pending
    // 不敏感（若是，则 pending 盲区不是组合独有，删组合也删不掉）。
    ("rb+nocomp", &[("L13A_READBACK_GATE", "always"), ("L13A_NO_COMPOSE", "1")]),
];

// ── 子进程单元：被 td_matrix 用 --exact 调起，只跑一个格子 ──────────────────

#[test]
fn td_cell() {
    let Ok(case_id) = std::env::var("TD_CASE") else {
        eprintln!("TDCELL skip (TD_CASE unset)");
        return;
    };
    let cfg = std::env::var("TD_CFG").unwrap_or_else(|_| "head".to_string());
    let s = src_for(&case_id);
    let v = verdict(&s);
    println!("TDCELL\t{cfg}\t{case_id}\t{v}");
}

fn exe() -> std::path::PathBuf {
    std::env::current_exe().expect("current_exe")
}

fn run_cell(case_id: &str, cfg: &str, envs: &[(&str, &str)]) -> String {
    let mut cmd = Command::new(exe());
    cmd.args(["--exact", "td_cell", "--nocapture"])
        .env("TD_CASE", case_id)
        .env("TD_CFG", cfg);
    for (k, v) in envs {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("spawn td_cell");
    let text = String::from_utf8_lossy(&out.stdout);
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("TDCELL\t") {
            let mut it = rest.splitn(3, '\t');
            let _c = it.next();
            let _id = it.next();
            return it.next().unwrap_or("<none>").to_string();
        }
    }
    format!("<no-output: {}>", String::from_utf8_lossy(&out.stderr).lines().count())
}

#[test]
fn td_matrix() {
    println!("\n=== D 队健全性矩阵（每格一个独立进程）===");
    let mut rows: Vec<(String, Vec<String>)> = Vec::new();
    for case in CASES {
        let mut row = Vec::new();
        for (name, envs) in CFGS {
            row.push(run_cell(case, name, envs));
        }
        println!("{case}");
        for ((name, _), v) in CFGS.iter().zip(row.iter()) {
            println!("    {name:12} => {v}");
        }
        rows.push((case.to_string(), row));
    }
    // 硬断言：只钉控制组——真命题必须 Ok，假命题必须 Err。
    // 其余格子是【数据】（含待修的已知差异），不在这里伪装成绿灯。
    for (case, row) in &rows {
        let head_v = &row[0];
        match case.as_str() {
            "ctrl_ok_refl" | "pending_true" => {
                assert_eq!(head_v, "Ok", "控制组真命题必须被接受：{case}")
            }
            "ctrl_false_ne" | "ctrl_false_closed" => {
                assert!(head_v.starts_with("Err"), "控制组假命题必须被拒绝：{case}")
            }
            // ★ 已知不健全（2026-12-08 记录，待修）：HEAD 接受假等式。
            // 撤销条件：当 unify 的 Match×Match 组合开始保留/比较【外层】
            // pending（而不是只比内层 pa.len()）后，HEAD 应变 Err —— 届时把
            // 两条改成 assert!(head_v.starts_with("Err"), ...) 并把
            // docs/wip/l13a-msd-team/D-theory.md 的结论翻面。
            "pending_lie" | "pending_lie_closed" => {
                assert_eq!(head_v, "Ok", "已知不健全已知差异：{case}（见 D-theory.md §3）")
            }
            _ => {}
        }
    }
    println!("=== end matrix ===\n");
}
// ── prelude 端到端：每个配置一个独立进程，报告失败 decl 清单 ───────────────

fn prelude_summary() -> String {
    std::thread::Builder::new()
        .stack_size(128 * 1024 * 1024)
        .spawn(|| {
            catch_unwind(AssertUnwindSafe(|| {
                let mut infer = l13a::Infer::new();
                match l13a::prelude_cxt_diag(&mut infer, false) {
                    Err(why) => format!("PRELUDE-ERR {why}"),
                    Ok((_cxt, diags)) => {
                        let total = diags.len();
                        let fails: Vec<&l13a::DeclDiag> =
                            diags.iter().filter(|d| d.error.is_some()).collect();
                        let mut s = format!("fails={} total={}", fails.len(), total);
                        for want in ["mul_succ_left", "mul_distrib_left", "mul_assoc", "pow_add"] {
                            let d = diags.iter().find(|d| d.name == want);
                            let st = match d {
                                None => "absent".to_string(),
                                Some(d) if d.error.is_some() => "FAIL".to_string(),
                                Some(_) => "ok".to_string(),
                            };
                            s.push_str(&format!(" {want}:{st}"));
                        }
                        let mut brief = String::new();
                        for d in fails.iter().take(10) {
                            let e = d.error.clone().unwrap_or_default();
                            let one: String = e.replace('\n', " ").chars().take(40).collect();
                            brief.push_str(&format!(" | {}#{} {}::{}", d.file, d.index, d.name, one));
                        }
                        if fails.is_empty() {
                            s.push_str(" | (all green)");
                        } else {
                            s.push_str(&brief);
                        }
                        s
                    }
                }
            }))
            .unwrap_or_else(|p| {
                let m = p
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| p.downcast_ref::<&str>().map(|x| x.to_string()))
                    .unwrap_or_else(|| "<panic>".to_string());
                format!("PANIC: {m}")
            })
        })
        .unwrap()
        .join()
        .unwrap()
}

#[test]
fn td_prelude_cell() {
    if std::env::var("TD_PRELUDE").is_err() {
        eprintln!("TDPRE skip");
        return;
    }
    let cfg = std::env::var("TD_CFG").unwrap_or_else(|_| "head".to_string());
    println!("TDPRE\t{cfg}\t{}", prelude_summary());
}

#[test]
fn td_prelude_matrix() {
    println!("\n=== D 队 prelude 矩阵（14 个 prelude 文件，跳过 HDL）===");
    for (name, envs) in CFGS {
        let mut cmd = Command::new(exe());
        cmd.args(["--exact", "td_prelude_cell", "--nocapture"])
            .env("TD_PRELUDE", "1")
            .env("TD_CFG", name);
        for (k, v) in envs.iter().copied() {
            cmd.env(k, v);
        }
        let out = cmd.output().expect("spawn td_prelude_cell");
        let text = String::from_utf8_lossy(&out.stdout);
        match text.lines().find_map(|l| l.strip_prefix("TDPRE\t")) {
            Some(rest) => {
                let mut it = rest.splitn(2, '\t');
                let _c = it.next();
                println!("  {name:12} => {}", it.next().unwrap_or(""));
            }
            None => println!("  {name:12} => <no output: {}>", String::from_utf8_lossy(&out.stderr).lines().count()),
        }
    }
    println!("=== end prelude matrix ===\n");
}
// ── 机制追踪：pending_lie 在 HEAD 下走的是哪条路径 ─────────────────────────

#[test]
fn td_trace() {
    let mut cmd = Command::new(exe());
    cmd.args(["--exact", "td_cell", "--nocapture"])
        .env("TD_CASE", "pending_lie")
        .env("TD_CFG", "dbg_mm")
        .env("L13A_DBG_MM", "1");
    let out = cmd.output().expect("spawn trace cell");
    println!("\n=== pending_lie 的 Match×Match 追踪（L13A_DBG_MM=1，节选）===");
    let err = String::from_utf8_lossy(&out.stderr);
    let mut n = 0;
    for line in err.lines() {
        let l = line.trim_start();
        if l.starts_with("[mm#")
            && (l.contains("compose?") || l.contains("fixpoint") || l.contains("readback"))
        {
            println!("  {l}");
            n += 1;
            if n >= 24 {
                println!("  ... (truncated)");
                break;
            }
        }
    }
    println!("=== end trace ({n} lines) ===\n");
}
