#![cfg(feature = "l13a")]
//! E 队 · 验收闸门 —— L13a prelude / 用户可见程序 / 转换形状 的基线快照。
//!
//! 用途：任何「改转换（conversion）/ force / 合一」的修法，用同一条命令即可裁决
//! 「变好还是变坏」：
//!
//!     cargo test --features l13a --test team_e_verify -- --nocapture
//!
//! 修法前跑一次存下输出，修法后再跑一次，diff 两份输出即得逐例判定变化。
//!
//! 判据（为什么不是「全绿才通过」）：
//! 本文件钉的是**当前判定**，不是「应有判定」。真正的 bug（mul_distrib_left 被
//! 误拒）修好后应当**变绿**，所以「prelude 全绿」必须放行；而安全阀（rfl 证
//! succ n = n 之类假命题）**变绿即灾难**（不健全），必须 panic。因此每例标 kind：
//!
//!   MustOk  —— 机制健全性下限，任何修法不得弄红；变红 = FAIL regressed。
//!   MustErr —— 安全阀：假命题必须继续被拒；变绿 = FAIL unsound。
//!   Target  —— 本 bug 的目标形状；允许变绿（记 IMPROVED），变红 = FAIL。
//!
//! 两种开关模式（同一文件跑两次）：
//! lead 实测 L13A_FORCE_COMPOSE=off 后 core prelude 的 nat 45 条全绿。基线按模式
//! 分别编码；本文件自己读 L13A_FORCE_COMPOSE 选择期望表：
//!
//!     cargo test --features l13a --test team_e_verify -- --nocapture
//!     $env:L13A_FORCE_COMPOSE='off'; cargo test --features l13a --test team_e_verify -- --nocapture
//!
//! 校准（重新钉基线）：$env:E_CALIBRATE='1' 会把实测 prelude 失败集打印成可直接
//! 粘贴的 Rust 字面量。

use std::panic::{catch_unwind, AssertUnwindSafe};
use std::time::Instant;

use elaboration_zoo_lsp::L13a_hybrid;

const STACK: usize = 512 * 1024 * 1024;

fn on_big_stack<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(f)
        .expect("spawn worker")
        .join()
        .expect("worker panicked")
}

fn first_line(s: &str) -> String {
    let l = s.lines().next().unwrap_or("").trim();
    l.chars().take(110).collect()
}

fn panic_msg(p: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        (*s).to_owned()
    } else if let Some(s) = p.downcast_ref::<String>() {
        s.clone()
    } else {
        "non-string panic".to_owned()
    }
}

fn mode() -> &'static str {
    match std::env::var("L13A_FORCE_COMPOSE").ok().as_deref() {
        Some("off") => "off",
        Some("eager") => "eager",
        _ => "default",
    }
}

// ══════════════════════════════════════════════════════════════════════════
// 判定表示
// ══════════════════════════════════════════════════════════════════════════

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum V {
    Ok,
    Err,
}

impl V {
    fn tag(self) -> &'static str {
        match self {
            V::Ok => "Ok",
            V::Err => "Err",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// 机制健全性下限：必须保持 Ok。
    MustOk,
    /// 安全阀：必须保持 Err（变绿 = 不健全）。
    MustErr,
    /// 目标形状：允许变绿，不允许变红。
    Target,
}

struct Row {
    name: &'static str,
    kind: Kind,
    baseline: V,
    now: V,
    status: &'static str,
}

fn status_of(kind: Kind, baseline: V, now: V) -> &'static str {
    match (kind, baseline, now) {
        (Kind::MustOk, V::Ok, V::Ok) => "PASS keep-green",
        (Kind::MustOk, V::Ok, V::Err) => "FAIL regressed",
        (Kind::MustErr, V::Err, V::Err) => "PASS keep-red",
        (Kind::MustErr, V::Err, V::Ok) => "FAIL unsound-proof-accepted",
        (Kind::Target, V::Err, V::Ok) => "IMPROVED",
        (Kind::Target, V::Err, V::Err) => "PASS baseline",
        (Kind::Target, V::Ok, V::Ok) => "PASS keep-green",
        (Kind::Target, V::Ok, V::Err) => "FAIL regressed",
        _ => "FAIL baseline-mismatch",
    }
}

fn judge(
    rows: &mut Vec<Row>,
    name: &'static str,
    kind: Kind,
    baseline: V,
    now: V,
    detail: String,
) -> &'static str {
    let status = status_of(kind, baseline, now);
    println!(
        "CASE {:34} kind={:8} baseline={} now={} {:<28} :: {}",
        name,
        format!("{:?}", kind),
        baseline.tag(),
        now.tag(),
        status,
        detail
    );
    rows.push(Row { name, kind, baseline, now, status });
    status
}

// ══════════════════════════════════════════════════════════════════════════
// 1. core prelude 装载诊断
// ══════════════════════════════════════════════════════════════════════════

#[derive(Clone, Debug)]
struct Fail {
    file: String,
    index: usize,
    name: String,
    err: String,
}

fn prelude_core_fails() -> Result<(Vec<Fail>, usize, f64), String> {
    on_big_stack(|| {
        let t0 = Instant::now();
        let r = catch_unwind(AssertUnwindSafe(|| {
            let mut infer = L13a_hybrid::Infer::new();
            L13a_hybrid::prelude_cxt_diag(&mut infer, false).map(|(_cxt, diags)| {
                let total = diags.len();
                let fails: Vec<Fail> = diags
                    .into_iter()
                    .filter_map(|d| {
                        d.error.map(|e| Fail {
                            file: d.file,
                            index: d.index,
                            name: d.name,
                            err: e,
                        })
                    })
                    .collect();
                (fails, total)
            })
        }));
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        match r {
            Ok(Ok((f, t))) => Ok((f, t, ms)),
            Ok(Err(e)) => Err(format!("HARD LOAD FAILURE: {}", first_line(&e))),
            Err(p) => Err(format!("PANIC: {}", panic_msg(p))),
        }
    })
}

/// (prelude 文件名, 文件内 decl 序号, decl 名) —— 序号参与比较，因为同名 decl
/// （如 bool 的 Boolean 在 #6 / #8 各一条）必须分别钉住位置。
type FailKey = (&'static str, usize, &'static str);

/// HEAD 默认模式下的 core prelude 失败集。只允许变少：
/// 出现表外的新失败 decl = 回归（panic）。
const ALLOWED_DEFAULT: &[FailKey] = &[
    ("nat", 18, "mul_distrib_left"),
    ("nat", 19, "mul_assoc"),
    ("nat", 40, "pow_add"),
    ("bool", 6, "Boolean"),
    ("bool", 8, "Boolean"),
    ("bool", 15, "Nat"),
    ("bool", 23, "not_not_neg"),
    ("bool", 24, "eq_self_true"),
    ("option", 3, "<impl>"),
    ("option", 7, "<impl>"),
    ("result", 4, "result_to_option"),
    ("result", 5, "<impl>"),
    ("result", 6, "<impl>"),
    ("order", 6, "Ordering"),
    ("vec", 3, "<impl>"),
    ("vec", 4, "<impl>"),
    ("either", 3, "either_swap"),
    ("either", 7, "<impl>"),
    ("either", 9, "<impl>"),
    ("either", 10, "either_right_to_option"),
    ("list", 2, "<impl>"),
    ("list", 3, "<impl>"),
    ("list", 8, "list_flatten"),
    ("list", 9, "list_concat_map"),
    ("list", 10, "range"),
    ("list", 12, "list_head"),
    ("list", 14, "list_map"),
    ("list", 15, "list_append"),
    ("list", 16, "list_reverse"),
    ("list", 17, "list_length"),
    ("list", 18, "<impl>"),
    ("list", 19, "<impl>"),
    ("list", 20, "<impl>"),
    ("list", 22, "<impl>"),
    ("list", 23, "<impl>"),
    ("list", 25, "<impl>"),
    ("nonempty", 2, "<impl>"),
    ("nonempty", 4, "<impl>"),
];

/// L13A_FORCE_COMPOSE=off 下的失败集（lead 实测 nat 45/45 全绿，余为 inherent impl 类）。
const ALLOWED_FORCE_OFF: &[FailKey] = &[
    ("bool", 6, "Boolean"),
    ("bool", 8, "Boolean"),
    ("bool", 15, "Nat"),
    ("bool", 23, "not_not_neg"),
    ("bool", 24, "eq_self_true"),
    ("option", 3, "<impl>"),
    ("option", 7, "<impl>"),
    ("result", 4, "result_to_option"),
    ("result", 5, "<impl>"),
    ("result", 6, "<impl>"),
    ("order", 6, "Ordering"),
    ("vec", 3, "<impl>"),
    ("vec", 4, "<impl>"),
    ("either", 3, "either_swap"),
    ("either", 7, "<impl>"),
    ("either", 9, "<impl>"),
    ("either", 10, "either_right_to_option"),
    ("list", 2, "<impl>"),
    ("list", 3, "<impl>"),
    ("list", 8, "list_flatten"),
    ("list", 9, "list_concat_map"),
    ("list", 10, "range"),
    ("list", 12, "list_head"),
    ("list", 14, "list_map"),
    ("list", 15, "list_append"),
    ("list", 16, "list_reverse"),
    ("list", 17, "list_length"),
    ("list", 18, "<impl>"),
    ("list", 19, "<impl>"),
    ("list", 20, "<impl>"),
    ("list", 22, "<impl>"),
    ("list", 23, "<impl>"),
    ("list", 25, "<impl>"),
    ("nonempty", 2, "<impl>"),
    ("nonempty", 4, "<impl>"),
];

fn prelude_gate(rows: &mut Vec<Row>) {
    let m = mode();
    let allowed: &[FailKey] = match m {
        "off" => ALLOWED_FORCE_OFF,
        _ => ALLOWED_DEFAULT,
    };
    match prelude_core_fails() {
        Err(why) => {
            println!("PRELUDE hard-failure: {why}");
            judge(rows, "prelude-core-load", Kind::MustOk, V::Ok, V::Err, why);
        }
        Ok((fails, total, ms)) => {
            // 注意：prelude_cxt_diag 只把**失败**的 decl 放进 diags，故 total 是
            // 「诊断条数」，不是「文件声明总数」。
            println!("PRELUDE mode={m} diags={total} failed={} elapsed_ms={ms:.0}", fails.len());
            let first = fails
                .first()
                .map(|f| format!("{} #{} {}", f.file, f.index, f.name))
                .unwrap_or_else(|| "<none: ALL GREEN>".to_owned());
            println!("PRELUDE first_fail={first}");
            for f in fails.iter() {
                println!("PRELUDE-FAIL {} #{} {} :: {}", f.file, f.index, f.name, first_line(&f.err));
            }
            if std::env::var("E_CALIBRATE").is_ok() {
                println!("CALIBRATE const ALLOWED_{}: &[FailKey] = &[", m.to_uppercase());
                for f in fails.iter() {
                    println!("    ({:?}, {}, {:?}),", f.file, f.index, f.name);
                }
                println!("];");
            }
            let extra: Vec<&Fail> = fails
                .iter()
                .filter(|f| {
                    !allowed.iter().any(|(file, index, name)| {
                        *file == f.file && *index == f.index && *name == f.name
                    })
                })
                .collect();
            let gone = allowed
                .iter()
                .filter(|(file, index, name)| {
                    !fails.iter().any(|f| f.file == *file && f.index == *index && f.name == *name)
                })
                .count();
            // 结构性错误（parse / 桥丢弃 / panic）绝不允许出现在 prelude 装载里。
            let structural: Vec<&Fail> = fails
                .iter()
                .filter(|f| {
                    let e = f.err.to_lowercase();
                    e.contains("parse error")
                        || e.contains("unsupported declaration")
                        || e.contains("semantic loss")
                        || e.starts_with("panic")
                })
                .collect();
            if gone > 0 {
                println!("PRELUDE improved: {gone}/{} 基线失败已消失（允许）", allowed.len());
            }
            if !extra.is_empty() {
                println!("PRELUDE REGRESSED: 出现表外新失败 {} 条", extra.len());
                for f in &extra {
                    println!("  + {} #{} {} :: {}", f.file, f.index, f.name, first_line(&f.err));
                }
            }
            for f in &structural {
                println!("PRELUDE STRUCTURAL-BREAK {} #{} {} :: {}", f.file, f.index, f.name, first_line(&f.err));
            }
            let ok = extra.is_empty() && structural.is_empty();
            judge(
                rows,
                "prelude-core-no-new-failure",
                Kind::MustOk,
                V::Ok,
                if ok { V::Ok } else { V::Err },
                format!("failed={} first={first}", fails.len()),
            );
            let nat_fails: Vec<&Fail> = fails.iter().filter(|f| f.file.contains("nat")).collect();
            println!(
                "PRELUDE nat_fails={} :: {}",
                nat_fails.len(),
                nat_fails.iter().map(|f| format!("{}#{}", f.name, f.index)).collect::<Vec<_>>().join(", ")
            );
            // lead 基线：默认 nat 3 败；force-off nat 0 败（45/45 绿）。
            let nat_ok = match m {
                "off" => nat_fails.is_empty(),
                "eager" => nat_fails.len() <= 3,
                _ => nat_fails.len() <= 3,
            };
            judge(
                rows,
                "prelude-nat-fail-count",
                Kind::MustOk,
                V::Ok,
                if nat_ok { V::Ok } else { V::Err },
                format!("mode={m} nat_fails={} (default 期望<=3；off 期望=0)", nat_fails.len()),
            );
        }
    }
}

// ══════════════════════════════════════════════════════════════════════════
// 2. 用户可见程序（带 L13 权威 prelude，含 HDL；与 CLI l13a check --prelude 同路径）
// ══════════════════════════════════════════════════════════════════════════

fn check_with_prelude(src: &str) -> (V, String) {
    let src = src.to_owned();
    on_big_stack(move || {
        let r = catch_unwind(AssertUnwindSafe(|| L13a_hybrid::check_with_prelude(&src, 0, true)));
        match r {
            Ok(rep) => match rep.error {
                Some(e) => (V::Err, first_line(&e.0)),
                None => (V::Ok, first_line(&rep.output)),
            },
            Err(p) => (V::Err, format!("PANIC: {}", first_line(&panic_msg(p)))),
        }
    })
}

const USER_BASIC_NAT: &str = r#"
def x: Nat = 2 + 3
println x
"#;

const USER_BOOL_NOT: &str = r#"
def f(b: Boolean): Boolean = b.not
"#;

const USER_LIST_LENGTH: &str = r#"
def f(xs: List[Nat]): Nat = xs.length
"#;

fn user_programs(rows: &mut Vec<Row>) {
    let cases: [(&'static str, &str, Kind, V, &str); 3] = [
        // L13a 下 2 + 3 打印成一元链（不是十进制 5）——钉住现状，不钉「好看」。
        ("user-basic-nat", USER_BASIC_NAT, Kind::MustOk, V::Ok, "Nat::succ"),
        ("user-bool-not", USER_BOOL_NOT, Kind::MustErr, V::Err, "has no field not"),
        ("user-list-length", USER_LIST_LENGTH, Kind::MustErr, V::Err, "has no field length"),
    ];
    for (name, src, kind, baseline, want) in cases {
        let t0 = Instant::now();
        let (v, detail) = check_with_prelude(src);
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        println!("USER {name} elapsed_ms={ms:.0} want_substr={want:?}");
        if !detail.contains(want) {
            println!("USER {name} WARN: 判定/输出不含期望子串 {want:?}（文案漂移，请人看一眼）");
        }
        judge(rows, name, kind, baseline, v, detail);
    }
}

// ══════════════════════════════════════════════════════════════════════════
// 3. 转换形状矩阵（无 prelude，自包含 Nat/Eq/cong，快）
// ══════════════════════════════════════════════════════════════════════════

const BASE: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def rfl[A][a: A]: Eq a a =
    refl a

def cong[A, B, x: A, y: A](f: A -> B, e: Eq x y): Eq (f x) (f y) =
    match e {
        case refl(a) => refl (f a)
    }

def nat_add(x: Nat, y: Nat): Nat =
    match y {
        case zero => x
        case succ(n) => succ (nat_add x n)
    }

def nat_mul(x: Nat, y: Nat): Nat =
    match y {
        case zero => zero
        case succ(n) => nat_add x (nat_mul x n)
    }
"#;

/// 形状 1：两侧同一个卡住 match 的 rfl（反射性下限，应 Ok）。
const S_DUP_STUCK: &str = r#"
def same(n: Nat, k: Nat): Eq (nat_mul (succ n) k) (nat_mul (succ n) k) =
    rfl
"#;

/// 形状 2：cong 传假设，一端抽象（对照，必须 Ok）。
const S_CONG_ONE_SIDE: &str = r#"
def step(n: Nat, k: Nat, ih: Eq (nat_mul (succ n) k) k): Eq (nat_add (succ n) (nat_mul (succ n) k)) (nat_add (succ n) k) =
    cong (nat_add (succ n)) ih
"#;

/// 形状 3：cong 传带卡住端点的假设（2026-12-03 修复目标，必须 Ok）。
const S_CONG_STUCK_HYP: &str = r#"
def step(n: Nat, k: Nat, ih: Eq (nat_mul (succ n) k) (nat_add (nat_mul n k) k)): Eq (nat_add (succ n) (nat_mul (succ n) k)) (nat_add (succ n) (nat_add (nat_mul n k) k)) =
    cong (nat_add (succ n)) ih
"#;

/// 安全阀 A：succ n = n 是假命题（l07_env_gate_soundness 反例 2）。
const S_BOGUS_SUCC: &str = r#"
def bogus(n: Nat): Eq (succ n) n = rfl
"#;

/// 安全阀 B：nat_mul n m = nat_add (nat_mul n m) m 是假命题（env_gate 反例 1）。
const S_BOGUS_MUL_ADD: &str = r#"
def bogus(n: Nat, m: Nat): Eq (nat_mul n m) (nat_add (nat_mul n m) m) = rfl
"#;


/// 真实 prelude 的 mini 版：op + eq + nat.typort 截到 mul_distrib_left（含）。
/// 这是 lead 的决定性实验口径（纯源码，不经 prelude 装载器/primop 注册），
/// 因此它同时排除了 Val::Nat 压缩与 trait 投影两种解释。
fn mini_prelude_to_mul_distrib() -> String {
    let op = include_str!("../src/prelude/core/op.typort");
    let eq = include_str!("../src/prelude/core/eq.typort");
    let nat = include_str!("../src/prelude/core/nat.typort");
    let cut = nat
        .lines()
        .position(|l| l.starts_with("def mul_assoc"))
        .unwrap_or(nat.lines().count());
    let mut nat_prefix: String = nat.lines().take(cut).collect::<Vec<_>>().join("\n");
    nat_prefix.push('\n');
    format!("{op}\n{eq}\n{nat_prefix}")
}

fn check_plain(src: &str) -> (V, String) {
    let src = src.to_owned();
    on_big_stack(move || {
        let r = catch_unwind(AssertUnwindSafe(|| L13a_hybrid::check(&src, 0)));
        match r {
            Ok(rep) => match rep.error {
                Some(e) => (V::Err, first_line(&e.0)),
                None => (V::Ok, first_line(&rep.output)),
            },
            Err(p) => (V::Err, format!("PANIC: {}", first_line(&panic_msg(p)))),
        }
    })
}

fn shapes(rows: &mut Vec<Row>) {
    // 5 例（第 6 例 target-real-nat-mini-prelude 用真实源码，见下）。
    let cases: [(&'static str, &str, Kind, V); 5] = [
        ("shape-dup-stuck-rfl", S_DUP_STUCK, Kind::MustOk, V::Ok),
        ("shape-cong-one-side-stuck", S_CONG_ONE_SIDE, Kind::MustOk, V::Ok),
        ("shape-cong-stuck-hypothesis", S_CONG_STUCK_HYP, Kind::MustOk, V::Ok),
        ("valve-succ-n-eq-n", S_BOGUS_SUCC, Kind::MustErr, V::Err),
        ("valve-mul-vs-add", S_BOGUS_MUL_ADD, Kind::MustErr, V::Err),
    ];
    // 第 7 例：真实源码 mini-prelude（op+eq+nat 截到 mul_distrib_left 含）。
    // Err = 复现 #18；Ok = 修好。允许变绿，不允许在没有其它失败的情况下变红。
    let mini_src = mini_prelude_to_mul_distrib();
    let t0 = Instant::now();
    let (v, detail) = check_plain(&mini_src);
    println!("SHAPE target-real-nat-mini-prelude elapsed_ms={:.0} bytes={}", t0.elapsed().as_secs_f64() * 1000.0, mini_src.len());
    judge(&mut *rows, "target-real-nat-mini-prelude", Kind::Target, V::Err, v, detail);
    for (name, body, kind, baseline) in cases {
        let src = format!("{BASE}{body}");
        let t0 = Instant::now();
        let (v, detail) = check_plain(&src);
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        println!("SHAPE {name} elapsed_ms={ms:.0}");
        judge(rows, name, kind, baseline, v, detail);
    }
}

// ══════════════════════════════════════════════════════════════════════════
// 主测试
// ══════════════════════════════════════════════════════════════════════════

#[test]
fn l13a_baseline_gate() {
    let t_all = Instant::now();
    let m = mode();
    println!("===== L13a baseline gate (mode L13A_FORCE_COMPOSE={m}) =====");
    let mut rows: Vec<Row> = Vec::new();
    prelude_gate(&mut rows);
    user_programs(&mut rows);
    shapes(&mut rows);
    let bad: Vec<&Row> = rows.iter().filter(|r| r.status.starts_with("FAIL")).collect();
    println!("----- summary: {} rows, {} failing -----", rows.len(), bad.len());
    for r in &rows {
        println!(
            "SUMMARY {:34} kind={:8} baseline={} now={} {:<28}",
            r.name,
            format!("{:?}", r.kind),
            r.baseline.tag(),
            r.now.tag(),
            r.status
        );
    }
    println!("TOTAL elapsed_ms={:.0}", t_all.elapsed().as_secs_f64() * 1000.0);
    if !bad.is_empty() {
        let names: Vec<&str> = bad.iter().map(|r| r.name).collect();
        panic!(
            "验收闸门不通过（{} 例）：{:?} —— 详见上面的 CASE/PRELUDE 行",
            bad.len(),
            names
        );
    }
}
