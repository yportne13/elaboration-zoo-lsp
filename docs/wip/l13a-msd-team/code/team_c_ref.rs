#![cfg(feature = "l13a")]
//! C 队（task-4）：L13 参考版 vs L13a 混合版的卡住-match 机制对照。
//!
//! 单命令复现：
//!   cargo test --features l13a --test team_c_ref -- --nocapture
//!
//! 结构：父测试跑 L13 参考版（无 env 依赖），并对每个 L13a 配置 spawn 自身
//! 的 test 二进制（probe_matrix），因为 force 侧开关是 LazyLock、每进程只读
//! 一次，必须换进程才能在同一命令里对照。
//!
//! 配置：default / L13A_FORCE_COMPOSE=off / (force-off 再叠 L13A_NO_COMPOSE=1)。

use std::process::Command;

const BASE: &str = r#"
enum Nt {
    z
    s(n: Nt)
}

enum Id[A](x: A, y: A) {
    refl(a: A) -> Id a a
}

def rid[A][a: A]: Id a a =
    refl a

def cong[A, B, x: A, y: A](f: A -> B, e: Id x y): Id (f x) (f y) =
    match e {
        case refl(a) => refl (f a)
    }

def symm[A, x: A, y: A](e: Id[A] x y): Id[A] y x =
    match e {
        case refl(a) => refl[A] a
    }

def trans[A, x: A, y: A, z: A](e1: Id[A] x y, e2: Id[A] y z): Id[A] x z =
    match e1 {
        case refl(a) => e2
    }

def cong_succ[x: Nt, y: Nt](e: Id x y): Id (s x) (s y) =
    cong s e

def gadd(x: Nt, y: Nt): Nt =
    match y {
        case z => x
        case s(n) => s (gadd x n)
    }

def gmul(x: Nt, y: Nt): Nt =
    match y {
        case z => z
        case s(n) => gadd x (gmul x n)
    }

def gadd_zero_left(a: Nt): Id (gadd z a) a =
    match a {
        case z => rid
        case s(t) => cong_succ (gadd_zero_left t)
    }

def gadd_succ_left(n: Nt, m: Nt): Id (gadd (s n) m) (s (gadd n m)) =
    match m {
        case z => rid
        case s(k) => cong_succ (gadd_succ_left n k)
    }

def gadd_comm(n: Nt, m: Nt): Id (gadd n m) (gadd m n) =
    match m {
        case z => symm (gadd_zero_left n)
        case s(k) => trans (cong_succ (gadd_comm n k)) (symm (gadd_succ_left k n))
    }

def gadd_assoc(n: Nt, m: Nt, k: Nt): Id (gadd (gadd n m) k) (gadd n (gadd m k)) =
    match k {
        case z => rid
        case s(l) => cong_succ (gadd_assoc n m l)
    }

def gadd_cong_l[x: Nt, y: Nt](e: Id x y, z: Nt): Id (gadd x z) (gadd y z) =
    match e {
        case refl(a) => rid
    }
"#;

// 与 prelude nat.typort:141 mul_distrib_left 同形（改名 + 纯 def，无 prim）。
const GMDL: &str = r#"
def gmdl(n: Nt, a: Nt, b: Nt): Id (gmul n (gadd a b)) (gadd (gmul n a) (gmul n b)) =
    match b {
        case z => rid
        case s(k) =>
            trans (cong (gadd n) (gmdl n a k)) (trans (symm (gadd_assoc n (gmul n a) (gmul n k))) (trans (gadd_cong_l (gadd_comm n (gmul n a)) (gmul n k)) (gadd_assoc (gmul n a) n (gmul n k))))
    }
"#;

// lead 指定的最小三层形状：= rfl 的定义相等。
const CONV3: &str = r#"
def conv3(n: Nt, a: Nt, k: Nt): Id (gmul n (gadd a (s k))) (gadd n (gmul n (gadd a k))) =
    rid
"#;

// 对照：不经过 gadd a (s k) 这一层，两侧都 reduce 一步就同形。
const CTL: &str = r#"
def ctl(n: Nt, a: Nt, k: Nt): Id (gmul n (s (gadd a k))) (gadd n (gmul n (gadd a k))) =
    rid
"#;

// C3：L13 的 Match×非-match 只认严格 eta；match x {...} vs x 应被拒。
const ETA: &str = r#"
def split(x: Nt): Nt =
    match x {
        case z => z
        case s(m) => s m
    }

def eta_probe(x: Nt): Id (split x) x =
    rid
"#;

fn depth_src(d: usize) -> (String, String) {
    let mut params = String::from("n: Nt, a: Nt");
    for i in 1..=d {
        params.push_str(&format!(", k{i}: Nt"));
    }
    let mut x = format!("k{d}");
    for i in (1..d).rev() {
        x = format!("gadd k{i} ({x})");
    }
    let name = format!("deep{d}");
    let src = format!("{BASE}\ndef {name}({params}): Id (gmul n (gadd a (s ({x})))) (gadd n (gmul n (gadd a ({x})))) =\n    rid\n");
    (name, src)
}

fn cases() -> Vec<(String, String)> {
    let mut v: Vec<(String, String)> = Vec::new();
    v.push(("base_only".into(), BASE.into()));
    v.push(("conv3".into(), format!("{BASE}{CONV3}")));
    v.push(("ctl".into(), format!("{BASE}{CTL}")));
    v.push(("gmdl".into(), format!("{BASE}{GMDL}")));
    for d in 1..=6 {
        v.push(depth_src(d));
    }
    v.push(("eta_match_vs_var".into(), format!("{BASE}{ETA}")));
    v
}

fn guarded<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> Result<T, String> {
    std::thread::Builder::new()
        .stack_size(128 * 1024 * 1024)
        .spawn(move || std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)))
        .map_err(|e| format!("spawn: {e}"))?
        .join()
        .map_err(|p| format!("thread panic: {p:?}"))?
        .map_err(|p| format!("panic: {p:?}"))
}

fn l13_run(src: &str) -> Result<(), String> {
    let s = src.to_owned();
    guarded(move || {
        elaboration_zoo_lsp::L13_namespace::run(&s, 0)
            .map(|_| ())
            .map_err(|e| format!("{e:?}"))
    })?
}

fn l13_prelude() -> Result<(), String> {
    guarded(move || {
        elaboration_zoo_lsp::L13_namespace::run_with_prelude("")
            .map(|_| ())
            .map_err(|e| format!("{e:?}"))
    })?
}

fn l13a_check(src: &str) -> Result<(), String> {
    let s = src.to_owned();
    guarded(move || {
        let rep = elaboration_zoo_lsp::L13a_hybrid::check(&s, 0);
        match rep.error {
            None => Ok(()),
            Some(e) => Err(format!("{e:?}")),
        }
    })?
}

fn l13a_prelude_diag() -> Result<(usize, Vec<String>, usize), String> {
    guarded(|| {
        let mut infer = elaboration_zoo_lsp::L13a_hybrid::Infer::new();
        match elaboration_zoo_lsp::L13a_hybrid::prelude_cxt_diag(&mut infer, false) {
            Ok((_cxt, diags)) => {
                let base = |f: &str| f.rsplit(['/', '\\']).next().unwrap_or(f).to_string();
                let nat: Vec<String> = diags
                    .iter()
                    .filter(|d| d.file.contains("nat"))
                    .take(10)
                    .map(|d| format!("#{} {} {:?}", d.index, d.name, d.error))
                    .collect();
                let n = diags.iter().filter(|d| d.file.contains("nat")).count();
                let mut by_file: std::collections::BTreeMap<String, usize> = Default::default();
                for d in &diags {
                    *by_file.entry(base(&d.file)).or_default() += 1;
                }
                let files: Vec<String> = by_file.iter().map(|(k, v)| format!("{k}x{v}")).collect();
                println!("FILES|{}", files.join(","));
                Ok((n, nat, diags.len()))
            }
            Err(e) => Err(format!("LOADERR {e}")),
        }
    })?
}

// ── 子进程：所有 L13a 调用都在这里 ────────────────────────────────────────────
#[test]
fn probe_matrix() {
    if std::env::var_os("C_REF_CHILD").is_none() {
        return;
    }
    let force_off = std::env::var("L13A_FORCE_COMPOSE").ok().as_deref() == Some("off");
    if std::env::var_os("C_REF_PRELUDE").is_some() {
        match l13a_prelude_diag() {
            Ok((n, names, all)) => {
                println!("NAT|{}|{}", n, names.join(" ; "));
                println!("NATFILES|{n}");
                println!("DIAGALL|{}", all);
            }
            Err(p) => println!("NAT|ERR|{p}"),
        }
    }
    let run_cases = |tag: &str| {
        for (name, src) in cases() {
            match l13a_check(&src) {
                Ok(()) => println!("{tag}|{name}|OK"),
                Err(e) => {
                    let mut msg = e.replace('\n', " ");
                    if msg.len() > 240 {
                        msg.truncate(240);
                    }
                    println!("{tag}|{name}|ERR|{msg}");
                }
            }
        }
    };
    run_cases("R");
    if force_off {
        // L13A_NO_COMPOSE 逐次 unify 读 env（非 LazyLock），可在同进程内切换。
        unsafe { std::env::set_var("L13A_NO_COMPOSE", "1") };
        run_cases("RN");
    }
}

// ── 父进程：L13 参考版 + 逐配置 spawn 子进程 ─────────────────────────────────
#[test]
fn c_ref_matrix() {
    let all = cases();

    let l13: Vec<String> = all
        .iter()
        .map(|(name, src)| match l13_run(src) {
            Ok(()) => format!("{name}=OK"),
            Err(e) => format!("{name}=ERR({})", e.chars().take(90).collect::<String>()),
        })
        .collect();
    println!("L13_REF|{}", l13.join(" "));
    println!("L13_PRELUDE|{:?}", l13_prelude().map(|_| "OK"));

    let configs: [(&str, bool, &[(&str, &str)]); 2] = [
        ("a_default", true, &[]),
        ("a_force_off", true, &[("L13A_FORCE_COMPOSE", "off")]),
    ];
    let exe = std::env::current_exe().expect("current_exe");
    let mut gmdl: Vec<(&str, bool)> = Vec::new();
    let mut nat_fail: Vec<(&str, usize)> = Vec::new();
    for (cfg_name, prelude, envs) in configs {
        let mut cmd = Command::new(&exe);
        cmd.args(["--exact", "probe_matrix", "--nocapture", "--test-threads=1"])
            .env("C_REF_CHILD", "1")
            .env_remove("L13A_FORCE_COMPOSE")
            .env_remove("L13A_NO_COMPOSE")
            .env_remove("L13A_READBACK_GATE");
        if prelude {
            cmd.env("C_REF_PRELUDE", "1");
        }
        for (k, v) in envs {
            cmd.env(k, v);
        }
        let out = cmd.output().expect("spawn child test binary");
        let stdout = String::from_utf8_lossy(&out.stdout);
        for line in stdout.lines() {
            if line.starts_with("NAT|")
                || line.starts_with("FILES|")
                || line.starts_with("DIAGALL|")
                || line.starts_with("R|")
                || line.starts_with("RN|")
            {
                println!("CHILD[{cfg_name}]|{line}");
            }
        }
        if let Some(l) = stdout.lines().find(|l| l.starts_with("R|gmdl|")) {
            gmdl.push((cfg_name, l.ends_with("|OK")));
        }
        if let Some(l) = stdout.lines().find(|l| l.starts_with("NAT|")) {
            let n = l.split('|').nth(1).and_then(|s| s.parse().ok()).unwrap_or(usize::MAX);
            nat_fail.push((cfg_name, n));
        }
        if !out.status.success() {
            println!("CHILD[{cfg_name}]|EXIT|{}", out.status);
        }
    }

    // 断言 1：L13 参考版接受与 prelude mul_distrib_left 同形的 gmdl。
    let l13_gmdl = all.iter().find(|(n, _)| n == "gmdl").unwrap();
    assert!(l13_run(&l13_gmdl.1).is_ok(), "L13 应接受 gmdl");
    // 断言 2：同一源在 L13a 默认下被拒（复现 mul_distrib_left 失败）。
    assert_eq!(
        gmdl.iter().find(|(c, _)| *c == "a_default").map(|(_, ok)| *ok),
        Some(false),
        "L13a 默认应拒绝 gmdl"
    );
    // 断言 3：force 侧组合关闭后转绿（lead 结论在本形状上的独立复现）。
    assert_eq!(
        gmdl.iter().find(|(c, _)| *c == "a_force_off").map(|(_, ok)| *ok),
        Some(true),
        "L13a force-off 应接受 gmdl"
    );
    // 断言 4：force-off 下 nat.typort 的失败数归零（lead 的 45 条全绿）。
    assert_eq!(
        nat_fail.iter().find(|(c, _)| *c == "a_force_off").map(|(_, n)| *n),
        Some(0),
        "force-off 下 nat 应全绿"
    );
    // 断言 5：L13 的 Match×非 match 不归一（eta probe 被拒）。
    let eta = all.iter().find(|(n, _)| n == "eta_match_vs_var").unwrap();
    assert!(l13_run(&eta.1).is_err(), "L13 不应把 match x 与 x 判等");
    // 断言 6：L13 prelude 装载成功。
    assert_eq!(l13_prelude().map(|_| ()), Ok(()), "L13 参考版 prelude 应装载成功");
}
