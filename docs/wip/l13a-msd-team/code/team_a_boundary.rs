//! A 队 · 差分矩阵：**哪些转换/归一化形状 L13 过、L13a 不过**（2026-12-08）。
//!
//! 背景：prelude 装载时 `src/prelude/core/nat.typort:141 def mul_distrib_left`
//! 失败（L13 参考版通过）。本文件用 mini-prelude
//! （op + eq + nat 截到 `mul_distrib_left` 之前）做**无 prim** 的干净对照：
//! 同一批源分别喂
//!   * L13a：`L13a_hybrid::check(src, 0)`（无 prelude）
//!   * L13 参考：`L13_namespace::run(src, 0)`（无 prelude，与 bin/l13a.rs
//!     的 `run_ref_noprelude` 同一条管线）
//!
//! 每条用例 =「mini-prelude + 一个 decl」；判定 Ok/Err，Err 记首错前 120 字符。
//!
//! **两列消融**：父测试默认在**本进程**跑一遍（HEAD 默认开关），再用
//! `std::process::Command` 以 `L13A_FORCE_COMPOSE=off` 重跑**同一个测试二进制**
//! （`--exact matrix_worker`），得到同一批用例的 force-off 判定。这样一条命令
//! 就能拿到两列：
//!
//! `cargo test --features l13a --test team_a_boundary -- --nocapture`
//!
//! 已知：mini-prelude 不注册 nat prim（`register_nat_builtins`），所以
//! `nat_add` / `nat_mul` 是普通 Peano def —— 两版引擎吃的是同一份纯 def。

use std::panic::AssertUnwindSafe;

/// mini-prelude：op + eq + nat（截到 `mul_distrib_left` 之前）。
fn mini_prelude() -> String {
    let nat = include_str!("../src/prelude/core/nat.typort");
    let cut = nat
        .find("/// Left distributivity")
        .expect("nat.typort: mul_distrib_left doc-comment marker");
    format!(
        "{}\n{}\n{}",
        include_str!("../src/prelude/core/op.typort"),
        include_str!("../src/prelude/core/eq.typort"),
        &nat[..cut]
    )
}

#[derive(Clone, Debug)]
enum V {
    Ok,
    Err(String),
}

impl V {
    fn tag(&self) -> &'static str {
        match self {
            V::Ok => "Ok",
            V::Err(_) => "Err",
        }
    }
    fn detail(&self) -> String {
        match self {
            V::Ok => String::new(),
            V::Err(e) => e.clone(),
        }
    }
}

fn short(s: &str, n: usize) -> String {
    let first = s.lines().next().unwrap_or("").trim();
    let mut out: String = first.chars().take(n).collect();
    if first.chars().count() > n {
        out.push('…');
    }
    out.replace('\t', " ").replace('\n', " ")
}

fn panic_msg(p: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        short(s, 120)
    } else if let Some(s) = p.downcast_ref::<String>() {
        short(s, 120)
    } else {
        "non-string panic".to_owned()
    }
}

/// L13a（L13 parser + L12 elaborator），无 prelude。
fn run_l13a(src: &str) -> V {
    let s = src.to_owned();
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || {
            match std::panic::catch_unwind(AssertUnwindSafe(|| {
                elaboration_zoo_lsp::L13a_hybrid::check(&s, 0)
            })) {
                Ok(rep) => match rep.error {
                    None => V::Ok,
                    Some(e) => V::Err(e.0),
                },
                Err(p) => V::Err(format!("panic: {}", panic_msg(p))),
            }
        })
        .expect("spawn l13a")
        .join()
        .unwrap_or_else(|_| V::Err("worker-panic".to_owned()))
}

/// L13 参考版，无 prelude（同 bin/l13a.rs 的 `run_ref_noprelude`）。
fn run_l13(src: &str) -> V {
    let s = src.to_owned();
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || {
            let pre = elaboration_zoo_lsp::L13_namespace::preprocess(&s);
            if elaboration_zoo_lsp::L13_namespace::parser::parser_with_macros(
                &pre,
                0,
                &Default::default(),
            )
            .is_none()
            {
                return V::Err("lex-error".to_owned());
            }
            let _budget = elaboration_zoo_lsp::L13_namespace::eval_budget::scope(10_000);
            match std::panic::catch_unwind(AssertUnwindSafe(|| {
                elaboration_zoo_lsp::L13_namespace::run(&s, 0)
            })) {
                Ok(Ok(_)) => V::Ok,
                Ok(Err(e)) => V::Err(e.0.data.clone()),
                Err(p) => V::Err(format!("panic: {}", panic_msg(p))),
            }
        })
        .expect("spawn l13")
        .join()
        .unwrap_or_else(|_| V::Err("worker-panic".to_owned()))
}

type Case = (&'static str, &'static str, &'static str);

const CASES: &[Case] = &[
    // ═══ P：基线（mini-prelude 本身能否被两版装载）══════════════════════
    ("P", "prefix_only", "def zz_ok: Nat = zero"),
    (
        "P",
        "prefix_d1",
        "def zz_d1(n: Nat, m: Nat): Eq (nat_mul n (succ m)) (nat_add n (nat_mul n m)) =\n    rfl",
    ),
    // ═══ D：卡住 match 的嵌套深度 1..4（两侧都写「全展开」形，rfl 证明）══
    // 机理：nat_mul 对第二个参数递归，实参是 succ(..) ⇒ 立刻选分支；分支体又是
    // 一个「scrutinee 为卡住 match 的卡住 match」⇒ 正好踩 force 侧组合重写。
    (
        "D",
        "d1",
        "def d1(n: Nat, m: Nat): Eq (nat_mul n (succ m)) (nat_add n (nat_mul n m)) =\n    rfl",
    ),
    (
        "D",
        "d2",
        "def d2(n: Nat, m: Nat): Eq (nat_mul n (succ (succ m))) (nat_add n (nat_add n (nat_mul n m))) =\n    rfl",
    ),
    (
        "D",
        "d3",
        "def d3(n: Nat, m: Nat): Eq (nat_mul n (succ (succ (succ m)))) (nat_add n (nat_add n (nat_add n (nat_mul n m)))) =\n    rfl",
    ),
    (
        "D",
        "d4",
        "def d4(n: Nat, m: Nat): Eq (nat_mul n (succ (succ (succ (succ m))))) (nat_add n (nat_add n (nat_add n (nat_add n (nat_mul n m))))) =\n    rfl",
    ),
    // ═══ A：只换一侧端点 / 一侧多展开一层 ══════════════════════════════
    (
        "A",
        "a_half",
        "def a_half(n: Nat, m: Nat): Eq (nat_mul n (succ (succ m))) (nat_add n (nat_mul n (succ m))) =\n    rfl",
    ),
    (
        "A",
        "a_half_rev",
        "def a_half_rev(n: Nat, m: Nat): Eq (nat_add n (nat_mul n (succ m))) (nat_mul n (succ (succ m))) =\n    rfl",
    ),
    (
        "A",
        "a_two_vs_one",
        "def a_two_vs_one(n: Nat, m: Nat): Eq (nat_add n (nat_add n (nat_mul n m))) (nat_add n (nat_mul n (succ m))) =\n    rfl",
    ),
    (
        "A",
        "a_one_vs_two",
        "def a_one_vs_two(n: Nat, m: Nat): Eq (nat_add n (nat_mul n (succ m))) (nat_add n (nat_add n (nat_mul n m))) =\n    rfl",
    ),
    // ═══ G：构造子生成点（顶层 succ vs 深处 succ 套在卡住 scrutinee 上）══
    (
        "G",
        "g_top",
        "def g_top(n: Nat, a: Nat, k: Nat): Eq (nat_mul n (succ (nat_add a k))) (nat_add n (nat_mul n (nat_add a k))) =\n    rfl",
    ),
    (
        "G",
        "g_top_rev",
        "def g_top_rev(n: Nat, a: Nat, k: Nat): Eq (nat_add n (nat_mul n (nat_add a k))) (nat_mul n (succ (nat_add a k))) =\n    rfl",
    ),
    (
        "G",
        "g_mid",
        "def g_mid(n: Nat, a: Nat, k: Nat): Eq (nat_mul n (succ (succ (nat_add a k)))) (nat_add n (nat_add n (nat_mul n (nat_add a k)))) =\n    rfl",
    ),
    (
        "G",
        "g_pred",
        "def mypred(n: Nat): Nat =\n    match n {\n        case zero => zero\n        case succ(m) => m\n    }\n\ndef g_pred(a: Nat, k: Nat): Eq (mypred (succ (nat_add a k))) (nat_add a k) =\n    rfl",
    ),
    // ═══ B：是否在 match 分支内（分支上下文 / 归纳假设）═════════════════
    (
        "B",
        "b_pass",
        "def b_pass(n: Nat, m: Nat): Eq (nat_mul n (succ m)) (nat_add n (nat_mul n m)) =\n    match m {\n        case zero => rfl\n        case succ(k) => rfl\n    }",
    ),
    (
        "B",
        "b_depth2",
        "def b_depth2(n: Nat, m: Nat): Eq (nat_mul n (succ (succ m))) (nat_add n (nat_add n (nat_mul n m))) =\n    match m {\n        case zero => rfl\n        case succ(k) => rfl\n    }",
    ),
    (
        "B",
        "b_cong",
        "def b_cong(n: Nat, m: Nat): Eq (nat_mul n (succ (succ m))) (nat_add n (nat_add n (nat_mul n m))) =\n    match m {\n        case zero => rfl\n        case succ(k) => trans (mul_succ_right n (succ k)) (cong (nat_add n) (mul_succ_right n k))\n    }",
    ),
    (
        "B",
        "b_chain",
        "def b_chain(n: Nat, k: Nat): Eq (nat_mul n (succ (succ (succ k)))) (nat_add n (nat_add n (nat_add n (nat_mul n k)))) =\n    trans (mul_succ_right n (succ (succ k))) (cong (nat_add n) (trans (mul_succ_right n (succ k)) (cong (nat_add n) (mul_succ_right n k))))",
    ),
    (
        "B",
        "b_ind_add",
        "def b_ind_add(n: Nat, m: Nat): Eq (nat_add (succ n) m) (succ (nat_add n m)) =\n    match m {\n        case zero => refl[Nat] (succ n)\n        case succ(k) => cong_succ (b_ind_add n k)\n    }",
    ),
    // ═══ O：运算符（+ *）vs 显式 nat_add/nat_mul ═══════════════════════
    (
        "O",
        "op_d1",
        "def op_d1(n: Nat, m: Nat): Eq (n * (succ m)) (n + (n * m)) =\n    rfl",
    ),
    (
        "O",
        "op_d2",
        "def op_d2(n: Nat, m: Nat): Eq (n * (succ (succ m))) (n + (n + (n * m))) =\n    rfl",
    ),
    (
        "O",
        "op_d3",
        "def op_d3(n: Nat, m: Nat): Eq (n * (succ (succ (succ m)))) (n + (n + (n + (n * m)))) =\n    rfl",
    ),
    (
        "O",
        "op_mixed",
        "def op_mixed(n: Nat, m: Nat): Eq (nat_mul n (succ (succ m))) (n + (nat_add n (nat_mul n m))) =\n    rfl",
    ),
    // ═══ L：let 绑定 vs 内联（真实 mul_distrib_left 的证明脚本家族）══════
    (
        "L",
        "l_real",
        "def l_real(n: Nat, a: Nat, b: Nat): Eq (n * (a + b)) ((n * a) + (n * b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = cong (nat_add n) (l_real n a k);\n            let p2 = symm (add_assoc n (n * a) (n * k));\n            let p3 = cong2 nat_add (add_comm n (n * a)) rfl;\n            let p4 = add_assoc (n * a) n (n * k);\n            trans p1 (trans p2 (trans p3 p4))\n    }",
    ),
    (
        "L",
        "l_lets_x",
        "def l_lets_x(n: Nat, a: Nat, b: Nat): Eq (n * (a + b)) ((n * a) + (n * b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            let x1 = n * a;\n            let x2 = n * k;\n            let p1 = cong (nat_add n) (l_lets_x n a k);\n            let p2 = symm (add_assoc n x1 x2);\n            let p3 = cong2 nat_add (add_comm n x1) rfl;\n            let p4 = add_assoc x1 n x2;\n            trans p1 (trans p2 (trans p3 p4))\n    }",
    ),
    (
        "L",
        "l_let_endpoint",
        "def l_let_endpoint(n: Nat, m: Nat): Eq (nat_mul n (succ (succ m))) (nat_add n (nat_add n (nat_mul n m))) =\n    let lhs = nat_mul n (succ (succ m));\n    let rhs = nat_add n (nat_add n (nat_mul n m));\n    rfl",
    ),
    (
        "L",
        "l_let_hyp",
        "def l_let_hyp(n: Nat, a: Nat, k: Nat): Eq (nat_mul n (succ (succ (succ k)))) (nat_add n (nat_add n (nat_add n (nat_mul n k)))) =\n    let h = mul_succ_right n (succ k);\n    let q = cong (nat_add n) h;\n    let r = cong (nat_add n) q;\n    r",
    ),
    // ═══ R：递归调用 vs 归纳假设当参数 ═════════════════════════════════
    (
        "R",
        "r_rec",
        "def r_rec(n: Nat, a: Nat, b: Nat): Eq (n * (a + b)) ((n * a) + (n * b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = cong (nat_add n) (r_rec n a k);\n            let p2 = symm (add_assoc n (n * a) (n * k));\n            let p3 = cong2 nat_add (add_comm n (n * a)) rfl;\n            let p4 = add_assoc (n * a) n (n * k);\n            trans p1 (trans p2 (trans p3 p4))\n    }",
    ),
    (
        "R",
        "r_hyp",
        "def r_hyp(n: Nat, a: Nat, k: Nat, h: Eq (n * (a + k)) ((n * a) + (n * k))): Eq (n * (a + succ k)) ((n * a) + (n * (succ k))) =\n    let p1 = cong (nat_add n) h;\n    let p2 = symm (add_assoc n (n * a) (n * k));\n    let p3 = cong2 nat_add (add_comm n (n * a)) rfl;\n    let p4 = add_assoc (n * a) n (n * k);\n    trans p1 (trans p2 (trans p3 p4))",
    ),
    (
        "R",
        "r_hyp_short",
        "def r_hyp_short(n: Nat, a: Nat, k: Nat, h: Eq (n * (a + k)) ((n * a) + (n * k))): Eq (n * (a + succ k)) (n + ((n * a) + (n * k))) =\n    cong (nat_add n) h",
    ),
    (
        "R",
        "r_hyp_concl",
        "def r_hyp_concl(n: Nat, a: Nat, k: Nat, h: Eq (n * (a + k)) ((n * a) + (n * k))): Eq (n + (n * (a + k))) (n + ((n * a) + (n * k))) =\n    cong (nat_add n) h",
    ),
    // ═══ M：自定义 Peano（myadd/mymul，纯 def）vs nat ══════════════════
    (
        "M",
        "m_d1",
        "def myadd(x: Nat, y: Nat): Nat =\n    match y {\n        case zero => x\n        case succ(n) => succ (myadd x n)\n    }\n\ndef mymul(x: Nat, y: Nat): Nat =\n    match y {\n        case zero => zero\n        case succ(n) => myadd x (mymul x n)\n    }\n\ndef m_d1(n: Nat, m: Nat): Eq (mymul n (succ m)) (myadd n (mymul n m)) =\n    rfl",
    ),
    (
        "M",
        "m_d2",
        "def myadd(x: Nat, y: Nat): Nat =\n    match y {\n        case zero => x\n        case succ(n) => succ (myadd x n)\n    }\n\ndef mymul(x: Nat, y: Nat): Nat =\n    match y {\n        case zero => zero\n        case succ(n) => myadd x (mymul x n)\n    }\n\ndef m_d2(n: Nat, m: Nat): Eq (mymul n (succ (succ m))) (myadd n (myadd n (mymul n m))) =\n    rfl",
    ),
    (
        "M",
        "m_d3",
        "def myadd(x: Nat, y: Nat): Nat =\n    match y {\n        case zero => x\n        case succ(n) => succ (myadd x n)\n    }\n\ndef mymul(x: Nat, y: Nat): Nat =\n    match y {\n        case zero => zero\n        case succ(n) => myadd x (mymul x n)\n    }\n\ndef m_d3(n: Nat, m: Nat): Eq (mymul n (succ (succ (succ m)))) (myadd n (myadd n (myadd n (mymul n m)))) =\n    rfl",
    ),
    (
        "M",
        "m_half",
        "def myadd(x: Nat, y: Nat): Nat =\n    match y {\n        case zero => x\n        case succ(n) => succ (myadd x n)\n    }\n\ndef mymul(x: Nat, y: Nat): Nat =\n    match y {\n        case zero => zero\n        case succ(n) => myadd x (mymul x n)\n    }\n\ndef m_half(n: Nat, m: Nat): Eq (mymul n (succ (succ m))) (myadd n (mymul n (succ m))) =\n    rfl",
    ),
    // ═══ E：Eq 端点 vs 纯 Nat 表达式 / 包在构造子里 ═════════════════════
    (
        "E",
        "e_ident_d2",
        "def e_ident_d2(n: Nat, m: Nat): Eq (nat_mul n (succ (succ m))) (nat_mul n (succ (succ m))) =\n    rfl",
    ),
    (
        "E",
        "e_under_succ_d1",
        "def e_under_succ_d1(n: Nat, m: Nat): Eq (succ (nat_mul n (succ m))) (succ (nat_add n (nat_mul n m))) =\n    rfl",
    ),
    (
        "E",
        "e_under_succ_d2",
        "def e_under_succ_d2(n: Nat, m: Nat): Eq (succ (nat_mul n (succ (succ m)))) (succ (nat_add n (nat_add n (nat_mul n m)))) =\n    rfl",
    ),
    (
        "E",
        "e_nat_expr",
        "def e_nat_expr(n: Nat, m: Nat): Nat =\n    nat_mul n (succ (succ m))",
    ),
    // ═══ L2：l_real 的两种「去 let / 去自递归」变体（定位触发条件）══════════
    (
        "L2",
        "l_inline_all",
        "def l_inline_all(n: Nat, a: Nat, b: Nat): Eq (n * (a + b)) ((n * a) + (n * b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            trans (cong (nat_add n) (l_inline_all n a k)) (trans (symm (add_assoc n (n * a) (n * k))) (trans (cong2 nat_add (add_comm n (n * a)) rfl) (add_assoc (n * a) n (n * k))))\n    }",
    ),
    (
        "L2",
        "l_chain_call",
        "def l_src(n: Nat, a: Nat, b: Nat): Eq (n * (a + b)) ((n * a) + (n * b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = cong (nat_add n) (l_src n a k);\n            let p2 = symm (add_assoc n (n * a) (n * k));\n            let p3 = cong2 nat_add (add_comm n (n * a)) rfl;\n            let p4 = add_assoc (n * a) n (n * k);\n            trans p1 (trans p2 (trans p3 p4))\n    }\n\ndef l_chain_call(n: Nat, a: Nat, b: Nat): Eq (n * (a + b)) ((n * a) + (n * b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = cong (nat_add n) (l_src n a k);\n            let p2 = symm (add_assoc n (n * a) (n * k));\n            let p3 = cong2 nat_add (add_comm n (n * a)) rfl;\n            let p4 = add_assoc (n * a) n (n * k);\n            trans p1 (trans p2 (trans p3 p4))\n    }",
    ),
    // ═══ M2：自定义 Peano（myadd/mymul）复刻**完整 mul_distrib_left 脚本** ═══
    // 判定「残留缺口是否只在 nat」：若这里同样 Err，则与 nat/prim 无关，是转换机制。
    (
        "M2",
        "m_distrib",
        "def myadd(x: Nat, y: Nat): Nat =\n    match y {\n        case zero => x\n        case succ(n) => succ (myadd x n)\n    }\n\ndef mymul(x: Nat, y: Nat): Nat =\n    match y {\n        case zero => zero\n        case succ(n) => myadd x (mymul x n)\n    }\n\ndef myadd_zero_left(a: Nat): Eq (myadd zero a) a =\n    match a {\n        case zero => rfl\n        case succ(k) => cong_succ (myadd_zero_left k)\n    }\n\ndef myadd_succ_left(n: Nat, m: Nat): Eq (myadd (succ n) m) (succ (myadd n m)) =\n    match m {\n        case zero => refl[Nat] (succ n)\n        case succ(k) => cong_succ (myadd_succ_left n k)\n    }\n\ndef myadd_comm(n: Nat, m: Nat): Eq (myadd n m) (myadd m n) =\n    match m {\n        case zero => symm (myadd_zero_left n)\n        case succ(k) => trans (cong_succ (myadd_comm n k)) (symm (myadd_succ_left k n))\n    }\n\ndef myadd_assoc(n: Nat, m: Nat, k: Nat): Eq (myadd (myadd n m) k) (myadd n (myadd m k)) =\n    match k {\n        case zero => rfl\n        case succ(l) => cong_succ (myadd_assoc n m l)\n    }\n\ndef mymul_distrib(n: Nat, a: Nat, b: Nat): Eq (mymul n (myadd a b)) (myadd (mymul n a) (mymul n b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = cong (myadd n) (mymul_distrib n a k);\n            let p2 = symm (myadd_assoc n (mymul n a) (mymul n k));\n            let p3 = cong2 myadd (myadd_comm n (mymul n a)) rfl;\n            let p4 = myadd_assoc (mymul n a) n (mymul n k);\n            trans p1 (trans p2 (trans p3 p4))\n    }",
    ),
    // ═══ L3：把失败判断**缩到一条表达式**（归纳假设经绑定变量进入箭头体，
    //         绕开 R 组里参数位 Eq 被两版都拒的独立 bug）═══════════════════
    // 只做到「assoc 一步」的端点：目标 RHS 不含 n*(succ k) 这种**需要再展开一层**
    // 的项 ⇒ 预期 HEAD 也 Ok。
    (
        "L3",
        "l_assoc_only",
        "def l_assoc_only(n: Nat, a: Nat, k: Nat): Eq (n * (a + k)) ((n * a) + (n * k)) -> Eq (n * (a + succ k)) ((n + (n * a)) + (n * k)) =\n    h => trans (cong (nat_add n) h) (symm (add_assoc n (n * a) (n * k)))",
    ),
    // 端点写成真实目标形（RHS 里 n*(succ k) 要再展开一层）⇒ 预期 HEAD Err。
    (
        "L3",
        "l_fn",
        "def l_fn(n: Nat, a: Nat, k: Nat): Eq (n * (a + k)) ((n * a) + (n * k)) -> Eq (n * (a + succ k)) ((n * a) + (n * (succ k))) =\n    h => trans (cong (nat_add n) h) (trans (symm (add_assoc n (n * a) (n * k))) (trans (cong2 nat_add (add_comm n (n * a)) rfl) (add_assoc (n * a) n (n * k))))",
    ),
    // 同上但全用显式 nat_add/nat_mul（排除运算符脱糖影响）。
    (
        "L3",
        "l_fn_x",
        "def l_fn_x(n: Nat, a: Nat, k: Nat): Eq (nat_mul n (nat_add a k)) (nat_add (nat_mul n a) (nat_mul n k)) -> Eq (nat_mul n (nat_add a (succ k))) (nat_add (nat_mul n a) (nat_mul n (succ k))) =\n    h => trans (cong (nat_add n) h) (trans (symm (add_assoc n (nat_mul n a) (nat_mul n k))) (trans (cong2 nat_add (add_comm n (nat_mul n a)) rfl) (add_assoc (nat_mul n a) n (nat_mul n k))))",
    ),
    // 把 cong (nat_add n) 换成显式 lambda（部分应用 vs 全 lambda）。
    (
        "L3",
        "l_fn_lam",
        "def l_fn_lam(n: Nat, a: Nat, k: Nat): Eq (n * (a + k)) ((n * a) + (n * k)) -> Eq (n * (a + succ k)) ((n * a) + (n * (succ k))) =\n    h => trans (cong (z => nat_add n z) h) (trans (symm (add_assoc n (n * a) (n * k))) (trans (cong2 nat_add (add_comm n (n * a)) rfl) (add_assoc (n * a) n (n * k))))",
    ),
    // 左右交换：同一证明镜像到 Eq (x1+x2) (n*(a+b))。
    (
        "L3",
        "l_swap",
        "def l_swap(n: Nat, a: Nat, b: Nat): Eq ((n * a) + (n * b)) (n * (a + b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = symm (add_assoc (n * a) n (n * k));\n            let p2 = symm (cong2 nat_add (add_comm n (n * a)) rfl);\n            let p3 = add_assoc n (n * a) (n * k);\n            trans p1 (trans p2 p3)\n    }",
    ),
    // ═══ L4：2×2 判据——触发点是「运算符糖」还是「def 调用当 IH」？═══════════
    // 已知：l_fn_x（箭头 + 全显式 + 变量 h）两版都 Ok；l_real（运算符 + 递归 def）L13a Err。
    // 这四格分开「语句端点的糖」与「证明体里的糖」。
    (
        "L4",
        "x_real",
        "def x_real(n: Nat, a: Nat, b: Nat): Eq (nat_mul n (nat_add a b)) (nat_add (nat_mul n a) (nat_mul n b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = cong (nat_add n) (x_real n a k);\n            let p2 = symm (add_assoc n (nat_mul n a) (nat_mul n k));\n            let p3 = cong2 nat_add (add_comm n (nat_mul n a)) rfl;\n            let p4 = add_assoc (nat_mul n a) n (nat_mul n k);\n            trans p1 (trans p2 (trans p3 p4))\n    }",
    ),
    (
        "L4",
        "x_goal_op",
        "def x_goal_op(n: Nat, a: Nat, b: Nat): Eq (n * (a + b)) ((n * a) + (n * b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = cong (nat_add n) (x_goal_op n a k);\n            let p2 = symm (add_assoc n (nat_mul n a) (nat_mul n k));\n            let p3 = cong2 nat_add (add_comm n (nat_mul n a)) rfl;\n            let p4 = add_assoc (nat_mul n a) n (nat_mul n k);\n            trans p1 (trans p2 (trans p3 p4))\n    }",
    ),
    (
        "L4",
        "x_real_inline",
        "def x_real_inline(n: Nat, a: Nat, b: Nat): Eq (nat_mul n (nat_add a b)) (nat_add (nat_mul n a) (nat_mul n b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            trans (cong (nat_add n) (x_real_inline n a k)) (trans (symm (add_assoc n (nat_mul n a) (nat_mul n k))) (trans (cong2 nat_add (add_comm n (nat_mul n a)) rfl) (add_assoc (nat_mul n a) n (nat_mul n k))))\n    }",
    ),
    (
        "L4",
        "x_chain",
        "def x_src(n: Nat, a: Nat, b: Nat): Eq (nat_mul n (nat_add a b)) (nat_add (nat_mul n a) (nat_mul n b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = cong (nat_add n) (x_src n a k);\n            let p2 = symm (add_assoc n (nat_mul n a) (nat_mul n k));\n            let p3 = cong2 nat_add (add_comm n (nat_mul n a)) rfl;\n            let p4 = add_assoc (nat_mul n a) n (nat_mul n k);\n            trans p1 (trans p2 (trans p3 p4))\n    }\n\ndef x_chain(n: Nat, a: Nat, b: Nat): Eq (nat_mul n (nat_add a b)) (nat_add (nat_mul n a) (nat_mul n b)) =\n    match b {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = cong (nat_add n) (x_src n a k);\n            let p2 = symm (add_assoc n (nat_mul n a) (nat_mul n k));\n            let p3 = cong2 nat_add (add_comm n (nat_mul n a)) rfl;\n            let p4 = add_assoc (nat_mul n a) n (nat_mul n k);\n            trans p1 (trans p2 (trans p3 p4))\n    }",
    ),
    // ═══ X：对照（语句本身不成立，两版都该 Err）════════════════════════
    (
        "X",
        "x_comm_false",
        "def x_comm_false(n: Nat, m: Nat): Eq (nat_add n m) (nat_add m n) =\n    rfl",
    ),
    (
        "X",
        "x_mul_false",
        "def x_mul_false(n: Nat, m: Nat): Eq (nat_mul n (succ m)) (nat_mul m (succ n)) =\n    rfl",
    ),
    (
        "X",
        "x_short",
        "def x_short(n: Nat, m: Nat): Eq (nat_mul n (succ (succ m))) (nat_add n (nat_mul n m)) =\n    rfl",
    ),
    (
        "X",
        "x_long",
        "def x_long(n: Nat, m: Nat): Eq (nat_mul n (succ m)) (nat_add n (nat_add n (nat_mul n m))) =\n    rfl",
    ),
];

/// 跑整个矩阵，返回每行的判定（l13, l13a）。
fn run_matrix(prefix: &str) -> Vec<(&'static str, &'static str, V, V)> {
    let mut out = Vec::with_capacity(CASES.len());
    for (group, id, snippet) in CASES {
        let src = format!("{prefix}\n{snippet}\n");
        let a = run_l13a(&src);
        let r = run_l13(&src);
        out.push((*group, *id, r, a));
    }
    out
}

/// 子进程入口：只打印机器可读行（父进程解析），环境变量由父进程注入。
#[test]
fn matrix_worker() {
    let prefix = mini_prelude();
    let rows = run_matrix(&prefix);
    println!(
        "[mode] FORCE_COMPOSE={:?} NO_COMPOSE={:?} READBACK_GATE={:?} COMPOSE_MODE={:?}",
        std::env::var("L13A_FORCE_COMPOSE").ok(),
        std::env::var("L13A_NO_COMPOSE").ok(),
        std::env::var("L13A_READBACK_GATE").ok(),
        std::env::var("L13A_COMPOSE_MODE").ok(),
    );
    for (group, id, r, a) in rows {
        println!(
            "ROW\t{group}\t{id}\t{}\t{}\t{}\t{}",
            r.tag(),
            a.tag(),
            short(&r.detail(), 120),
            short(&a.detail(), 120)
        );
    }
}

fn parse_rows(stdout: &str) -> Vec<(String, String, String, String, String, String)> {
    let mut out = Vec::new();
    for line in stdout.lines() {
        let line = line.trim_start();
        if let Some(rest) = line.strip_prefix("ROW\t") {
            let f: Vec<&str> = rest.splitn(6, '\t').collect();
            if f.len() == 6 {
                out.push((
                    f[0].to_owned(),
                    f[1].to_owned(),
                    f[2].to_owned(),
                    f[3].to_owned(),
                    f[4].to_owned(),
                    f[5].to_owned(),
                ));
            }
        }
    }
    out
}

fn spawn_child(mode_envs: &[(&str, &str)]) -> Vec<(String, String, String, String, String, String)> {
    let exe = std::env::current_exe().expect("current_exe");
    let mut cmd = std::process::Command::new(exe);
    cmd.args(["--exact", "matrix_worker", "--nocapture"]);
    // 显式清掉环境里可能继承的开关，保证列语义干净。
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
    for (k, v) in mode_envs {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("spawn matrix_worker child");
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let rows = parse_rows(&stdout);
    if rows.is_empty() {
        panic!(
            "child 没有产出 ROW 行（status={:?}）\nstdout tail:\n{}\nstderr tail:\n{}",
            out.status.code(),
            stdout.chars().rev().take(2000).collect::<String>().chars().rev().collect::<String>(),
            String::from_utf8_lossy(&out.stderr)
                .chars()
                .rev()
                .take(2000)
                .collect::<String>()
                .chars()
                .rev()
                .collect::<String>()
        );
    }
    rows
}

#[test]
fn differential_matrix() {
    let prefix = mini_prelude();
    println!(
        "[mini-prelude] {} bytes (op + eq + nat[..mul_distrib_left])  cases={}",
        prefix.len(),
        CASES.len()
    );

    // 列 1：本进程（HEAD 默认开关）。
    let base = run_matrix(&prefix);
    // 列 2：子进程 L13A_FORCE_COMPOSE=off（force 侧组合重写关闭）。
    let off = spawn_child(&[("L13A_FORCE_COMPOSE", "off")]);
    // 列 3：force-off + unify 侧组合也关（L13A_NO_COMPOSE=1），定位两侧各自的贡献。
    let off_both = spawn_child(&[("L13A_FORCE_COMPOSE", "off"), ("L13A_NO_COMPOSE", "1")]);

    let off_map: std::collections::HashMap<(String, String), (String, String, String, String)> = off
        .iter()
        .map(|(g, i, l, a, le, ae)| {
            ((g.clone(), i.clone()), (l.clone(), a.clone(), le.clone(), ae.clone()))
        })
        .collect();
    let offb_map: std::collections::HashMap<(String, String), (String, String, String, String)> = off_both
        .iter()
        .map(|(g, i, l, a, le, ae)| {
            ((g.clone(), i.clone()), (l.clone(), a.clone(), le.clone(), ae.clone()))
        })
        .collect();

    println!("──────────────────────────────────────────────────────────────────────────────");
    println!("group\tid\tL13\tA:head\tA:force-off\tA:force-off+no-compose\tA:head.err");
    let mut gap_head: Vec<String> = Vec::new();
    let mut gap_off: Vec<String> = Vec::new();
    let mut still_err_off: Vec<String> = Vec::new();
    for (group, id, r, a) in &base {
        let key = (group.to_string(), id.to_string());
        let o = off_map.get(&key);
        let ob = offb_map.get(&key);
        let a_off = o.map(|x| x.1.clone()).unwrap_or_else(|| "?".into());
        let a_offb = ob.map(|x| x.1.clone()).unwrap_or_else(|| "?".into());
        if matches!(r, V::Ok) && matches!(a, V::Err(_)) {
            gap_head.push(format!("{group}/{id}"));
        }
        if a_off == "Err" {
            still_err_off.push(format!("{group}/{id}"));
        }
        if o.map(|x| x.0.as_str() == "Ok" && x.1.as_str() == "Err").unwrap_or(false) {
            gap_off.push(format!("{group}/{id}"));
        }
        println!(
            "{group}\t{id}\t{}\t{}\t{}\t{}\t[{}]",
            r.tag(),
            a.tag(),
            a_off,
            a_offb,
            short(&a.detail(), 110)
        );
        if a_off == "Err" {
            if let Some(x) = o {
                println!("\t\t└ force-off err: [{}]", short(&x.3, 110));
            }
        }
    }
    println!("──────────────────────────────────────────────────────────────────────────────");
    println!("GAP@head (L13-Ok & L13a-Err) = {} : {gap_head:?}", gap_head.len());
    println!("GAP@force-off               = {} : {gap_off:?}", gap_off.len());
    println!(
        "L13a-Err@force-off           = {} : {still_err_off:?}",
        still_err_off.len()
    );
}
/// 最小差分对的**取证**：把 `l_real`（= prelude `mul_distrib_left` 的同形脚本，
/// 只是换成这份文件里的自由名）在 HEAD / force-off 下的完整首错打出来，并钉住判定。
#[test]
fn minimal_pair_evidence() {
    let prefix = mini_prelude();
    let snippet = CASES
        .iter()
        .find(|(_, id, _)| *id == "l_real")
        .map(|(_, _, s)| *s)
        .expect("l_real case");
    let src = format!("{prefix}\n{snippet}\n");

    let r = run_l13(&src);
    let a = run_l13a(&src);
    println!("### minimal pair: L13 vs L13a (HEAD switches)");
    println!("  L13 = {}", r.tag());
    if let V::Err(e) = &r {
        println!("  L13.err = {}", short(e, 300));
    }
    println!("  L13a = {}", a.tag());
    if let V::Err(e) = &a {
        println!("  L13a.err (full) >>>\n{e}\n<<<");
    }

    let off = spawn_child(&[("L13A_FORCE_COMPOSE", "off")]);
    let row = off
        .iter()
        .find(|(_, id, _, _, _, _)| id == "l_real")
        .expect("l_real row in force-off child");
    println!("  L13a@force-off = {}", row.3);
    if row.3 == "Err" {
        println!("  L13a@force-off.err = {}", short(&row.5, 300));
    }

    assert!(matches!(r, V::Ok), "L13 参考版必须接受最小差分对");
    assert!(matches!(a, V::Err(_)), "L13a@HEAD 必须拒绝最小差分对");
    assert_eq!(row.3, "Ok", "L13a@force-off 必须接受最小差分对");
}

/// 用例集合的健全性：必须同时含 L13-Ok 与 L13-Err，否则矩阵没有标定意义。
#[test]
fn matrix_has_both_sides() {
    let prefix = mini_prelude();
    let mut n_ok = 0usize;
    let mut n_err = 0usize;
    for (_, _, snippet) in CASES {
        let src = format!("{prefix}\n{snippet}\n");
        match run_l13(&src) {
            V::Ok => n_ok += 1,
            V::Err(_) => n_err += 1,
        }
    }
    println!("L13 verdicts over {} cases: Ok={n_ok} Err={n_err}", CASES.len());
    assert!(n_ok > 0 && n_err > 0, "矩阵应同时含 Ok 与 Err 用例");
}