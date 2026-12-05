//! env 从快路径判据里拿掉，健全性还成立吗？（2026-12-05）。
//!
//! §17.7 的理论主张：`env` 是表示细节，不该是 `≡` 的必要条件。
//! 若这条成立，去掉它只应**增加**可判等的情形（完备性），不应**减少**拒绝（健全性）。
//! 本文件钉住「必须仍然被拒」的那批反例——它们是去掉 env 后的安全阀。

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

fn run(src: &str) -> Result<(), String> {
    let s = src.to_owned();
    std::thread::Builder::new().stack_size(64 * 1024 * 1024)
        .spawn(move || elaboration_zoo_lsp::L07_sum_type::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")))
        .unwrap().join().unwrap()
}

/// 反例 1：`nat_mul n m` 与 `nat_add (nat_mul n m') m` 在 n/m 固定但不同时**不等**。
/// 用 `rfl` 证明它们相等必须被拒（这是假命题）。
#[test]
fn distinct_stuck_forms_still_rejected() {
    let src = format!(
        "{BASE}\ndef bogus(n: Nat, m: Nat): Eq (nat_mul n m) (nat_add (nat_mul n m) m) = rfl\n"
    );
    let r = run(&src);
    assert!(r.is_err(), "假命题必须被拒，实际：{r:?}");
}

/// 反例 2：`succ n` 与 `n` 在结构上不同，不能被 env 无关的短路证成相等。
#[test]
fn succ_vs_self_still_rejected() {
    let src = format!("{BASE}\ndef bogus2(n: Nat): Eq (succ n) n = rfl\n");
    assert!(run(&src).is_err(), "succ n ≢ n 必须被拒");
}

/// 反例 3：不同构造子族的卡住值不能相等。
#[test]
fn different_ctors_still_rejected() {
    let src = format!("{BASE}\ndef bogus3(n: Nat, m: Nat): Eq (nat_add n m) (nat_mul n m) = rfl\n");
    assert!(run(&src).is_err(), "nat_add ≢ nat_mul 必须被拒");
}
