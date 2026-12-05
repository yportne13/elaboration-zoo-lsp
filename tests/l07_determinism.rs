//! 转换算法的**幂等性/单调性**探针（2026-12-05）。
//!
//! 理论问题：L07 的 `unify` 是 `bool`-式判等（成功/失败），不是会产生判定的算法。
//! 若它幂等（同一对值重复判等结果相同），才可能作为「可重入重写」的健全基础。
//! 本文件只验证可复现的那条：同一份源码重复 `run` 两次，判定必须一致。

const SRC: &str = r#"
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

def cong_succ[x: Nat, y: Nat](e: Eq x y): Eq (succ x) (succ y) =
    cong succ e

def asl(n: Nat, m: Nat): Eq (nat_add (succ n) m) (succ (nat_add n m)) =
    match m {
        case zero => refl[Nat] (succ n)
        case succ(k) => cong_succ (asl n k)
    }

def ac(n: Nat, m: Nat, k: Nat): Eq (nat_add (nat_add n m) k) (nat_add n (nat_add m k)) =
    match k {
        case zero => rfl
        case succ(l) => cong_succ (ac n m l)
    }

def msl(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (nat_add (nat_mul n m) m) =
    match m {
        case zero => rfl
        case succ(k) =>
            let p1 = cong (nat_add (succ n)) (msl n k);
            let p2 = asl n (nat_add (nat_mul n k) k);
            let p3 = symm (cong succ (ac n (nat_mul n k) k));
            trans p1 (trans p2 p3)
    }
"#;

const SRC_SYMM: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def symm[A, x: A, y: A](e: Eq[A] x y): Eq[A] y x =
    match e {
        case refl(a) => refl[A] a
    }
"#;

fn run(src: &str) -> Result<(), String> {
    let s = src.to_owned();
    std::thread::Builder::new().stack_size(64 * 1024 * 1024)
        .spawn(move || elaboration_zoo_lsp::L07_sum_type::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")))
        .unwrap().join().unwrap()
}

/// 判定必须是**确定的**：同一输入重复 20 次，接受/拒绝不能翻转。
#[test]
fn verdict_is_deterministic() {
    for _ in 0..20 {
        assert!(run(SRC).is_err(), "msl 应稳定拒绝");
    }
    for _ in 0..20 {
        run(SRC_SYMM).unwrap_or_else(|e| panic!("symm 应稳定接受：{e}"));
    }
}
