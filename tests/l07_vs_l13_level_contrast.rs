//! L07 vs L13 在同一份 `mul_succ_left` 上的**层级行为对照**（2026-12-05）。
//!
//! 白盒探针实测（已移除）：
//! - L07 的 `Match/Match` 慢路径：`l` 逐 2 递增 7→9→11→…→69，捕获 env 恒为 2 槽。
//! - L13 的同一路径：`l` 只在 3/4/6 之间**重复命中**，从不递增。
//! 本文件把这条差异钉成黑盒断言（不靠探针）：L13 接受、L07 拒绝、且 L13 不耗尽预算。

const MSL: &str = r#"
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

def symm[A, x: A, y: A](e: Eq[A] x y): Eq[A] y x =
    match e {
        case refl(a) => refl[A] a
    }

def trans[A, x: A, y: A, z: A](e1: Eq[A] x y, e2: Eq[A] y z): Eq[A] x z =
    match e1 {
        case refl(a) => e2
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

fn run07() -> Result<(), String> {
    let s = MSL.to_owned();
    std::thread::Builder::new().stack_size(64 * 1024 * 1024)
        .spawn(move || elaboration_zoo_lsp::L07_sum_type::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")))
        .unwrap().join().unwrap()
}

fn run13() -> Result<(), String> {
    let s = MSL.to_owned();
    std::thread::Builder::new().stack_size(64 * 1024 * 1024)
        .spawn(move || elaboration_zoo_lsp::L13_namespace::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")))
        .unwrap().join().unwrap()
}

/// 调查起点是「L13 接受、L07 拒绝」；**2026-12-08 L07 已修复，两层都接受**。
/// 本测试保留为「修复后的一致性对照」：两层对同一份 msl 判定相同。
#[test]
fn both_layers_accept_after_fix() {
    assert!(run13().is_ok(), "L13 应接受 mul_succ_left");
    assert!(
        run07().is_ok(),
        "L07 现在也应接受 mul_succ_left（2026-12-08 修复），实际：{:?}",
        run07()
    );
}

/// L13 的失败/成功**不依赖**放宽预算：它默认预算下就接受。
/// （对照 L07：默认预算拒绝、放大 12000 倍仍拒绝——见 repro 测试文件。）
#[test]
fn l13_accepts_with_default_budget() {
    // 该测试本身在默认环境下跑，因此「接受」即证明默认预算够用。
    assert!(run13().is_ok());
}
