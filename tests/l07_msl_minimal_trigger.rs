//! 最小触发形态搜索（2026-12-05），**每条候选先过 L13 合法性过滤**。
//!
//! 前几轮教训：手写对照用例时很容易构造出**本身非法**的样本（L13 也拒），
//! 据此下结论会错。本文件把过滤硬编码进流程：
//! 只有 `L13 接受 && L07 拒绝` 才记为 GAP。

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

def sub_succ_left(n: Nat, m: Nat): Eq (nat_add (succ n) m) (succ (nat_add n m)) =
    match m {
        case zero => refl[Nat] (succ n)
        case succ(k) => cong_succ (sub_succ_left n k)
    }

def add_assoc2(n: Nat, m: Nat, k: Nat): Eq (nat_add (nat_add n m) k) (nat_add n (nat_add m k)) =
    match k {
        case zero => rfl
        case succ(l) => cong_succ (add_assoc2 n m l)
    }
"#;

fn run07(src: &str) -> Result<(), String> {
    let s = src.to_owned();
    std::thread::Builder::new().stack_size(64 * 1024 * 1024)
        .spawn(move || elaboration_zoo_lsp::L07_sum_type::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")))
        .unwrap().join().unwrap()
}

fn run13(src: &str) -> Result<(), String> {
    let s = src.to_owned();
    std::thread::Builder::new().stack_size(64 * 1024 * 1024)
        .spawn(move || elaboration_zoo_lsp::L13_namespace::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")))
        .unwrap().join().unwrap()
}

fn verdict(name: &str, body: &str) -> &'static str {
    let src = format!("{BASE}{body}");
    let v13 = run13(&src);
    let v07 = run07(&src);
    match (&v13, &v07) {
        (Err(_), _) => { println!("[BAD-CASE] {name}"); "bad" }
        (Ok(()), Ok(())) => { println!("[BOTH-OK ] {name}"); "ok" }
        (Ok(()), Err(_)) => { println!("[GAP     ] {name}"); "gap" }
    }
}

/// 目标：找出**仍成立**的最小递归证明。逐步剥掉 p3、p2，看 GAP 何时消失。
#[test]
fn shrink_the_lemma() {
    let mut rows: Vec<(&'static str, &'static str)> = Vec::new();

    // N0：prelude 原形（3 段 trans），已知 GAP
    let n0 = "\ndef msl(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (nat_add (nat_mul n m) m) =\n    match m {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = cong (nat_add (succ n)) (msl n k);\n            let p2 = sub_succ_left n (nat_add (nat_mul n k) k);\n            let p3 = symm (cong succ (add_assoc2 n (nat_mul n k) k));\n            trans p1 (trans p2 p3)\n    }\n";
    rows.push(("N0 prelude 原形（p1+p2+p3）", n0));

    // N1：去掉 p3，把结论右侧改写成「succ ((n+D)+k)」形态（数学上仍成立）
    let n1 = "\ndef msl(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (succ (nat_add (nat_add n (nat_mul n m)) m)) =\n    match m {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = cong (nat_add (succ n)) (msl n k);\n            let p2 = sub_succ_left n (nat_add (nat_mul n k) k);\n            trans p1 (trans p2 (cong succ (add_assoc2 n (nat_mul n k) k)))\n    }\n";
    rows.push(("N1 仍要 add_assoc（换写法）", n1));

    // N2：只留 p1 + p2，结论停在 p2 的终点（不需要 add_assoc）
    let n2 = "\ndef msl(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (succ (nat_add n (nat_add (nat_mul n m) m))) =\n    match m {\n        case zero => rfl\n        case succ(k) =>\n            let p1 = cong (nat_add (succ n)) (msl n k);\n            let p2 = sub_succ_left n (nat_add (nat_mul n k) k);\n            trans p1 p2\n    }\n";
    rows.push(("N2 只留 p1+p2", n2));

    let mut gaps: Vec<&str> = Vec::new();
    let mut bads: Vec<&str> = Vec::new();
    for (name, body) in rows {
        match verdict(name, body) {
            "gap" => gaps.push(name),
            "bad" => bads.push(name),
            _ => {}
        }
    }
    println!("[GAPS] {gaps:?}  [BADS] {bads:?}");
    // 2026-12-08：L07 修复后 GAP 应当**消失**（prelude 原形两侧都 OK）。
    // 缩写出的一版与两版仍**数学上不成立**（L13 也拒），因为「去掉 p3/p2 仍成立」
    // 这条直觉是错的 —— 这条结论不受 L07 修复影响。
    assert!(gaps.is_empty(), "GAP 应已消失（L07 于 2026-12-08 修复）：{gaps:?}");
    assert_eq!(bads.len(), 2, "两条缩写版本应被 L13 判为非法");
}
