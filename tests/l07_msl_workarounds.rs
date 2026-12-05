//! L07 `mul_succ_left` 的**源码级绕过尝试**（2026-12-05）。
//!
//! 目标：在不改引擎的前提下，找到一个能让 prelude 装起来的写法。
//! 每条用例都很小，失败即记一条「这条路不通」，避免后人重复。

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

def add_succ_left(n: Nat, m: Nat): Eq (nat_add (succ n) m) (succ (nat_add n m)) =
    match m {
        case zero => refl[Nat] (succ n)
        case succ(k) => cong_succ (add_succ_left n k)
    }

def add_assoc(n: Nat, m: Nat, k: Nat): Eq (nat_add (nat_add n m) k) (nat_add n (nat_add m k)) =
    match k {
        case zero => rfl
        case succ(l) => cong_succ (add_assoc n m l)
    }
"#;

fn check(src: &str) -> Result<String, String> {
    let s = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || elaboration_zoo_lsp::L07_sum_type::run(&s, 0).map_err(|e| format!("{e:?}")))
        .unwrap()
        .join()
        .unwrap()
}

fn report(name: &str, body: &str) -> bool {
    match check(&format!("{BASE}{body}")) {
        Ok(_) => {
            println!("[OK ] {name}");
            true
        }
        Err(e) => {
            let mut t = e.replace('\n', " ");
            t.truncate(150);
            println!("[ERR] {name}\n      {t}");
            false
        }
    }
}

// W1：全显式实参的 trans（不做隐参推断）
const W1_EXPLICIT: &str = r##"
def msl(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (nat_add (nat_mul n m) m) =
    match m {
        case zero => rfl
        case succ(k) =>
            let p1 = cong (nat_add (succ n)) (msl n k);
            let p2 = add_succ_left n (nat_add (nat_mul n k) k);
            let p3 = symm (cong succ (add_assoc n (nat_mul n k) k));
            trans p1 (trans p2 p3)
    }
"##;

// W2：把三段各自的类型全写进 let 注解
const W2_ANNOTATED: &str = r##"
def msl(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (nat_add (nat_mul n m) m) =
    match m {
        case zero => rfl
        case succ(k) =>
            let p1: Eq (nat_add (succ n) (nat_mul (succ n) k)) (nat_add (succ n) (nat_add (nat_mul n k) k)) = cong (nat_add (succ n)) (msl n k);
            let p2: Eq (nat_add (succ n) (nat_add (nat_mul n k) k)) (succ (nat_add n (nat_add (nat_mul n k) k))) = add_succ_left n (nat_add (nat_mul n k) k);
            let p3: Eq (succ (nat_add n (nat_add (nat_mul n k) k))) (succ (nat_add (nat_mul n k) k)) = symm (cong succ (add_assoc n (nat_mul n k) k));
            trans p1 (trans p2 p3)
    }
"##;

// W3：显式给出 trans 的全部隐参
const W3_TRANS_EXPLICIT: &str = r##"
def msl(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (nat_add (nat_mul n m) m) =
    match m {
        case zero => rfl
        case succ(k) =>
            let p1 = cong (nat_add (succ n)) (msl n k);
            let p2 = add_succ_left n (nat_add (nat_mul n k) k);
            let p3 = symm (cong succ (add_assoc n (nat_mul n k) k));
            trans[Nat, nat_add (succ n) (nat_mul (succ n) k), nat_add (succ n) (nat_add (nat_mul n k) k), nat_add (succ n) (nat_add (nat_mul n k) k)] p1 p2
    }
"##;

// W4：绕开 cong，直接用 trans 链；p1 用 subst 形式
const W4_SUBST: &str = r##"
def msl(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (nat_add (nat_mul n m) m) =
    match m {
        case zero => rfl
        case succ(k) =>
            let p2 = add_succ_left n (nat_add (nat_mul n k) k);
            let p3 = symm (cong succ (add_assoc n (nat_mul n k) k));
            trans (cong (nat_add (succ n)) (msl n k)) (trans p2 p3)
    }
"##;

// W5：把引理写成「先展开递归调用，再换形」的两段式
const W5_SPLIT: &str = r##"
def step(n: Nat, k: Nat): Eq (nat_add (succ n) (nat_mul (succ n) k)) (nat_add (succ n) (nat_add (nat_mul n k) k)) =
    cong (nat_add (succ n)) (msl n k)

def msl(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (nat_add (nat_mul n m) m) =
    match m {
        case zero => rfl
        case succ(k) =>
            trans (step n k) (trans (add_succ_left n (nat_add (nat_mul n k) k)) (symm (cong succ (add_assoc n (nat_mul n k) k))))
    }
"##;

#[test]
fn source_level_workarounds() {
    let mut ok = Vec::new();
    if report("W1 full recursive (baseline)", W1_EXPLICIT) { ok.push("W1"); }
    if report("W2 annotated lets", W2_ANNOTATED) { ok.push("W2"); }
    if report("W3 explicit trans args", W3_TRANS_EXPLICIT) { ok.push("W3"); }
    if report("W4 explicit cong in trans", W4_SUBST) { ok.push("W4"); }
    if report("W5 split helper def", W5_SPLIT) { ok.push("W5"); }
    println!("[SUMMARY] 可用写法: {ok:?}");
}
