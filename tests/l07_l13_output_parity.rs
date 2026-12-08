//! L07×L13 输出等价对照（2026-12-04）。
//!
//! ## 为什么需要这个
//!
//! `tests/l07_mul_succ_left_repro.rs` 已经证明：同一份源码 L13 接受、L07–L12 拒绝，
//! 且与 Nat 表示、primop、预算都无关。但「L13 接受」只说明它**不报错**，不能说明
//! 它的 `println`/归一化结果与 L07 一致——L07 是参考版，L13 是产品层，两者本该在
//! 共同支持的子集上逐字节一致。
//!
//! 本文件把这件事做成可跑的对照：同一批源码分别喂 L07（参考版）与 L13，
//! 比较**接受/拒绝**与**输出字符串**。
//!
//! ## 本轮实测：`Nat` 的打印形态本身就不同
//!
//! ```text
//! 源码               println (nat_mul (succ (succ zero)) (succ (succ zero)))
//! L07（参考版）      Nat::succ(Nat::succ(Nat::succ(Nat::succ(Nat::zero))))
//! L13（产品层）      4
//! ```
//!
//! L13 把 `enum Nat` 的一元链折叠成原生 `Val::Nat(u64)` 并直接打印十进制。
//! 这不是缺陷（是产品层刻意的表示），但它意味着**跨层的 `Ok` 输出不能逐字节对照**；
//! 真正能对照的是「是否接受 / 是否拒绝」与「每个值在各自层里是否已归约到 WHNF」。
//!
//! ## 判定口径
//!
//! - 接受/拒绝必须一致（`mul_succ_left` 那一类是**已知例外**，单独钉住）。
//! - `Ok` 输出按**各自层的 `Nat` 形态**逐行比对（形态写死，不是「不比较」）。

fn l07(src: &str) -> Result<String, String> {
    let s = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || elaboration_zoo_lsp::L07_sum_type::run(&s, 0).map_err(|e| format!("{e:?}")))
        .unwrap()
        .join()
        .unwrap()
}

fn l13(src: &str) -> Result<String, String> {
    let s = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || elaboration_zoo_lsp::L13_namespace::run(&s, 0).map_err(|e| format!("{e:?}")))
        .unwrap()
        .join()
        .unwrap()
}

/// 两侧都接受时，`println` 输出应当相同——**但 `Nat` 的打印形态不同**（见文件头），
/// 所以这里做的是「逐行都命中预期形态」，而不是逐字节相等。
fn assert_output_shape(name: &str, src: &str, l07_expect: &str, l13_expect: &str) {
    let a = l07(src);
    let b = l13(src);
    match (&a, &b) {
        (Ok(x), Ok(y)) => {
            assert_eq!(x, l07_expect, "{name}: L07 输出不符合预期（实际 {x}）");
            assert_eq!(y, l13_expect, "{name}: L13 输出不符合预期（实际 {y}）");
        }
        (Err(x), Err(y)) => {
            // 都拒绝：文案跨层不保证一致，只钉住「都拒绝」
            let _ = (x, y);
        }
        _ => panic!("{name}: 判定不一致\n  L07: {a:?}\n  L13: {b:?}"),
    }
}

// ══ 一致子集：求值 / 归一化输出 ═══════════════════════════════════════════

const ARITH: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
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

#[test]
fn arithmetic_println_uses_each_layer_nat_form() {
    let src = format!(
        "{ARITH}\nprintln (nat_add (succ (succ zero)) (succ zero))\nprintln (nat_mul (succ (succ zero)) (succ (succ zero)))\n"
    );
    assert_output_shape(
        "arith",
        &src,
        "Nat::succ(Nat::succ(Nat::succ(Nat::zero)))\nNat::succ(Nat::succ(Nat::succ(Nat::succ(Nat::zero))))\n",
        "3\n4\n",
    );
}

const SUM_TYPE: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
}

def pred(n: Nat): Nat =
    match n {
        case zero => zero
        case succ(m) => m
    }

def double(n: Nat): Nat =
    match n {
        case zero => zero
        case succ(m) => succ (succ (double m))
    }
"#;

#[test]
fn stuck_match_display_uses_each_layer_nat_form() {
    // 具体值已归约到构造子链：两侧都应求值成功，只是打印形态不同。
    let src = format!("{SUM_TYPE}\nprintln (pred zero)\nprintln (double (succ zero))\n");
    assert_output_shape("stuck", &src, "Nat::zero\nNat::succ(Nat::succ(Nat::zero))\n", "0\n2\n");
}

// ══ 已知判定差：只钉住「当前哪一侧接受」═══════════════════════════════════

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

def mul_succ_left(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (nat_add (nat_mul n m) m) =
    match m {
        case zero => rfl
        case succ(k) =>
            let p1 = cong (nat_add (succ n)) (mul_succ_left n k);
            let p2 = add_succ_left n (nat_add (nat_mul n k) k);
            let p3 = symm (cong succ (add_assoc n (nat_mul n k) k));
            trans p1 (trans p2 p3)
    }
"#;

/// 判定差（2026-12-04 记录 L07 拒绝 / L13 接受）**已于 2026-12-08 关闭**。
///
/// 修法：`unify` 在常规转换（`spec = None`）下先按「同名全局 + 实参逐对相等」判等。
/// 现在两层都接受，本测试改为断言「两侧都接受」——这正是文件头预告的「修好的证明」。
#[test]
fn judgement_gap_is_closed() {
    let a = l07(MSL);
    let b = l13(MSL);
    assert!(a.is_ok(), "L07 现在应接受 mul_succ_left（2026-12-08 修复），实际：{a:?}");
    assert!(b.is_ok(), "L13 一直应接受 mul_succ_left，实际：{b:?}");
}
