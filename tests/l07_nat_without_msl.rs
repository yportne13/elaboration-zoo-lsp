//! L07 上「**不依赖 mul_succ_left** 能否装起 nat 的其余部分」的验证（2026-12-05）。
//!
//! 动机：上一轮确认 `mul_succ_left` 短期修不好。若把它从 prelude 里拿掉，
//! 其余 34 个文件能不能起来？这决定「绕过」是不是一条可行路线。
//!
//! 本文件只验证：**除 mul_succ_left 外，nat.typort 本体在 L07 上全绿**。
//! （mul_comm 引用 mul_succ_left，所以它也必然连带失败——这一点单独钉住。）

const NAT_BASE: &str = r#"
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

// ── nat.typort 里 mul_succ_left 之前的全部引理 ──
def add_zero_right(a: Nat): Eq (nat_add a zero) a =
    rfl

def add_zero_left(a: Nat): Eq (nat_add zero a) a =
    match a {
        case zero => refl zero
        case succ(t) => cong_succ (add_zero_left t)
    }

def add_succ_right(n: Nat, m: Nat): Eq (nat_add n (succ m)) (succ (nat_add n m)) =
    rfl

def add_succ_left(n: Nat, m: Nat): Eq (nat_add (succ n) m) (succ (nat_add n m)) =
    match m {
        case zero => refl[Nat] (succ n)
        case succ(k) => cong_succ (add_succ_left n k)
    }

def add_comm(n: Nat, m: Nat): Eq (nat_add n m) (nat_add m n) =
    match m {
        case zero => symm (add_zero_left n)
        case succ(k) => trans (cong_succ (add_comm n k)) (symm (add_succ_left k n))
    }

def add_assoc(n: Nat, m: Nat, k: Nat): Eq (nat_add (nat_add n m) k) (nat_add n (nat_add m k)) =
    match k {
        case zero => rfl
        case succ(l) => cong_succ (add_assoc n m l)
    }

def mul_zero_right(a: Nat): Eq (nat_mul a zero) zero =
    rfl

def mul_zero_left(a: Nat): Eq (nat_mul zero a) zero =
    match a {
        case zero => rfl
        case succ(k) => trans (cong (nat_add zero) (mul_zero_left k)) (add_zero_left zero)
    }

def mul_succ_right(n: Nat, m: Nat): Eq (nat_mul n (succ m)) (nat_add n (nat_mul n m)) =
    rfl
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

/// 除 `mul_succ_left` 之外，nat.typort 里的引理在 L07 上**全部通过**。
/// 这是「把该定理从 prelude 摘除」这条路可行的直接证据。
#[test]
fn nat_without_mul_succ_left_is_green_on_l07() {
    check(NAT_BASE).unwrap_or_else(|e| panic!("nat（去掉 mul_succ_left）应全绿：{e}"));
}

/// 对照（2026-12-08 更新）：`mul_succ_left` 加回来后**现在也能通过**
/// （L07 已修复：常规转换先按「同名 + 实参」判等）。原测试断言「加回立刻变红」，
/// 那是修复前的基线；修复后这条对照的意义变为「prelude 全部引理在 L07 上全绿」。
#[test]
fn adding_mul_succ_left_back_is_now_green() {
    let src = format!(
        "{NAT_BASE}\ndef mul_succ_left(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (nat_add (nat_mul n m) m) =\n    match m {{\n        case zero => rfl\n        case succ(k) => trans (cong (nat_add (succ n)) (mul_succ_left n k)) (trans (add_succ_left n (nat_add (nat_mul n k) k)) (symm (cong succ (add_assoc n (nat_mul n k) k))))\n    }}\n"
    );
    check(&src).unwrap_or_else(|e| panic!("加回 mul_succ_left 后也应变绿（2026-12-08 修复）：{e}"));
}

/// `mul_comm` 依赖 `mul_succ_left`（`symm (mul_succ_left k n)`），
/// 所以摘除必须同时处理它——这条钉住依赖，防止「只删一条就能绕过」的误判。
#[test]
fn mul_comm_depends_on_mul_succ_left() {
    let src = format!(
        "{NAT_BASE}\ndef mul_comm(n: Nat, m: Nat): Eq (nat_mul n m) (nat_mul m n) =\n    match m {{\n        case zero => symm (mul_zero_left n)\n        case succ(k) => trans (add_comm n (nat_mul n k)) (symm (cong2 nat_add (mul_comm k n) rfl))\n    }}\n"
    );
    let e = check(&src).unwrap_err();
    assert!(
        e.contains("mul_succ_left") || e.contains("cong2"),
        "mul_comm 应因依赖而失败，实际：{e}"
    );
}
