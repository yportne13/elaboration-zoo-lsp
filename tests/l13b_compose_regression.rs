#![cfg(feature = "l13b")]
//! L13b 组合重写回归钉（2026-12-08）。
//!
//! 背景：`src/L13b_hybrid/mod.rs` 的 force 侧「分支刚选中→臂体又是卡住 match →
//! 组合一层」与 `unification.rs` 的 unify 侧「两侧各组合一层」两条临时重写
//! （2026-12-04/05 为 `mul_succ_left` 加的）在 2026-12-08 被实证为两个缺陷的源头：
//!
//! 1. **完备性**（force 侧）：它只作用在「刚选中构造子分支」的一侧，使同一个值在
//!    比较两侧的卡住 match 嵌套深度不同。`nat.typort` 的 `mul_distrib_left` 因此
//!    判不等（期望侧 `n * (a + succ k)` 被预组合一层，证明体侧没有），并级联
//!    `mul_assoc` / `pow_add`。
//! 2. **健全性**（unify 侧）：它用**内层** pending 重建组合结果，**外层 pending 被
//!    丢弃**；结构快路径只比内层 pending 的长度 ⇒ 只差外层 pending 的两个值被判相等。
//!    于是闭合假定理 `Eq (succ zero) (succ (succ zero))` 被接受。
//!
//! 修复：两条重写默认关闭（需要复现旧行为时 `L13A_FORCE_COMPOSE=on` /
//! `L13A_UNIFY_COMPOSE=1`），比较器回到「只递归、不改写值」的不变式。
//! 证据与消融矩阵见 `docs/wip/l13a-msd-team/FINAL.md`。

use elaboration_zoo_lsp::L13b_hybrid;

const OP: &str = include_str!("../src/prelude/core/op.typort");
const EQ: &str = include_str!("../src/prelude/core/eq.typort");
const NAT: &str = include_str!("../src/prelude/core/nat.typort");

/// 钉 1：只差外层 pending 的两个值不得被判相等（假定理必须被拒）。
///
/// `pick m` 对中性 `m` 是卡住 match；`pick m (succ zero)` 与
/// `pick m (succ (succ zero))` 只差卡住期累积的实参（pending）。若判等，
/// 把 `m := zero` 实例化即得闭合假定理 `Eq (succ zero) (succ (succ zero))`。
#[test]
fn stuck_match_pending_args_are_not_dropped() {
    let src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def rfl[A][a: A]: Eq a a = refl a

def inner(m: Nat): Nat =
    match m {
        case zero => zero
        case succ(j) => succ j
    }

def pick(m: Nat): Nat -> Nat =
    match (inner m) {
        case zero => k => k
        case succ(i) => k => succ k
    }

def t(m: Nat): Eq (pick m (succ zero)) (pick m (succ (succ zero))) =
    rfl

def bad(x: Nat): Eq (succ zero) (succ (succ zero)) =
    t zero
"#;
    let rep = L13b_hybrid::check(src, 0);
    assert!(
        rep.error.is_some(),
        "UNSOUND: closed false theorem `Eq (succ zero) (succ (succ zero))` was accepted"
    );
}

/// 钉 2：`mul_distrib_left` 的真实源码（nat.typort:141-152）必须在 mini-prelude 上通过。
/// mini-prelude = op + eq + nat 截到该 decl 之前（无 prelude 装载器、无 primop）。
#[test]
fn mul_distrib_left_checks_again() {
    let cut = NAT.find("/// Left distributivity").expect("nat.typort marker");
    let decl = r#"def mul_distrib_left(n: Nat, a: Nat, b: Nat): Eq (n * (a + b)) ((n * a) + (n * b)) =
    match b {
        case zero => rfl
        case succ(k) =>
            let x1 = n * a;
            let x2 = n * k;
            let p1 = cong (nat_add n) (mul_distrib_left n a k);
            let p2 = symm (add_assoc n x1 x2);
            let p3 = cong2 nat_add (add_comm n x1) rfl;
            let p4 = add_assoc x1 n x2;
            trans p1 (trans p2 (trans p3 p4))
    }"#;
    let src = format!("{OP}\n{EQ}\n{}\n{decl}\n", &NAT[..cut]);
    let rep = L13b_hybrid::check(&src, 0);
    assert!(
        rep.error.is_none(),
        "mul_distrib_left still fails: {:?}",
        rep.error.map(|e| e.0.chars().take(200).collect::<String>())
    );
}

/// 钉 3：完整 core prelude 装载后 nat.typort 不得再有失败 decl（45/45）。
#[test]
fn prelude_core_nat_is_green() {
    let mut infer = L13b_hybrid::Infer::new();
    let (_cxt, diags) = L13b_hybrid::prelude_cxt_diag(&mut infer, false)
        .expect("core prelude must load structurally");
    let nat_fails: Vec<String> = diags
        .iter()
        .filter(|d| d.error.is_some() && d.file == "nat")
        .map(|d| format!("#{} {}: {}", d.index, d.name, d.error.clone().unwrap_or_default()))
        .collect();
    assert!(nat_fails.is_empty(), "nat.typort regressions: {nat_fails:#?}");
}

/// 钉 4：用户程序经带 prelude 的入口使用 `mul_distrib_left` 必须通过。
#[test]
fn mul_distrib_left_usable_from_user_code() {
    let src = "def q(n: Nat, a: Nat, b: Nat): Eq (n * (a + b)) ((n * a) + (n * b)) =\n    mul_distrib_left n a b\n";
    let rep = L13b_hybrid::check_with_prelude(src, 0, false);
    assert!(
        rep.error.is_none(),
        "user code cannot use mul_distrib_left: {:?}",
        rep.error.map(|e| e.0.chars().take(200).collect::<String>())
    );
}
