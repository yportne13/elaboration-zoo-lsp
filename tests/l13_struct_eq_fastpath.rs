//! L13 structural fast-path pins (2026-11-24).
//!
//! L13 never had L07/L12's `struct_eq` module, so `unify`'s `(Match, Match)` arm
//! could only re-evaluate branch bodies, burning the 64-comparison budget and
//! reporting `can't unify`. This round ports it back against L13's value
//! representation and tries it before the slow path. These pins lock it in.

use elaboration_zoo_lsp::L13_namespace::run_with_prelude as run;

/// 同一递归函数的卡住 match 在方程两侧各展开一份：没有结构快路径时，慢路径
/// 会把分支体再展开一层卡住 match、层级递增永不收敛，最终烧穿 64 次预算。
#[test]
fn stuck_match_self_comparison_resolves() {
    let src = concat!(
        "def twice(n: Nat): Nat =\n",
        "    match n {\n",
        "        case zero => zero\n",
        "        case succ(k) => succ (succ (twice k))\n",
        "    }\n",
        "def needsEq[T](p: Eq (twice zero) (twice zero)): Nat = zero\n",
        "println (needsEq (refl (twice zero)))\n");
    match run(src) {
        Ok(out) => assert!(!out.is_empty(), "expected output, got empty"),
        Err(e) => panic!("the structural fast path should accept this equation, got: {}", e.0.data),
    }
}

#[test]
fn structural_equality_accepts_equal_and_rejects_unequal() {
    let ok = concat!(
        "def a : Nat = succ zero\n",
        "def b : Nat = succ zero\n",
        "def needsEq(p: Eq a b): Nat = zero\n",
        "println (needsEq (refl a))\n");
    run(ok).expect("equal values must unify");

    let bad = concat!(
        "def a : Nat = succ zero\n",
        "def b : Nat = zero\n",
        "def needsEq(p: Eq a b): Nat = zero\n",
        "println (needsEq (refl a))\n");
    assert!(run(bad).is_err(), "unequal values must NOT unify through the fast path");
}
/// `XCell::Call` 臂的结构相等（L13 增量，R2 新增的三条臂之一）：
/// 内联调用值 `Call(name, args, body)` 出现在"函数体是卡住 match 的 def"上。
/// 两侧各展开一份同名同参的 Call 时，必须**结构判等**而不是走慢路径烧预算。
///
/// 形态说明：`def f(n: Nat): Nat = match n { ... }` 的注册值在 `n` 未具体时是卡住
/// match；被 `f (twice zero)` 这样带实参调用后，eval 会把体求值结果卡 Match 的情况
/// 包成 `XCell::Call { name, args, body }`（`eval.rs` 的 CallAsm 臂）。
#[test]
fn call_shaped_values_compare_structurally() {
    let src = concat!(
        "def twice(n: Nat): Nat =\n",
        "    match n {\n",
        "        case zero => zero\n",
        "        case succ(k) => succ (succ (twice k))\n",
        "    }\n",
        // 同一个函数在方程两侧各调用一次，实参是同一个卡住值 ⇒ 两侧的 Call 外壳同形。
        "def needsEq[T](p: Eq (twice zero) (twice zero)): Nat = zero\n",
        "println (needsEq (refl (twice zero)))\n");
    match run(src) {
        Ok(out) => assert!(!out.is_empty(), "expected output, got empty"),
        Err(e) => panic!("Call-shaped values must compare structurally, got: {}", e.0.data),
    }
}
