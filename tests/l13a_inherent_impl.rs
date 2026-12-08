//! L13a 泛型 inherent impl 回归钉（2026-12-09）。
//!
//! 背景：`impl[T] L[T] { ... }` 在 L13a（L12 精化器）里脱糖成合成 trait
//! `$trait_name$L`，TraitDecl 的参数向量是 `[Self] ++ impl 参数`。旧实现给实例
//! 断言只填了 `[Self]`，而 `trait_wrap` 构造的目标是 `[recv] ++ 通配`（长度 =
//! out_param 非 out 位数），`try_resolve` 的实参个数相等检查直接拒绝 ⇒ 泛型接收者
//! 上的方法**静默不可见**（`l.one` 报 `` `l`: has no object `one` ``），prelude 的
//! `impl[T] List[T]` / `impl[T] Option[T]` / `impl[T] Either[A][B]` 整片失效。
//!
//! 修复：实例断言（以及合成实例值 / 返回类型）补上 impl 参数位，与 trait 声明对齐。
//! 见 `docs/wip/l13a-msd-team/FINAL.md` §9。

use elaboration_zoo_lsp::L13a_hybrid;

const PRE: &str = "enum Nat {\n    zero\n    succ(n: Nat)\n}\n\nenum L[T] {\n    lnil\n    lcons(hd: T, tl: L[T])\n}\n";

fn check(src: &str) -> Option<String> {
    L13a_hybrid::check(src, 0).error.map(|e| e.0)
}

#[test]
fn generic_inherent_impl_method_is_visible() {
    let src = format!("{PRE}impl[T] L[T] {{\n    def one: Nat = zero\n}}\n\ndef use1(l: L[Nat]): Nat = l.one\n");
    assert!(check(&src).is_none(), "generic inherent method lost: {:?}", check(&src));
}

#[test]
fn concrete_inherent_impl_still_works() {
    let src = format!("{PRE}impl L[Nat] {{\n    def one: Nat = zero\n}}\n\ndef use2(l: L[Nat]): Nat = l.one\n");
    assert!(check(&src).is_none(), "concrete inherent method regressed: {:?}", check(&src));
}

#[test]
fn sibling_method_via_this_works() {
    let src = format!("{PRE}impl[T] L[T] {{\n    def hd: Nat = zero\n    def two: Nat = this.hd\n}}\n\ndef use3(l: L[Nat]): Nat = l.two\n");
    assert!(check(&src).is_none(), "sibling dispatch regressed: {:?}", check(&src));
}

#[test]
fn method_with_plain_param_works() {
    let src = format!("{PRE}impl[T] L[T] {{\n    def m4(x: T): L[Nat] = lnil\n}}\n\ndef use4(l: L[Nat]): L[Nat] = l.m4 zero\n");
    assert!(check(&src).is_none(), "plain-param method regressed: {:?}", check(&src));
}

/// 已知未修（2026-12-09）：方法参数是**函数类型**（`f: T -> Nat`）时，
/// `trait_wrap` 合成的派发项在实参位置上报 `can't unify Nat == (x: ?..) -> ..`。
/// 这条钉记录现状（应当成功但失败），撤销条件是修好 Pi 形参派发后改成必须 Ok。
#[test]
#[ignore = "known gap 2026-12-09: trait_wrap dispatch for Pi-typed method params"]
fn method_with_function_param_should_work() {
    let src = format!("{PRE}impl[T] L[T] {{\n    def m2(f: Nat -> Nat): L[Nat] = lnil\n}}\n\ndef use5(l: L[Nat]): L[Nat] = l.m2 (fun x => x)\n");
    assert!(check(&src).is_none(), "Pi-param dispatch: {:?}", check(&src));
}
