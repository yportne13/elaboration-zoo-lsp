#![cfg(feature = "l13b")]
//! L13b inherent impl 回归钉（2026-12-09）。
//!
//! 背景：`impl[T] L[T] { ... }` 在 L13b（L12 精化器）里脱糖成合成 trait
//! `$trait_name$<类型拼写>`。两个历史缺陷（本轮修前半）：
//!
//! 1. **实例实参与 trait 参数不对齐**：TraitDecl 的参数向量是 `[Self] ++ impl 参数`，
//!    实例断言却只填了 `[Self]`；`trait_wrap` 的目标是 `[recv] ++ 通配`（长度 = out_param
//!    非 out 位数），`try_resolve` 的实参个数检查直接拒绝 ⇒ 泛型接收者上的方法**静默
//!    不可见**（`l.one` 报 `` `l`: has no object `one` ``）。
//! 2. **同名合成 trait**：同一类型可以有多个 `impl T { ... }` 块（bool.typort 两块、
//!    list.typort 三块），第二块建 TraitDecl 时报 `redefine` 并（先写表后建 enum）
//!    覆盖第一块的方法表。现按块序加 `#n` 后缀去重。
//!
//! 见 `docs/wip/l13a-msd-team/FINAL.md` §9。

use elaboration_zoo_lsp::L13b_hybrid;

const PRE: &str = "enum Nat {\n    zero\n    succ(n: Nat)\n}\n\nenum L[T] {\n    lnil\n    lcons(hd: T, tl: L[T])\n}\n";

fn check(src: &str) -> Option<String> {
    L13b_hybrid::check(src, 0).error.map(|e| e.0)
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
fn method_with_params_works() {
    // `x => x` 是本语言唯一的 lambda 语法（没有 `fun` 关键字）。
    let src = format!("{PRE}impl[T] L[T] {{\n    def m4(x: T): L[Nat] = lnil\n    def m5(f: Nat -> Nat): L[Nat] = lnil\n}}\n\ndef use4(l: L[Nat]): L[Nat] = l.m4 zero\n\ndef use5(l: L[Nat]): L[Nat] = l.m5 (x => x)\n");
    assert!(check(&src).is_none(), "parameterized method regressed: {:?}", check(&src));
}

#[test]
fn two_inherent_impl_blocks_both_visible() {
    // bool.typort 的形状：同一类型两个 `impl` 块。
    let src = format!("{PRE}impl[T] L[T] {{\n    def one: Nat = zero\n}}\n\nimpl[T] L[T] {{\n    def two: Nat = zero\n}}\n\ndef use6(l: L[Nat]): Nat = l.one\n\ndef use7(l: L[Nat]): Nat = l.two\n");
    assert!(check(&src).is_none(), "repeated inherent impl regressed: {:?}", check(&src));
}
/// 合成派发项的隐式位顺序：`$$`（实例）必须在 `$this` 之前，否则 `$m x` 之后类型
/// 仍停在 `Π($$: Trait)`，继续投影（`xs.rev.app`）会把接收者当函数类型 →
/// `has no object app`，prelude 的 list/vec/inherent 派发链整片失败。
#[test]
fn chained_projection_on_dispatched_method_works() {
    let body = r#"impl[T] L[T] {
    def app(that: L[T]): L[T] =
        match this {
            case lnil => that
            case lcons(x, xs) => lcons(x, xs.app that)
        }
    def rev: L[T] =
        match this {
            case lnil => lnil
            case lcons(x, xs) => xs.rev.app (lcons(x, lnil))
        }
}

def use8(l: L[Nat]): L[Nat] = l.rev
"#;
    let src = format!("{PRE}{body}");
    assert!(check(&src).is_none(), "chained dispatch regressed: {:?}", check(&src));
}
/// core prelude（op→nonempty，共 15 个文件）必须**零失败 decl**。
/// 2026-12-09 实测：38 → 35 → 31 → 18 → 0。
#[test]
fn core_prelude_loads_without_failed_decls() {
    let mut infer = L13b_hybrid::Infer::new();
    let (_cxt, diags) = L13b_hybrid::prelude_cxt_diag(&mut infer, false)
        .expect("core prelude must load structurally");
    let fails: Vec<String> = diags
        .iter()
        .filter(|d| d.error.is_some())
        .map(|d| format!("{} #{} {}: {}", d.file, d.index, d.name, d.error.clone().unwrap_or_default()))
        .collect();
    assert!(fails.is_empty(), "core prelude regressions: {fails:#?}");
}
