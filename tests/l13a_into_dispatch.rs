#![cfg(feature = "l13a")]
//! 期望类型定向派的回归钉（2026-12-09）。
//!
//! 背景：`x.into : T` 这类「out 参数由期望类型决定」的投影，`trait_wrap` 过去只在
//! infer 模式下派发——兜底实例 `impl[U] Into[U] for U` 先命中，把 out 解成 Self，
//! 于是 `hdl-misc-io.decoderValueUInt` 的 `priorityMux(...).into : UInt[vw]` 失败。
//! 现在 `check` 把期望类型作为提示传给 `trait_wrap`：合成项断言的 out 位、返回类型
//! 与方法参数都钉成期望项，实例也按 out 值过滤；无合格实例时退回原路径。

use elaboration_zoo_lsp::L13a_hybrid;

fn run(src: &str) -> Result<(), String> {
    match L13a_hybrid::check_with_prelude(src, 0, false).error {
        None => Ok(()),
        Some(e) => Err(e.0),
    }
}

const PRE: &str = "struct Q[T: Type 0] {\n    v: T\n}\n\nimpl[T: Type 0] Into[Option[T]] for Q[T] {\n    def into: Option[T] = None\n}\n\n";

/// 具体实例的 out 位（`Option[T]`）与期望一致 ⇒ 选中它，而不是兜底（Self）。
#[test]
fn expected_type_selects_specific_into_instance() {
    let src = format!("{PRE}def u(a: Q[Nat]): Option[Nat] =\n    a.into\n");
    assert!(run(&src).is_ok(), "{:?}", run(&src));
}

/// 接收者是应用表达式（`Q.mk(a)`）时同样按期望选实例。
#[test]
fn expected_type_selects_specific_into_instance_on_applied_receiver() {
    let src = format!("{PRE}def u(a: Nat): Option[Nat] =\n    (Q.mk(a)).into\n");
    assert!(run(&src).is_ok(), "{:?}", run(&src));
}

/// 期望类型 = 接收者类型时，**兜底实例**仍然是正确选择（不能被过滤掉）。
#[test]
fn blanket_into_still_selected_when_expected_is_self() {
    let src = format!("{PRE}def u(a: Nat): Nat =\n    a.into\n");
    assert!(run(&src).is_ok(), "{:?}", run(&src));
}

/// **健全性**：`Nat` 没有 `Into[Option[Nat]]` 实例，必须明确报错；
/// 不能拿兜底把结果当成 `Nat` 再硬凑（那正是修复前的错误行为）。
#[test]
fn into_without_matching_instance_is_rejected() {
    let src = format!("{PRE}def u(a: Nat): Option[Nat] =\n    a.into\n");
    assert!(run(&src).is_err(), "expected an error, got Ok");
}
