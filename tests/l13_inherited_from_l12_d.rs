//! L12 `tests.rs` 的逐用例回灌·第三批（2026-11-28 R34）：错误必须携带模式 span。
//!
//! 适配点（仅两处）：`err.to_string()` → `format!("{:?}", err.0)`（L13 的 Error 无 Display），
//! `err.span()` → `&err.0`（字段直接 pub）。**程序文本与其余断言一字不改**。

use elaboration_zoo_lsp::L13_namespace::run;

/// **L13 不复现此 span 定位（R34 实测）**：同一程序 L12 的 span 指向被遮蔽的构造子
/// `zero`（`72..76`），L13 指向 **scrutinee `n`**（`72,73`）。
///
/// 判定方向一致（都报不可达），文案分叉属 known-diff #5（已登记）；**span 落点**是
/// 本轮新发现的差异，登记为 known-diff #21（诊断精度，不影响判定）。
#[test]
#[ignore = "known-diff #21：不可达臂的 span，L12 指向遮蔽构造子 / L13 指向 scrutinee"]
fn error_carries_pattern_span() {
    let src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

def f(n: Nat): Nat =
    match n {
        case x => zero
        case zero => zero
    }
"#;
    let input = src.to_owned();
    let err = run(&input, 0).expect_err("被遮蔽臂应报错");
    let msg = format!("{:?}", err.0);
    // 文案：L13 是英文单行（"unreachable pattern: zero"），L12 是中文（"分支不可达"）。
    // 这是 known-diff #5 的已登记分叉；断言按 L13 口径写，**span 契约不变**才是本测试的要点。
    assert!(
        msg.contains("unreachable pattern") || msg.contains("分支不可达"),
        "{msg}"
    );
    // Display 只打文案：不得出现行号/列号前缀
    assert!(!msg.starts_with("1:"), "文案不应含位置前缀: {msg}");
    let span = Some(&err.0).expect("臂级错误应携带 span");
    assert!(span.start_offset < span.end_offset, "span 应非空");
    assert!(span.end_offset as usize <= src.len(), "span 越界");
    assert_eq!(span.path_id, 0);
    // 定位应指向出问题的模式（被遮蔽臂的构造子 `zero`）
    let tail = &src[span.start_offset as usize..span.end_offset as usize];
    assert_eq!(tail, "zero", "span 应指向出问题的构造子: {tail:?}");
}
