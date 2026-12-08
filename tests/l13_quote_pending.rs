//! L13 参考版 quote 的 `Val::Match` pending 实参回归钉（Q 队，2026-12-09）。
//!
//! 背景：commit 02dbbce9（R28）给 `Val::Match` 增加 `pending`（卡住期累积的
//! 应用实参）并改成值层应用，但没有同步 L13 参考版 quote 的 Match 臂：该臂
//! 全程不读 `pending`，只留了 `debug_assert!(pending.is_empty())`。
//! debug 构建 ⇒ panic（HEAD 唯一红测试）。release 构建 ⇒ assert 被编掉，
//! quote **静默丢弃实参**：`(match x { .. }) 1` 打印时丢掉 `1`。quote 同时是
//! unify 的回读入口，所以这不仅是显示问题，也是健全性隐患。
//!
//! 修复：`src/L13_namespace/mod.rs` 的 quote Match 臂把 pending 按应用序
//! fold 成 `Tm::App` 链（与 `src/L13a_hybrid/mod.rs` 的 Match 臂同构）。
//!
//! 本文件钉住「输出里**看得见**被应用的实参」——比旧测试只断言
//! `contains("match")` 更强：丢实参的旧实现照样打印 match，只是看不到实参，
//! 所以旧断言对 release 的静默丢失完全不敏感。

use elaboration_zoo_lsp::L13_namespace::run;

fn panic_message(p: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        (*s).to_owned()
    } else if let Some(s) = p.downcast_ref::<String>() {
        s.clone()
    } else {
        "<non-string panic payload>".to_owned()
    }
}

/// 所有引擎调用都包 `catch_unwind`：引擎在 LSP 里是常驻进程，panic 必须以
/// 失败断言（而不是测试进程中止）暴露出来。大栈线程沿用本仓既有口径。
fn try_run(input: &str) -> Result<String, String> {
    let src = input.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                run(&src, 0).map_err(|e| format!("{e:?}"))
            })) {
                Ok(result) => result,
                Err(p) => Err(format!("engine panicked: {}", panic_message(p))),
            }
        })
        .expect("spawn")
        .join()
        .unwrap_or_else(|p| Err(format!("test thread panicked: {}", panic_message(p))))
}

/// 取出 `match` 分支块结束（`})`）之后的应用尾：pending 实参必须出现在这里。
///
/// 旧实现（release 下 `debug_assert` 被编掉）quote 完 match 就停，尾巴是空串；
/// 因此这是对「静默丢弃实参」敏感的断言（而 `contains("1")` 会被 pretty
/// 打印的分支注记 `succ(1)` 误命中）。
fn application_tail(output: &str) -> Vec<&str> {
    output
        .rsplit("})")
        .next()
        .unwrap_or("")
        .split_whitespace()
        .collect()
}

const NAT: &str = "enum Nat {\n    zero\n    succ(x: Nat)\n}\n\n";

/// 原始回归（`legacy_tests.rs::test_stuck_match_application_does_not_panic`）的
/// 输入，断言加强为：输出含 `match` **且**含被应用的实参 `1`。
#[test]
fn stuck_match_application_prints_its_pending_arg() {
    let input = format!(
        "{NAT}def t(x: Nat): Nat =\n    (match x {{\n        case zero => y => y\n        case succ(n) => y => y\n    }}) 1\n\nprintln(t)\n"
    );
    let output = try_run(&input).expect("`(match x { .. }) 1` 的 quote 必须成功");
    println!("OUTPUT[stuck_match_application_prints_its_pending_arg]:\n{output}");
    assert!(output.contains("match"), "输出里应有卡住的 match，实得 {output:?}");
    let tail = application_tail(&output);
    assert_eq!(
        tail,
        vec!["1"],
        "施加在卡住 match 上的实参 `1` 必须被 quote 出来（旧实现 release 下静默丢失），实得 {output:?}"
    );
}

/// 变量实参（known-diff #19 形态）：pending 里的实参值自带调用方层级的自由
/// 变量，quote 必须在**调用方**的 `l` 下重建它，输出里应看到 `j`。
#[test]
fn stuck_match_application_with_variable_arg_quotes_without_dangling_level() {
    let input = format!(
        "{NAT}def pick(n: Nat): Nat -> Nat =\n    match n {{\n        case zero => k => k\n        case succ(k) => k => succ k\n    }}\n\ndef test(m: Nat, j: Nat): Nat = (pick m) j\n\nprintln(test)\n"
    );
    let output = try_run(&input).expect("变量实参的卡住 match 必须能 quote（L12 口径）");
    println!("OUTPUT[stuck_match_application_with_variable_arg_quotes_without_dangling_level]:\n{output}");
    assert!(output.contains("match"), "输出里应有卡住的 match，实得 {output:?}");
    assert_eq!(
        application_tail(&output),
        vec!["j"],
        "施加在卡住 match 上的变量实参 `j` 必须按调用方层级 quote 出来（known-diff #19 的形态），实得 {output:?}"
    );
}

/// 连续两次应用：pending = [7, 9]，折叠后应是 `(match ..) 7 9` 形状，
/// 两个实参都要在项里（顺序也由 `v_app` 的 push 序决定）。
#[test]
fn chained_pending_args_are_all_quoted() {
    let input = format!(
        "{NAT}def pick(n: Nat): Nat -> Nat -> Nat =\n    match n {{\n        case zero => a => b => a\n        case succ(k) => a => b => b\n    }}\n\ndef test(m: Nat): Nat = ((pick m) 7) 9\n\nprintln(test)\n"
    );
    let output = try_run(&input).expect("两层 pending 实参的卡住 match 必须能 quote");
    println!("OUTPUT[chained_pending_args_are_all_quoted]:\n{output}");
    assert!(output.contains("match"), "输出里应有卡住的 match，实得 {output:?}");
    assert_eq!(
        application_tail(&output),
        vec!["7", "9"],
        "pending 折叠必须按应用序产出 `7 9`（`v_app` 的 push 序），实得 {output:?}"
    );
}

/// 带分支体的真实计算：`pending` 为空时路径不变（哨兵），且 match 选中分支
/// 后实参仍在值层正确应用（`(pick 0) 5` 求值应为 5）。
#[test]
fn pending_fold_does_not_disturb_normal_evaluation() {
    let input = format!(
        "{NAT}def pick(n: Nat): Nat -> Nat =\n    match n {{\n        case zero => k => k\n        case succ(k) => k => succ k\n    }}\n\nprintln((pick zero) 5)\n"
    );
    let output = try_run(&input).expect("非卡住路径必须仍然成功");
    println!("OUTPUT[pending_fold_does_not_disturb_normal_evaluation]:\n{output}");
    assert_eq!(
        output.trim(),
        "5",
        "选中分支后的值层应用应得 5（pending 为空时路径不变），实得 {output:?}"
    );
}