//! 回归：examples/adder_proof.typort 的前缀（到 vec_adder_correct）必须被 L13a 接受。
//!
//! 背景（2026-12-10，docs/wip/l13a-msd-team/COMPARE-L13-vs-L13a-2026-12-10.md §19）：
//! vec_adder_correct 的 ret 语句要比较两个「只差一步 ι」的类型值——一侧是
//! Boolean::false，另一侧是 match false { case false => false; case true => true }。
//! 根因不是比较臂缺失，而是 **存根表（simpl_decl）把构造子函数也 stub 成了中性 Decl**：
//! succ/cons/nil 的值是 Val::Lam（λ字段 → SumCase），被 stub 后 match (succ k) {…} 在存根表下
//! **永远 ι-归约不了** ⇒ quote 读回成「卡在构造子上的 match」，且 quote 因而不是同余 ⇒
//! 读回判等失效。
//!
//! 修法：存根表**只 stub 可展开的递归定义**；规范形（Sum / SumCase / 字面量）与构造子函数
//! 一律保留。修复后 quote 恢复同余，读回成为健全判等规则（默认闸门从 EnvLen 改为 Always）。
//!
//! 这条测试在修复前**必红**（Err: can't unify (undecided: stuck-match comparison)）。
//! 用运行时切片而不是复制一份 fixture：示例改了，这里自动跟着改。

#![cfg(feature = "l13a")]

/// 取 examples/adder_proof.typort 的前 N 个**顶层声明**作为源码。
fn example_prefix(n: usize) -> String {
    let src = std::fs::read_to_string("examples/adder_proof.typort")
        .expect("读 examples/adder_proof.typort");
    let lines: Vec<&str> = src.lines().collect();
    let starts: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| {
            const HEADS: [&str; 14] = [
                "def", "theorem", "lemma", "enum", "struct", "impl", "trait", "macro_rules",
                "let", "#[", "package", "import", "instance", "abbrev",
            ];
            HEADS.iter().any(|h| l.starts_with(h))
        })
        .map(|(i, _)| i)
        .collect();
    assert!(starts.len() >= n + 1, "示例的顶层声明数不足 {n}+1 个");
    lines[..starts[n]].join("\n")
}

/// 前缀必须被 L13a 接受（vec_adder_correct 含那个「一步 ι」的判等）。
#[test]
fn l13a_accepts_adder_proof_prefix_through_vec_adder_correct() {
    let src = example_prefix(20);
    assert!(src.contains("vec_adder_correct"), "切片必须包含 vec_adder_correct");
    let report = elaboration_zoo_lsp::L13a_hybrid::check_with_prelude(&src, 0, false);
    assert!(
        report.error.is_none(),
        "前缀应被接受，实际：{:?}",
        report.error.map(|e| e.to_string())
    );
    assert_eq!(report.parse_errors.len(), 0, "不应有解析诊断");
    assert_eq!(report.decls_bridged, report.decls_parsed, "桥不应丢弃声明");
}

/// 更早的前缀（到 vec_add）一直是通过的——防止修复把它弄坏。
#[test]
fn l13a_accepts_adder_proof_prefix_before_vec_adder_correct() {
    let src = example_prefix(19);
    assert!(src.contains("vec_add"), "切片应包含 vec_add");
    let report = elaboration_zoo_lsp::L13a_hybrid::check_with_prelude(&src, 0, false);
    assert!(
        report.error.is_none(),
        "更早的前缀应仍被接受，实际：{:?}",
        report.error.map(|e| e.to_string())
    );
}
