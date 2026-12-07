//! 2026-12-07 L07 设计评审（docs/review-l07-design-2026-12-07）遗留的探针场景存档。
//!
//! ## 本文件的状态
//!
//! 这是评审期的临时探针 `tests/tmp_probe_decl.rs` 的原文，**没有进入任何一次 commit 的
//! 内容**（以 `git add -N` 登记后，路径连同源码留在提交意图记录里，内容本身在后续
//! commit 中被删除）。之所以留档：四个场景里有三个至今**没有**对应的回归钉。
//!
//! ## 四个场景（跑法见文件末尾 `#[test]`）
//!
//! 1. `stuck_vs_stuck`：卡住 match vs 卡住 match —— 已知 Undecided（已有对应钉：
//!    `tests/stuck_match_eq_l07.rs`）。
//! 2. `decl_vs_ctor`：Decl 卡住 vs 构造子 —— 期望 Undecided，**不得**报 Absurd。
//! 3. `decl_vs_same_decl`：Decl 卡住 vs 同名 Decl —— 自反性，期望同 spine 后 Undecided 或 Ok。
//! 4. `true_absurd`：真矛盾 —— 必须仍是 Absurd（安全阀，修复不得让 2/3 翻绿时顺手弄坏它）。
//!
//! ## 为什么删而不是钉
//!
//! 2/3 的期望值在本轮评审里是**推断**（FINAL §0.3「参考版在已验证范围内没有已证实的 S1」），
//! 没有经过白盒复核；把它们写成断言会把「未证」伪装成「已证」。等哪个场景被决定要修复时，
//! 先从这里取源码，按 `tests/stuck_match_eq_l07.rs` 的三档口径（对照 / 修复目标 / 安全阀）
//! 正式钉住，再删本文件。

#![allow(unused)]
use elaboration_zoo_lsp::L07_sum_type;

fn l07(src: &str) -> Result<(), String> {
    let s = src.to_owned();
    std::thread::Builder::new().stack_size(64*1024*1024)
        .spawn(move || L07_sum_type::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")))
        .unwrap().join().unwrap()
}

const HDR: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
}
enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}
"#;

fn p(n: &str, src: &str) { println!("{n:34} = {:?}", l07(src).map(|_| ())); }

#[test]
fn probe_decl_grading() {
    // 1) 卡住 match vs 卡住 match（已知 Undecided）
    p("stuck_vs_stuck", &format!("{HDR}
def add(x: Nat, y: Nat): Nat =
    match x {{
        case zero => y
        case succ(n) => succ (add n y)
    }}
def f(x: Nat, y: Nat, e: Eq[Nat] (add x zero) (add y zero)): Nat =
    match e {{
        case refl(a) => a
    }}
"));
    // 2) Decl 卡住 vs 构造子（应 Undecided，不是 Absurd）
    //    add zero zero 会归约；用一个在变量上卡住的 def
    p("decl_vs_ctor", &format!("{HDR}
def add(x: Nat, y: Nat): Nat =
    match x {{
        case zero => y
        case succ(n) => succ (add n y)
    }}
def f(x: Nat, e: Eq[Nat] (add x zero) zero): Nat =
    match e {{
        case refl(a) => a
    }}
"));
    // 3) Decl 卡住 vs Decl 同名（应比 spine 后 Undecided 或 Ok）
    p("decl_vs_same_decl", &format!("{HDR}
def g(x: Nat): Nat = x
def f(x: Nat, e: Eq[Nat] (g x) (g x)): Nat =
    match e {{
        case refl(a) => a
    }}
"));
    // 4) 真矛盾仍要 Absurd
    p("true_absurd", &format!("{HDR}
def f(e: Eq[Nat] zero (succ zero)): Nat =
    match e {{
        case refl(a) => zero
    }}
"));
}
