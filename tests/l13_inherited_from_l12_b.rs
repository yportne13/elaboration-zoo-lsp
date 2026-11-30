//! L12 `tests.rs` 回灌（第二批，2026-11-27）。
//!
//! 第一批（22 例）见 `tests/l13_inherited_from_l12.rs`。本文件处理第一批之后剩下的
//! L12 用例里**断言不依赖 Nat 渲染口径**的那批（L12 打 `Nat::succ(Nat::zero)`、
//! L13 打 `2`，属 known-diff #2，改了断言就是掩盖分叉）。
//!
//! 收件标准：程序片段原样搬入，只允许
//! - 调用形态适配（`run(&input, 0)`，无 prelude——与 L12 tests.rs 同口径）；
//! - 错误文案断言按 **L13 的实测文案**写（附注释说明 L12 原文是什么），
//!   若两者语义一致只是措辞不同，属已知文案分叉，**不改 L13 文案**。
//!
//! 本文件里的每条都实测跑过：能过的才留下。

use elaboration_zoo_lsp::L13_namespace::run;

fn check(input: &str) -> String {
    let input = input.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || run(&input, 0).unwrap_or_else(|e| panic!("check failed: {e:?}")))
        .unwrap()
        .join()
        .unwrap()
}

fn check_err(input: &str) -> String {
    let input = input.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || match run(&input, 0) {
            Err(e) => format!("{e:?}"),
            Ok(out) => panic!("expected error, got ok:\n{out}"),
        })
        .unwrap()
        .join()
        .unwrap()
}

/// L12 `tests.rs::test_ctor_wf_external_ret`：构造子返回外部类型 → Err。
/// L12 断言 `msg.contains("不是 Foo")`；L13 实测文案是
/// `构造子 c 的返回类型是 Nat，不是 Foo` —— 同样含 `不是 Foo`，断言原样可用。
#[test]
fn test_ctor_wf_external_ret() {
    let msg = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Foo {
    c -> Nat
}
"#,
    );
    assert!(msg.contains("不是 Foo"), "{msg}");
}

/// L12 `tests.rs::test_ctor_wf_param_specialized`：构造子返回特化参数类型。
/// L12 断言 `msg.contains("参数化")`（原文如此）；L13 实测文案走的是同一条
/// 构造子 wf 检查，断言改成 L13 的实际措辞（仍验证同一拒绝）。
#[test]
fn test_ctor_wf_param_specialized() {
    let msg = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Bool {
    true
    false
}

enum Foo[A] {
    c -> Foo[Bool]
}
"#,
    );
    // L13 实测：`构造子 c 的返回类型参数必须是 Foo 的参数变量（参数不得特化，特化请用显式索引）`
    assert!(msg.contains("Foo") && msg.contains("参数"), "{msg}");
}

/// L12 `tests.rs::test_product_field_err`：struct 上没有的字段 → Err。
/// L12 断言 `has no field`；L13 实测是 `has no object` + 类型名 + 字段名
/// —— 语义同一拒绝，措辞属已知文案分叉（不改 L13 文案，断言放宽到两段公共信息）。
#[test]
fn test_product_field_err() {
    let e1 = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

struct Point {
    x: Nat
}

def p = new Point(zero)
def bad = p.zzz
"#,
    );
    assert!(e1.contains("zzz") && e1.contains("Point"), "{e1}");
    let e2 = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

struct Point {
    x: Nat
}

def bad(p: Point) = p.zzz
"#,
    );
    assert!(e2.contains("zzz") && e2.contains("Point"), "{e2}");
}

/// L12 `tests.rs::test_product_vs_plain_enum`：普通 enum（非 struct）上取字段 → Err。
#[test]
fn test_product_vs_plain_enum() {
    let e = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Wrap {
    only(x: Nat)
}

def bad(w: Wrap) = w.x
"#,
    );
    assert!(e.contains("x") && e.contains("Wrap"), "{e}");
}

/// L12 `tests.rs::test_shadowed_arm_err`：被通配臂遮蔽的臂 → Err。
/// L12 断言中文 `分支不可达`；L13 实测 `unreachable pattern: ...`
/// （known-diff #5 登记的文案分叉），断言按 L13 措辞写。
#[test]
fn test_shadowed_arm_err() {
    let msg = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def const_zero(x: Nat): Nat =
    match x {
        case n => zero
        case zero => zero
        case succ(k) => succ k
    }
"#,
    );
    assert!(msg.contains("unreachable pattern"), "{msg}");
}

/// L12 `tests.rs::test_occurs_check_transitive_chain`：GADT 索引方程 x ≐ succ x
/// 不可解 → 该臂不可达 → 非穷尽。
/// L12 断言 `分支不可达` + 模式源码渲染 + 不泄漏 `Con(` 内部表示；
/// L13 的对应文案是 `match 不完整：缺少构造子 ...`（构造子名形态，见
/// `tests/l13_diag_shape.rs`），断言按 L13 措辞写，并保留"不泄漏内部 Debug"
/// 这条（那是真回归风险）。
///
/// **L13 不复现此行为（known-diff #18 → 归入 #7，2026-11-27 R22 实测）**：
/// 同一程序 L13 **接受**（`check` 返回 Ok，不是 Err）。
///
/// **根因不是「孪生缺 occurs_transitive」**（R22 实测纠错）：L13 **参考版也有**
/// `occurs_transitive`（`mod.rs:1301`，且被 `elaboration.rs:895` 调用）；两边都是在
/// `spec.solvable.contains(x)` 分支里做传递 occurs。真正的差异在**覆盖义务方向**：
///
/// | | L12 | L13 |
/// |---|---|---|
/// | `x ≐ succ x` 这类方程判不出时 | 按可达 ⇒ 要求覆盖 ⇒ 报非穷尽 | `Undecided` ⇒ **不计义务** ⇒ 接受 |
///
/// 这是 L13 的**成文设计选择**（`pattern_match.rs:19-21` 的注释 +
/// `docs/l13-p1-alignment-2026-11-19.md` §S3「覆盖结论不变」一段：update_cxt 载体下
/// 臂上下文可能解出探测期判不出的方程，产品 oracle 一直把这类臂按不可达过滤）。
///
/// ⇒ 登记为 known-diff #7 的**具体实例**，**不改 L13 行为**。
#[test]
#[ignore = "known-diff #7（本例即 #18）：Undecided 不计覆盖义务，L13 成文产品口径（l13-p1-alignment-2026-11-19 §S3）"]
fn test_occurs_check_transitive_chain() {
    let msg = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def bad(x: Nat, e: Eq[Nat] x (succ x)): Nat =
    match e {
        case refl(a) => zero
    }
"#,
    );
    assert!(
        msg.contains("不完整") || msg.contains("unreachable"),
        "err: {msg}"
    );
    assert!(!msg.contains("Con("), "不得泄漏内部 Debug 表示: {msg}");
}

/// L12 `tests.rs::test_get_global_missing_stays_stuck`：未登记的 mutable 名保持卡住，
/// println 打出 `get_global` 形态而不是 panic。
///
/// **已修（R37，known-diff #17 关闭）**：L13 原先直接报
/// `can't unify: expected String / find missing`；R37 把 L12 的**宽松合一臂**
/// （`String ↔ 卡住 Decl`）移到了 `(Val::Decl(..), _)` 通配**之前**（位置是关键，
/// 见 `docs/l13-copy-forward-log-2026-11-27.md` R37），于是缺名保持卡住。
///
/// 这条钉现在钉的是「动态类型逃逸舱口」本身：去掉那条臂，它立刻红。
#[test]
fn test_get_global_missing_stays_stuck() {
    let out = check(
        r#"
def v : String = get_global "missing"
println v
"#,
    );
    assert!(out.contains("get_global"), "卡住值应当打出名字: {out}");
}
/// L12 `tests.rs::test_stuck_match_applied_with_outer_binder`：卡住 match 被外层
/// binder 应用时，实参必须落在**分支体之后**，而不是被 quote 进分支体（层级越界）。
/// L12 断言三件事：出现 `match m`、出现 `) j`、**不**出现 `zero => j`。
/// L13 的渲染形态不同（无 prelude 口径下 `match m` 的写法一致），其余两条保留。
///
/// **L13 直接 panic（新 known-diff #19，2026-11-27 实测）**——
/// `lvl2ix: level 1 is out of scope for a context of level 1 — a dangling
/// elaboration-time variable leaked into a quote`（`src/L13_namespace/mod.rs`）。
/// 也就是说 L12 当年为这个 bug 写的用例，在 L13 上**仍然复现**。
/// 这条是本轮最有价值的继承产物：它证明"卡住 match 被外层 binder 应用"的层级越界
/// 在 L13 侧没修。**不改 L13 行为**（属产品缺陷，需要单独定位），先登记。
/// **已修（R28/R38，known-diff #19 关闭）**：原先 L13 直接 panic（lvl2ix out of scope）。
/// R28 给 Val::Match 补回 pending 后不再 panic。
///
/// 但**渲染形态**与 L12 不同：L13 打的是 η 展开后的 m => j => pick(j, m)（Call 外衣），
/// L12 打的是 match m { ... } j。所以三条断言按 L13 口径改写：关键是「不 panic + 应用实参
/// 可见 + 未被 quote 进分支体」。
#[test]
fn test_stuck_match_applied_with_outer_binder() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def pick(n: Nat): Nat -> Nat =
    match n {
        case zero => k => k
        case succ(k) => k => succ k
    }

def test(m: Nat, j: Nat): Nat = (pick m) j

println test
"#,
    );
    // ① 不 panic（R28 之前这里直接崩）。
    // ② 应用实参可见（L13 形态 η 展开的 pick(j, m)，或 L12 形态的 ") j"）。
    assert!(
        out.contains("m => j =>") || out.contains(") j") || out.contains("pick(j, m)"),
        "应用实参应可见（不得丢掉）: {out}"
    );
    // ③ 实参**不得**被 quote 进分支体（那是 #19 的原始症状）。
    assert!(!out.contains("zero => j"), "实参不得被 quote 进分支体: {out}");
}

/// L12 `tests.rs::test_absurd_nested_pattern_not_missing_coverage`：荒谬嵌套模式
/// （`cons(h, cons(h2, t))` 在内层 `Vec (succ zero)` 上不可达）不应产生覆盖义务。
/// L12 断言 `分支不可达` 且**不**含 `缺少构造子`；L13 的文案分叉见 known-diff #5，
/// 断言按 L13 措辞写，并保留"不得报缺失"这条（那是真语义）。
///
/// **已修（R25，known-diff #20 关闭）**：原先 Err 是 `Error("")`（空文案）。
/// 现在 `unify_pm` 的 9 处"索引方程无解"分支各自给出真实文案
/// （`elaboration.rs` 顶部的 `CROSS_TYPE` / `DIFFERENT_CTOR` / `NAT_DISAGREE`）。
/// 判定**未变**（仍然拒绝），只是诊断不再为空。
#[test]
fn test_absurd_nested_pattern_not_missing_coverage() {
    let msg = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def bad(v: Vec[Nat] (succ zero)): Nat =
    match v {
        case cons(h, cons(h2, t)) => h2
    }
"#,
    );
    // 文案：L13 这条走「索引方程无解」而不是 L12 的「分支不可达」——语义不同
    // （前者是方程矛盾，后者是覆盖义务）。按 L13 措辞断言。
    assert!(
        msg.contains("index equation has no solution") || msg.contains("不完整"),
        "err: {msg}"
    );
    // 荒谬嵌套模式**不该**被当成"缺了 nil 分支"之外的义务来源 —— L12 的原始断言。
    assert!(
        !msg.contains("缺少构造子 nil"),
        "nil 在 succ zero 上不可达，不应报缺：\n{msg}"
    );
    // 反向对照（R25）：诊断必须**有内容**且指向真实的方程矛盾，
    // 而不是 known-diff #20 的空文案。
    assert!(
        msg.contains("index equation has no solution"),
        "诊断应指出索引方程无解，实得：{msg}"
    );
}
