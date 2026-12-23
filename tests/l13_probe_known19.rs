#![cfg(feature = "l13-ref")]
// L13 Reference 已封印（2026-12-23）：本套件针对参考引擎/参考版 parity，默认不编译。
//! known-diff #19 的二分钉（2026-11-27，R7）。
//!
//! 定位报告见 [l13-known19-dangling-level-investigation.md](../docs/l13-known19-dangling-level-investigation.md)。
//!
//! 结论：触发条件是 **卡住 match（来自参数化 def）被外层以「变量」实参完全应用**。
//! 部分应用、常量实参都不炸。根因是 L13 的 `Val::Match` 无 `pending` 字段（L12 有），
//! 应用走项层 splice，实参自由变量被引到分支体上下文 → quote 时越界 → `lvl2ix` panic。
//!
//! 本文件的用途：**一旦有人把 pending 机制补回来，这些 `#[ignore]` 就可以翻绿**
//! —— 它们是"修复完成"的探测器，不是"已知失败"的垃圾桶。

use elaboration_zoo_lsp::L13_namespace::run;

fn try_run(input: &str) -> Result<String, String> {
    let s = input.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || run(&s, 0).map_err(|e| format!("{e:?}")))
        .unwrap()
        .join()
        .unwrap()
}

const H: &str = "enum Nat {\n    zero\n    succ(x: Nat)\n}\n\n";

fn pick_def() -> String {
    format!(
        "{H}def pick(n: Nat): Nat -> Nat =\n    match n {{\n        case zero => k => k\n        case succ(k) => k => succ k\n    }}\n\n"
    )
}

/// A｜部分应用 ✓ 现状 = Ok（这条**现在就该绿**，用来证明代码路径本身没问题）。
#[test]
fn a_partial_application_is_ok() {
    let r = try_run(&(pick_def() + "def test(m: Nat): Nat -> Nat = pick m\n"));
    assert!(r.is_ok(), "部分应用应当成功，实得 {r:?}");
}

/// F｜常量实参完全应用 ✓ 现状 = Ok（同上，证明"完全应用"本身不必然炸）。
#[test]
fn f_constant_arg_application_is_ok() {
    let r = try_run(&(pick_def() + "def test(m: Nat): Nat = (pick m) zero\n"));
    assert!(r.is_ok(), "常量实参应当成功，实得 {r:?}");
}

/// C｜**变量实参**完全应用 —— 这是 #19 的 bug 本体；R28 补回 `pending` 后**必须成功**。
#[test]
// R28：pending 已补回 —— 这条从「已知会炸」变成「必须不炸」的回归钉。
fn c_var_arg_application_succeeds() {
    let r = try_run(&(pick_def() + "def test(m: Nat, j: Nat): Nat = (pick m) j\n"));
    assert!(r.is_ok(), "变量实参完全应用应当成功（L12 口径），实得 {r:?}");
}

/// E｜分支体不使用 binder —— 证明与「k 是否被用」无关，只与 splice 有关；R28 后必须成功。
#[test]
// R28：同上，回归钉。
fn e_body_ignores_binder_still_succeeds() {
    let src = format!(
        "{H}def pick(n: Nat): Nat -> Nat =\n    match n {{\n        case zero => k => zero\n        case succ(k) => k => succ k\n    }}\n\ndef test(m: Nat, j: Nat): Nat = (pick m) j\n"
    );
    let r = try_run(&src);
    assert!(r.is_ok(), "应当成功（L12 口径），实得 {r:?}");
}

/// G｜三层应用 —— R28 后必须成功。
#[test]
// R28：同上，回归钉。
fn g_chained_application_succeeds() {
    let src = format!(
        "{H}def pick(n: Nat): Nat -> Nat -> Nat =\n    match n {{\n        case zero => k => j2 => k\n        case succ(k) => k => j2 => j2\n    }}\n\ndef test(m: Nat, j: Nat, h: Nat): Nat = ((pick m) j) h\n"
    );
    let r = try_run(&src);
    assert!(r.is_ok(), "应当成功（L12 口径），实得 {r:?}");
}

// ---------------------------------------------------------------------------
// R23：可达性钉 —— #19 会不会打到 **LSP 路径**
// ---------------------------------------------------------------------------

/// **已转绿（R24）**：`lvl2ix` 的越界改为抛出类型化 payload
/// `eval_budget::DanglingLevel`（而非裸 panic），LSP 的三处边界识别它并落一条
/// ERROR 诊断、跳过该文件剩余 decl——**语义不变（文件仍然被拒），但服务不死**。
///
/// 这条钉的作用从此是**回归护栏**：任何人把 `lvl2ix` 改回裸 panic，它会立刻变红。
///
/// 注意：这只是**降级护栏**。根因（`Val::Match` 缺 `pending`）仍在，
/// 正路修法见 [l13-known19-lsp-reachability-2026-11-27.md](../docs/l13-known19-lsp-reachability-2026-11-27.md)。
#[test]
fn lsp_process_file_does_not_panic_on_known_diff_19_shape() {
    use elaboration_zoo_lsp::client::ClientLike;
    use elaboration_zoo_lsp::{Backend, Engine};
    use lsp_types::{Diagnostic, MessageType, Url};
    use std::sync::{Arc, Mutex};

    #[derive(Default)]
    struct C {
        d: Mutex<Vec<(Url, Vec<Diagnostic>)>>,
    }
    impl ClientLike for C {
        fn publish_diagnostics(&self, uri: Url, d: Vec<Diagnostic>, _v: Option<i32>) {
            self.d.lock().unwrap().push((uri, d));
        }
        fn log_message(&self, _t: MessageType, _m: String) {}
        fn show_message(&self, _t: MessageType, _m: String) {}
    }

    let src = format!(
        "{}def pick(n: Nat): Nat -> Nat =\n    match n {{\n        case zero => k => k\n        case succ(k) => k => succ k\n    }}\n\ndef test(m: Nat, j: Nat): Nat = (pick m) j\n",
        H
    );
    let uri = Url::parse("file:///probe_19_lsp.typort").unwrap();
    let b: Arc<Backend<C>> = Backend::new_with_engine(C::default(), Engine::Reference);
    b.load_prelude_skip_hdl();
    // 不 panic 即通过；同时断言我们拿到了一条针对该文件的 ERROR 诊断
    // （而不是"静默吞掉"——那会是另一种坏）。
    b.process_file(&uri, &src, Some(1));
    let diags = b.client.d.lock().unwrap().clone();
    let (_, file_diags) = diags
        .iter()
        .find(|(u, _)| u == &uri)
        .expect("应当为该文件 publish 诊断");
    assert!(
        file_diags
            .iter()
            .any(|d| d.severity == Some(lsp_types::DiagnosticSeverity::ERROR)),
        "应当至少有一条 ERROR 诊断（降级而非静默接受），实得: {:?}",
        file_diags
    );
}

// ---------------------------------------------------------------------------
// R29：**孪生引擎**上的 #19 形态（参考版已修，孪生尚未）
// ---------------------------------------------------------------------------

/// **实测结论（R29）：孪生从未有这个 bug。** 参考版 R28 补 `Val::Match` 的 `pending`；
/// 孪生的 `XCell::Match { scrutinee, env, cases }` 没有 pending 字段，但它的 `v_app`
/// 路径**不 splice**（走 `Call` 外衣 + 重求值），所以同一形态在孪生上**不炸**。
///
/// ⇒ known-diff #19 是**参考版独有**的缺陷，不是两版共有。这条钉从此是孪生侧的
/// 回归护栏：谁把孪生也改成 splice 式，它立刻红。
#[test]
fn twin_does_not_panic_on_known_diff_19_shape() {
    use elaboration_zoo_lsp::client::ClientLike;
    use elaboration_zoo_lsp::{Backend, Engine};
    use lsp_types::{Diagnostic, MessageType, Url};
    use std::sync::{Arc, Mutex};

    #[derive(Default)]
    struct C {
        d: Mutex<Vec<(Url, Vec<Diagnostic>)>>,
    }
    impl ClientLike for C {
        fn publish_diagnostics(&self, uri: Url, d: Vec<Diagnostic>, _v: Option<i32>) {
            self.d.lock().unwrap().push((uri, d));
        }
        fn log_message(&self, _t: MessageType, _m: String) {}
        fn show_message(&self, _t: MessageType, _m: String) {}
    }

    let src = format!(
        "{}def pick(n: Nat): Nat -> Nat =\n    match n {{\n        case zero => k => k\n        case succ(k) => k => succ k\n    }}\n\ndef test(m: Nat, j: Nat): Nat = (pick m) j\n",
        H
    );
    let uri = Url::parse("file:///probe_19_twin.typort").unwrap();
    let b: Arc<Backend<C>> = Backend::new_with_engine(C::default(), Engine::Twin);
    b.load_prelude_skip_hdl();
    b.process_file(&uri, &src, Some(1));
}