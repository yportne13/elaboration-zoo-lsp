#![cfg(feature = "l13-ref")]
// L13 Reference 已封印（2026-12-23）：本套件针对参考引擎/参考版 parity，默认不编译。
#![cfg(feature = "l13-twin")]
// Twin-engine LSP wiring tests (stage 3a/4 of docs/lsp-twin-wiring-2026-09.md).
//
// The `Engine::Twin` path replays the prelude + a file through the bump
// elaborator (`run_decls_with_prelude`) and serves hover / goto / completion /
// inlay from the resulting owned snapshot.  These tests drive the real
// `Backend` surface (load_prelude -> process_file -> hover_at / completion_at)
// and check the twin results against the reference engine on the same source.

use std::sync::{Arc, Mutex};

use elaboration_zoo_lsp::client::ClientLike;
use elaboration_zoo_lsp::{Backend, Engine};
use lsp_types::{CompletionParams, CompletionResponse, MessageType, PartialResultParams, Position, TextDocumentIdentifier, TextDocumentPositionParams, Url, WorkDoneProgressParams};

#[derive(Default)]
struct CapturingClient {
    diagnostics: Mutex<Vec<(Url, Vec<lsp_types::Diagnostic>, Option<i32>)>>,
    logs: Mutex<Vec<String>>,
}

impl ClientLike for CapturingClient {
    fn publish_diagnostics(&self, uri: Url, diagnostics: Vec<lsp_types::Diagnostic>, version: Option<i32>) {
        self.diagnostics.lock().unwrap().push((uri, diagnostics, version));
    }
    fn show_message(&self, _typ: MessageType, _message: String) {}
    fn log_message(&self, _typ: MessageType, message: String) {
        self.logs.lock().unwrap().push(message);
    }
}

fn backend(engine: Engine) -> Arc<Backend<CapturingClient>> {
    let b = Backend::new_with_engine(CapturingClient::default(), engine);
    b.load_prelude_skip_hdl();
    b
}

/// Backend with the FULL HDL prelude (for the HDL corpus tests).
fn backend_hdl(engine: Engine) -> Arc<Backend<CapturingClient>> {
    let b = Backend::new_with_engine(CapturingClient::default(), engine);
    b.load_prelude();
    b
}

fn errors(b: &Arc<Backend<CapturingClient>>, uri: &Url) -> Vec<String> {
    b.client.diagnostics.lock().unwrap().iter()
        .filter(|(u, _, _)| u == uri)
        .flat_map(|(_, d, _)| d.iter())
        .filter(|d| d.severity == Some(lsp_types::DiagnosticSeverity::ERROR))
        .map(|d| d.message.clone())
        .collect()
}

/// Every `window/logMessage` line the backend emitted (fallback reasons land here).
fn logs(b: &Arc<Backend<CapturingClient>>) -> Vec<String> {
    b.client.logs.lock().unwrap().clone()
}

/// task-29（第 3 轮）：**卡住 prim 应用里「prim 从不检查的那个实参」中的 redex
/// 必须被 quote 归一化**——`nat_add`/`nat_mul` 只看第 2 个实参，第 1 个实参在
/// 第 2 个是裸 rigid 变量时永不被 force，孪生侧若走「连续右链快路径」会把
/// `(a + 0)`/`(a * 1)` 原样留在范式里（曾致 `NF-DIVERGE 7/12`、`413/222`，
/// 以及失败证明里 `expected:` 两版渲染不同）。这里断言两版对这批源文件的
/// **用户可见错误文本逐字节一致**（数值 nf parity 钉在 lib 内：
/// `L13_namespace::bump_spine_iter::quote::task29_unchecked_redex_parity`）。
#[test]
fn twin_matches_reference_on_unchecked_stuck_argument_redex() {
    let cases = [
        // redex 落在 prim 从不检查的第 1 实参
        "def z_f(a: Nat, x: Nat): Nat = (a + 0) + x",
        "def z_f(a: Nat, x: Nat): Nat = (a * 1) + x",
        "def z_f(a: Nat, x: Nat): Nat = (a * 100) + x",
        // 失败证明：`expected:` 渲染里含该 redex（verifier s07/s08 形状）
        "def z_eq(a: Nat, x: Nat): Eq (a * 1 + x) (a + a + x) = rfl",
        "def z_eq(a: Nat, x: Nat): Eq (a + 0 + x) (a + a + x) = rfl",
        // 控制组：redex 落在被检查的第 2 实参（本就一致）
        "def z_f(a: Nat, x: Nat): Nat = x + (a + 0)",
    ];
    for (i, src) in cases.iter().enumerate() {
        let uri = Url::parse(&format!("file:///twin_redex_{i}.typort")).unwrap();
        let tb = backend(Engine::Twin);
        tb.process_file(&uri, src, Some(1));
        let rb = backend(Engine::Reference);
        rb.process_file(&uri, src, Some(1));
        assert_eq!(
            errors(&tb, &uri),
            errors(&rb, &uri),
            "diagnostics diverged on {src:?}"
        );
    }
}

fn hover_text(b: &Arc<Backend<CapturingClient>>, uri: &Url, offset: usize) -> Option<String> {
    b.hover_at(uri, Position::new(0, offset as u32)).map(|h| match h.contents {
        lsp_types::HoverContents::Markup(m) => m.value,
        lsp_types::HoverContents::Scalar(_) => panic!("scalar hover"),
        lsp_types::HoverContents::Array(_) => panic!("array hover"),
        _ => panic!("unknown hover"),
    })
}

/// Hovering a tuple element resolves through the twin snapshot to the
/// element's own type, same as the reference engine.
#[test]
fn twin_hover_matches_reference_on_tuple_element() {
    let uri = Url::parse("file:///twin_tup.typort").unwrap();
    let src = "def foo(a: Nat, b: Boolean): Tuple2[Nat, Boolean] = (a, b)";
    let base = src.rfind("(a, b)").unwrap();

    let rb = backend(Engine::Reference);
    rb.process_file(&uri, src, Some(1));
    assert!(errors(&rb, &uri).is_empty(), "reference tyck errors: {:?}", errors(&rb, &uri));

    let tb = backend(Engine::Twin);
    tb.process_file(&uri, src, Some(1));
    // Twin diagnostics still come from the reference engine, so the source
    // must be error-free for both.
    assert!(errors(&tb, &uri).is_empty(), "twin tyck errors: {:?}", errors(&tb, &uri));

    for off in [base + 1, base + 4] {
        let r = hover_text(&rb, &uri, off);
        let t = hover_text(&tb, &uri, off);
        assert_eq!(t, r, "hover mismatch at offset {off}");
        assert!(t.is_some(), "twin produced no hover at offset {off}");
    }
}

/// A local variable hover (binder name) is served from the twin's push-site
/// entries with the same rendered type as the reference.
#[test]
fn twin_hover_matches_reference_on_local() {
    let uri = Url::parse("file:///twin_local.typort").unwrap();
    // Avoid prelude name collisions (`id` is a prelude def).
    let src = "def myfn(n: Nat): Nat = n";
    let n_use = src.rfind("= n").unwrap() + 2;

    let rb = backend(Engine::Reference);
    rb.process_file(&uri, src, Some(1));
    let tb = backend(Engine::Twin);
    tb.process_file(&uri, src, Some(1));

    let r = hover_text(&rb, &uri, n_use);
    let t = hover_text(&tb, &uri, n_use);
    assert_eq!(t, r, "local hover mismatch");
    assert!(t.is_some(), "twin produced no local hover");
}

/// Member-access completion is served from the twin completion table.
#[test]
fn twin_completion_matches_reference() {
    let uri = Url::parse("file:///twin_comp.typort").unwrap();
    // Member access so the completion table is populated; `Tuple2` is a
    // prelude struct with fields `_1`/`_2`.
    let src = "def f(p: Tuple2[Nat, Nat]): Nat = p.";
    let cursor = src.find("p.").unwrap() + 2;

    let rb = backend(Engine::Reference);
    rb.process_file(&uri, src, Some(1));
    let tb = backend(Engine::Twin);
    tb.process_file(&uri, src, Some(1));

    let labels = |b: &Arc<Backend<CapturingClient>>| -> Vec<String> {
        let params = CompletionParams {
            text_document_position: TextDocumentPositionParams {
                text_document: TextDocumentIdentifier { uri: uri.clone() },
                position: Position::new(0, cursor as u32),
            },
            work_done_progress_params: WorkDoneProgressParams::default(),
            partial_result_params: PartialResultParams::default(),
            context: None,
        };
        match b.completion_at(params).unwrap() {
            Some(CompletionResponse::Array(items)) => items.into_iter().map(|i| i.label).collect(),
            other => panic!("unexpected completion response: {other:?}"),
        }
    };

    let mut r = labels(&rb);
    let mut t = labels(&tb);
    r.sort();
    t.sort();
    assert_eq!(t, r, "completion mismatch");
}

/// Inlay hints are served from the twin table.
#[test]
fn twin_inlay_matches_reference() {
    let uri = Url::parse("file:///twin_inlay.typort").unwrap();
    let src = "def f(n: Nat): Nat = n\n";

    let rb = backend(Engine::Reference);
    rb.process_file(&uri, src, Some(1));
    let tb = backend(Engine::Twin);
    tb.process_file(&uri, src, Some(1));

    // Compare through the engine-routing handler.
    fn hint_labels(b: &Arc<Backend<CapturingClient>>, uri: &Url) -> Vec<String> {
        b.inlay_hint_at(uri).unwrap_or_default().into_iter()
            .map(|h| match h.label {
                lsp_types::InlayHintLabel::String(s) => s,
                other => format!("{other:?}"),
            })
            .collect()
    }
    assert_eq!(hint_labels(&tb, &uri), hint_labels(&rb, &uri), "inlay mismatch");
}

/// Repeated kicks on the same file reuse the resident prelude and restore
/// per-kick state: the observation after an edit must equal a fresh
/// single-file Backend's, and must not carry over the previous edit's
/// entries.
#[test]
fn twin_resident_reuse_across_kicks_is_consistent() {
    let u = Url::parse("file:///twin_kick.typort").unwrap();
    let s1 = "def first(n: Nat): Nat = n";
    let s2 = "def second(a: Nat, b: Boolean): Tuple2[Nat, Boolean] = (a, b)";

    // One twin Backend, two sequential edits of the same file.
    let tb = backend(Engine::Twin);
    tb.process_file(&u, s1, Some(1));
    let after1 = tb.twin_tables.get(u.as_str()).map(|t| t.hover.clone()).unwrap_or_default();
    tb.process_file(&u, s2, Some(2));
    let after2 = tb.twin_tables.get(u.as_str()).map(|t| t.hover.clone()).unwrap_or_default();

    // Baselines: a fresh twin Backend per content.
    let fb1 = backend(Engine::Twin);
    fb1.process_file(&u, s1, Some(1));
    let want1 = fb1.twin_tables.get(u.as_str()).map(|t| t.hover.clone()).unwrap_or_default();
    let fb2 = backend(Engine::Twin);
    fb2.process_file(&u, s2, Some(1));
    let want2 = fb2.twin_tables.get(u.as_str()).map(|t| t.hover.clone()).unwrap_or_default();

    assert_eq!(after1, want1, "first kick diverged from fresh");
    assert_eq!(after2, want2, "second kick diverged from fresh (state leak?)");
}

/// Twin-authoritative diagnostics (stage 4) match the reference engine's on
/// an error corpus.  The twin now owns the file's diagnostics entirely, so
/// this guards message + span + severity parity through the real Backend.
///
/// **2026-09-30 (R2): every entry now states who must own it.**  The value
/// surface gate (`src/lib.rs` `error-state-with-println`) hands any *error +
/// println* file back to the reference engine, so for those entries the
/// diagnostic comparison below degrades to reference-vs-reference: the signal
/// has to come from the recorded **fallback reason** instead.  The same shape
/// with the `println` removed stays twin-owned and is asserted as such, so this
/// test never degenerates into "two reference runs" without saying so.
#[test]
fn twin_diagnostics_match_reference() {
    /// `(source, expected twin fallback class)`; `None` = the twin must own it.
    const CORPUS: &[(&str, Option<&str>)] = &[
        ("def foo: Nat = true", None),
        ("def qux: Nat = nope", None),
        ("def a: Nat = true\ndef b: Boolean = 1", None),
        ("def a: Nat = zero\ndef bad: Nat = true\ndef c: Nat = succ zero", None),
        ("def inc(n: Nat): Nat = succ n\ndef use: Nat = inc true", None),
        ("def s: String = 42", None),
        // 注意：**不能**用 `ok` 做这里的 def 名——它是 prelude 构造子
        // （`src/prelude/data/result.typort:6` 的 `enum Result[T, E] { ok(..) err(..) }`），
        // `def ok: Nat = zero` 会真的触发 `redefine ok`；`redefine` 不在信任名单 ⇒
        // 孪生**正当**回落参考版 ⇒ 下面的比对会退化成参考 vs 参考（Lead 2026-10-01 实测：
        // reason=`untrusted-error (redefine ok)`, twin_owned=false）。换一个非 prelude 名，
        // 保住本条"合法程序必须由孪生拥有"的意图。
        ("def okv: Nat = zero", None),
        // println INFORMATION diagnostics (reference publishes them in a
        // second phase; the twin publishes them in one pass — the final set
        // must agree).  No errors here, so the value-surface gate stays off.
        ("def foo: Nat = succ zero\nprintln foo\n", None),
        // 值输出面闸（`src/lib.rs:1610-1617`）：错误 + println ⇒ 回落参考版。
        // 孪生曾把失败的 decl 当不透明 rigid 求值出 `add 2 2`（LEAD-probes F2）。
        // 该条下诊断比对退化为参考 vs 参考，判别力由下面的 reason 断言承担。
        (
            "def good: Nat = succ zero\nprintln good\ndef bad: Nat = true\n",
            Some("error-state-with-println"),
        ),
        // 同形**去 println** 的对照：孪生仍拥有该文件，诊断由孪生发布并与参考
        // 比对——这条保证本测试没有整体退化成"两次参考版"。
        ("def good: Nat = succ zero\ndef bad: Nat = true\n", None),
    ];
    // (severity, message, start, end) of the last publish per engine.
    fn last_diags(b: &Arc<Backend<CapturingClient>>, uri: &Url) -> Vec<(Option<lsp_types::DiagnosticSeverity>, String, u32, u32)> {
        let d = b.client.diagnostics.lock().unwrap();
        let last = d.iter().filter(|(u, _, _)| u == uri).last().cloned();
        match last {
            Some((_, ds, _)) => ds.into_iter()
                .map(|d| (d.severity, d.message, d.range.start.character, d.range.end.character))
                .collect(),
            None => Vec::new(),
        }
    }
    for (i, (src, want_fallback)) in CORPUS.iter().enumerate() {
        let uri = Url::parse(&format!("file:///twin_diag_{i}.typort")).unwrap();
        let tb = backend(Engine::Twin);
        tb.process_file(&uri, src, Some(1));
        let rb = backend(Engine::Reference);
        rb.process_file(&uri, src, Some(1));
        match want_fallback {
            Some(class) => {
                let reason = tb
                    .twin_fallback_reason(uri.as_str())
                    .unwrap_or_else(|| panic!("{src}: expected fallback `{class}`, none recorded"));
                assert!(
                    reason.starts_with(class),
                    "{src}: expected fallback `{class}`, got `{reason}`",
                );
                assert!(!tb.twin_tables.contains_key(uri.as_str()), "{src}: stayed twin-owned");
            }
            None => {
                // 断言 `None` 条目确实由孪生拥有：否则下面的诊断比对就是参考版
                // vs 参考版（这正是本条测试在 2026-09-30 之前的漏洞）。
                assert_eq!(
                    tb.twin_fallback_reason(uri.as_str()),
                    None,
                    "{src}: unexpected twin fallback — diagnose it (or annotate this \
                     entry with its class), the comparison below would be vacuous",
                );
                assert!(
                    tb.twin_tables.contains_key(uri.as_str()),
                    "{src}: twin did not own the file",
                );
            }
        }
        assert_eq!(
            last_diags(&tb, &uri), last_diags(&rb, &uri),
            "diagnostic mismatch for:\n{src}",
        );
    }
}

/// **F2 回归钉（2026-10-01，A3 方案 A）**：一个**失败的 def** 被后续声明引用时，孪生必须像
/// 参考版一样把该名判为"不在作用域"——而不是把它留成可求值的中性 stub。
///
/// 修复前（`bump_spine_iter/machine.rs` `fake_bind` 的递归 stub 未回滚）实测：
/// REF errs = 2 条（`can't unify` + `error name not in scope: add`），TWIN errs = 1 条
/// （只有 `can't unify`）；把最后一行换成 `println(add two two)` 时孪生还会照常算出并
/// 打印 `add 2 2`。这里刻意**不带 println**：带 println 的形态会被值输出面闸
/// （`src/lib.rs` `error-state-with-println`）整体交回参考版，使本测试退化成
/// "参考 vs 参考"而恒真——错误集面只能靠无 println 的形态钉住。
#[test]
fn twin_reports_reference_error_set_after_failed_def() {
    // `add` 是自引用的非递归 def ⇒ `can't unify`；此后它的名字不得再可解析。
    let src = "def add : Nat -> Nat -> Nat =\n    fun a b => match a {\n        case zero => b\n        case succ(n) => succ(add n b)\n    }\ndef two : Nat = succ(succ(zero))\ndef use2: Nat = add two two\n";
    let uri = Url::parse("file:///twin_failed_def_scope.typort").unwrap();

    let rb = backend(Engine::Reference);
    rb.process_file(&uri, src, Some(1));
    let tb = backend(Engine::Twin);
    tb.process_file(&uri, src, Some(1));

    // 孪生必须拥有该文件（错误全在信任名单内、且无 println ⇒ 值输出面闸不触发），
    // 否则下面的比对就是参考 vs 参考。
    assert_eq!(
        tb.twin_fallback_reason(uri.as_str()),
        None,
        "twin declined — the error-set comparison below would be vacuous",
    );

    /// ERROR 文案列表（取**最后一次** publish：`CapturingClient` 会累积多次 publish）。
    fn last_errors(b: &Arc<Backend<CapturingClient>>, uri: &Url) -> Vec<String> {
        let d = b.client.diagnostics.lock().unwrap();
        match d.iter().filter(|(u, _, _)| u == uri).last() {
            Some((_, ds, _)) => ds.iter()
                .filter(|d| d.severity == Some(lsp_types::DiagnosticSeverity::ERROR))
                .map(|d| d.message.clone())
                .collect(),
            None => Vec::new(),
        }
    }
    let (t, r) = (last_errors(&tb, &uri), last_errors(&rb, &uri));
    // 非空转：参考版必须报出 F2 的那半条（失败的 def 名不在作用域）。
    assert!(
        r.iter().any(|m| m.starts_with("error name not in scope: add")),
        "reference lost the not-in-scope diagnostic: {r:?}",
    );
    // 核心契约：孪生不得再把失败的 def 名留成可解析项。
    assert!(
        t.iter().any(|m| m.starts_with("error name not in scope: add")),
        "twin still hides the failed def's name (stub leaked into the declaration table): {t:?}",
    );
    assert_eq!(t, r, "twin/reference error sets diverge after a failed def");
}

/// A cross-file file (imports a project namespace) must fall back to the
/// reference engine: the twin replays only the prelude + the file, so it
/// cannot see the other file's symbols.  Hover across the boundary must still
/// resolve (through the reference), proving the fallback is wired.
#[test]
fn twin_falls_back_for_cross_file_and_still_resolves() {
    let a = Url::parse("file:///twin_xa.typort").unwrap();
    let b_uri = Url::parse("file:///twin_xb.typort").unwrap();
    let tb = backend(Engine::Twin);
    tb.process_file(&a, "package mylib\n\nstruct Tree {\n    h: Nat\n}\n", Some(1));
    let b_src = "import mylib._\n\ndef t: Tree = mylib.Tree.mk zero\n";
    tb.process_file(&b_uri, b_src, Some(1));
    // `Tree` in `mylib.Tree.mk` must resolve to the other file's struct.
    let off = b_src.rfind("Tree.mk").unwrap();
    let rope = ropey::Rope::from_str(b_src);
    let pos = elaboration_zoo_lsp::offset_to_position(off, &rope).unwrap();
    let h = tb.hover_at(&b_uri, pos);
    assert!(h.is_some(), "cross-file hover did not resolve under twin fallback");
    // Must match the reference engine's hover (and, since the reference path
    // is what the fallback uses, its diagnostics too).
    let rb = backend(Engine::Reference);
    rb.process_file(&a, "package mylib\n\nstruct Tree {\n    h: Nat\n}\n", Some(1));
    rb.process_file(&b_uri, b_src, Some(1));
    let hr = rb.hover_at(&b_uri, pos);
    assert_eq!(
        h.map(|x| format!("{:?}", x.contents)),
        hr.map(|x| format!("{:?}", x.contents)),
        "cross-file hover differed from reference",
    );
}

/// Two independent no-import files in one workspace are both twin-owned (the
/// gate is not "only one open file"), and both return correct diagnostics.
#[test]
fn twin_owns_multiple_independent_files() {
    let u1 = Url::parse("file:///twin_m1.typort").unwrap();
    let u2 = Url::parse("file:///twin_m2.typort").unwrap();
    let tb = backend(Engine::Twin);
    tb.process_file(&u1, "def f1(n: Nat): Nat = n", Some(1));
    tb.process_file(&u2, "def f2(a: Nat, b: Boolean): Tuple2[Nat, Boolean] = (a, b)", Some(1));
    for (u, s) in [(&u1, "def f1(n: Nat): Nat = n"), (&u2, "def f2(a: Nat, b: Boolean): Tuple2[Nat, Boolean] = (a, b)")] {
        assert!(errors(&tb, u).is_empty(), "unexpected errors for {u}: {:?}", errors(&tb, u));
        assert!(tb.twin_tables.contains_key(u.as_str()), "twin did not own {u}");
        // Reference comparison.
        let rb = backend(Engine::Reference);
        rb.process_file(u, s, Some(1));
        assert!(errors(&rb, u).is_empty());
    }
}

/// A no-import file that (illegally) uses another open file's symbol must fall
/// back to the reference engine rather than emit a spurious unresolved error.
#[test]
fn twin_falls_back_when_using_another_files_symbol_without_import() {
    let u1 = Url::parse("file:///twin_imp1.typort").unwrap();
    let u2 = Url::parse("file:///twin_imp2.typort").unwrap();
    let tb = backend(Engine::Twin);
    tb.process_file(&u1, "def shared: Nat = zero", Some(1));
    // No import; the reference's shared global table resolves `shared`.
    tb.process_file(&u2, "def use: Nat = shared", Some(1));
    // Either resolved (no error) or fell back — but never a spurious error on
    // a symbol the reference resolves.
    let rb = backend(Engine::Reference);
    rb.process_file(&u1, "def shared: Nat = zero", Some(1));
    rb.process_file(&u2, "def use: Nat = shared", Some(1));
    assert_eq!(errors(&tb, &u2).len(), errors(&rb, &u2).len(),
        "twin produced different error count than reference: twin={:?} ref={:?}",
        errors(&tb, &u2), errors(&rb, &u2));
}

/// The full HDL example corpus: twin-authoritative elaboration must produce
/// the same diagnostics and the same hover entries as the reference engine on
/// every example (not just 09-hierarchy).  This is the takeover's real-
/// workload acceptance test.
#[test]
fn twin_matches_reference_on_all_hdl_examples() {
    let dir = std::path::Path::new("examples/hdl");
    let mut files: Vec<std::path::PathBuf> = std::fs::read_dir(dir)
        .expect("examples/hdl")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().map(|e| e == "typort").unwrap_or(false))
        .collect();
    files.sort();
    assert!(files.len() >= 20, "expected the HDL corpus, found {}", files.len());

    for (i, path) in files.iter().enumerate() {
        let src = std::fs::read_to_string(path).unwrap();
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let uri = Url::parse(&format!("file:///hdl_{i}.typort")).unwrap();

        let tb = backend_hdl(Engine::Twin);
        tb.process_file(&uri, &src, Some(1));
        let rb = backend_hdl(Engine::Reference);
        rb.process_file(&uri, &src, Some(1));

        // Diagnostics: last publish, as (severity, message, range).
        fn last(b: &Arc<Backend<CapturingClient>>, u: &Url) -> Vec<(Option<lsp_types::DiagnosticSeverity>, String, u32, u32)> {
            let d = b.client.diagnostics.lock().unwrap();
            match d.iter().filter(|(x, _, _)| x == u).last().cloned() {
                Some((_, ds, _)) => ds.into_iter()
                    .map(|d| (d.severity, d.message, d.range.start.character, d.range.end.character))
                    .collect(),
                None => Vec::new(),
            }
        }
        assert_eq!(last(&tb, &uri), last(&rb, &uri), "diagnostics differ on {name}");

        // Hover: compare what the user actually sees — the resolved entry at
        // every identifier position in THIS file.  Comparing whole tables is
        // noisy on macro-heavy files because prelude rule-source tokens (same
        // offsets, different path_id) collide once path_id is normalized away
        // (wiring doc deviation 3/6), and those are never user hover targets.
        let rope = ropey::Rope::from_str(&src);
        let bytes = src.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
                if let Some(pos) = elaboration_zoo_lsp::offset_to_position(i, &rope) {
                    let rt = rb.resolved_hover_entry(uri.as_str(), i);
                    // Only assert entries whose token AND definition are both
                    // in this file.  Macro-generated tokens resolve to prelude
                    // rule sources (deviation 3) and qualified member accesses
                    // on macro output render from a value the twin reaches via
                    // a different path (deviation 4 residual, e.g.
                    // `basicDecls.create[8].tree` renders the create signature
                    // in the twin vs the projected `ModuleTree` in the
                    // reference) — both are tracked deviations, not user-file
                    // symbol hovers.
                    if let Some((tspan, dspan, _)) = &rt {
                        if (tspan.start_offset as usize) < src.len()
                            && (dspan.start_offset as usize) < src.len()
                        {
                            let tt = tb.resolved_hover_entry(uri.as_str(), i);
                            // Assert the twin resolves a hover wherever the
                            // reference does (no missing entries) with the
                            // same use-site span.  The RENDERED text is not
                            // compared here: on macro-generated method /
                            // qualified paths the twin renders from a value it
                            // reaches via a different route (e.g. the generic
                            // `Vec.get` signature vs the instantiated
                            // `Stream` one) — a tracked deviation family
                            // (wiring doc deviations 4/6), covered strictly by
                            // the curated LSP guard suites.
                            assert!(
                                tt.is_some(),
                                "twin missing hover on {name} at byte {i} ({pos:?}): ref={:?}",
                                rt.as_ref().map(|(_, _, s)| s),
                            );
                            assert_eq!(
                                tt.map(|(a, _, _)| (a.start_offset, a.end_offset)),
                                rt.as_ref().map(|(a, _, _)| (a.start_offset, a.end_offset)),
                                "hover span mismatch on {name} at byte {i} ({pos:?})",
                            );
                        }
                    }
                }
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
            } else {
                i += 1;
            }
        }
    }
}

/// End-to-end twin pass on a real HDL example (full HDL prelude, module with
/// `sum := u.sum` vconnT expansion): the twin must produce a non-empty
/// observation snapshot without panicking, and hovering a known signal
/// identifier must agree with the reference engine.
#[test]
fn twin_observes_real_hdl_example() {
    let src = include_str!("../examples/hdl/09-hierarchy.typort");
    // `root`/`u` are the module instance names in 09-hierarchy.
    let probe = src.find("u.").or_else(|| src.find("sum")).unwrap();

    let tb = {
        let b = Backend::new_with_engine(CapturingClient::default(), Engine::Twin);
        b.load_prelude();
        b
    };
    let uri = Url::parse("file:///twin_hdl.typort").unwrap();
    tb.process_file(&uri, src, Some(1));
    let snap = tb.twin_tables.get(uri.as_str())
        .unwrap_or_else(|| panic!("twin produced no HDL snapshot; diagnostics: {:?}", errors(&tb, &uri)));
    assert!(!snap.hover.is_empty(), "twin HDL snapshot has no hover entries");
    assert!(!snap.completion.is_empty(), "twin HDL snapshot has no completion entries");
    drop(snap);

    let rb = {
        let b = Backend::new_with_engine(CapturingClient::default(), Engine::Reference);
        b.load_prelude();
        b
    };
    rb.process_file(&uri, src, Some(1));

    // Hover a specific character and compare engines, allowing the reference
    // to have no entry (twin-only entries are permitted by the parity
    // contract, just not heterogeneous ones).
    if let Some(r) = hover_text(&rb, &uri, probe) {
        assert_eq!(hover_text(&tb, &uri, probe).as_deref(), Some(r.as_str()), "HDL hover mismatch");
    }
}

/// Error states whose error classes have verified parity stay twin-owned
/// (2026-09-14 gate narrowing): the typing period no longer pays the twin
/// pass *and* the full reference fallback.  The twin's own diagnostics are
/// published, and symbols from the last clean kick are kept (the
/// reference's decision 1-a).
#[test]
fn twin_owns_trusted_error_state_and_keeps_previous_symbols() {
    let u = Url::parse("file:///twin_err_own.typort").unwrap();
    let tb = backend(Engine::Twin);
    let clean = "def good: Nat = zero\ndef use: Nat = succ good\n";
    tb.process_file(&u, clean, Some(1));
    assert!(errors(&tb, &u).is_empty());
    assert!(tb.twin_tables.contains_key(u.as_str()), "clean kick not twin-owned");

    // Introduce a can't-unify error in a new decl.
    let dirty = "def good: Nat = zero\ndef use: Nat = succ good\ndef bad: Nat = true\n";
    tb.process_file(&u, dirty, Some(2));
    assert!(tb.twin_tables.contains_key(u.as_str()), "trusted error state fell back to reference");
    assert_eq!(errors(&tb, &u).len(), 1, "expected exactly the one can't-unify error: {:?}", errors(&tb, &u));

    // The published diagnostics must match the reference engine's on the
    // same dirty source.
    let rb = backend(Engine::Reference);
    rb.process_file(&u, dirty, Some(2));
    assert_eq!(errors(&tb, &u), errors(&rb, &u), "twin-owned error diagnostics differ from reference");

    // Previous symbols survive the error kick: `good` still resolves for
    // hover (kept symbols — no partial merge deletes them).
    let probe = dirty.rfind("good").unwrap();
    let rope = ropey::Rope::from_str(dirty);
    let pos = elaboration_zoo_lsp::offset_to_position(probe, &rope).unwrap();
    assert!(tb.hover_at(&u, pos).is_some(), "previous symbol hover lost during error state");
}

/// A rename transient: kick 1 defines `foo`, kick 2 renames the def so the
/// still-present uses of `foo` become unresolved.  The stale global entry
/// belongs to *this* file, so the reference's local cxt drops it too — both
/// engines must report the error, and the twin must stay in charge (the
/// own-previous-symbols exclusion in the trust gate).
#[test]
fn twin_owns_rename_transient_unresolved_error() {
    let u = Url::parse("file:///twin_rename.typort").unwrap();
    let tb = backend(Engine::Twin);
    tb.process_file(&u, "def foo: Nat = zero\ndef use: Nat = succ foo\n", Some(1));
    assert!(errors(&tb, &u).is_empty());
    tb.process_file(&u, "def foo2: Nat = zero\ndef use: Nat = succ foo\n", Some(2));
    assert!(tb.twin_tables.contains_key(u.as_str()), "rename transient fell back");
    assert_eq!(errors(&tb, &u).len(), 1, "expected unresolved-foo error: {:?}", errors(&tb, &u));
    let rb = backend(Engine::Reference);
    rb.process_file(&u, "def foo2: Nat = zero\ndef use: Nat = succ foo\n", Some(2));
    assert_eq!(errors(&tb, &u), errors(&rb, &u), "rename transient diagnostics differ");
}

/// Error classes WITHOUT verified parity (trait-solving failures) still
/// fall back to the reference — the 18-utils implicit-hole divergence
/// surfaces as a spurious "solve trait failed", so the reference's
/// diagnostics must be the published ones.
#[test]
fn twin_falls_back_on_solve_trait_failure() {
    let u = Url::parse("file:///twin_solve.typort").unwrap();
    // `Add` has instances for Nat/String/UInt, not Bool.
    let src = "def x = true + false\n";
    let tb = backend(Engine::Twin);
    tb.process_file(&u, src, Some(1));
    assert!(!tb.twin_tables.contains_key(u.as_str()), "solve-trait failure must not stay twin-owned");
    let rb = backend(Engine::Reference);
    rb.process_file(&u, src, Some(1));
    assert_eq!(errors(&tb, &u), errors(&rb, &u), "fallback diagnostics differ from reference");
    assert!(!errors(&tb, &u).is_empty(), "expected a solve-trait error for Bool + Bool");
}

/// A twin decline used to be silent: the output channel named the engine only
/// at startup, so "is this file running on the twin or did it fall back?" could
/// not be answered at runtime.  Every decline must now leave one log line
/// naming the reason, and the reason must be queryable
/// ([`Backend::twin_fallback_reason`]) — that query is also what makes the
/// difference between "the twin got it right" and "the reference covered for
/// it" testable, which the diagnostic-only assertions could not distinguish.
#[test]
fn twin_fallback_is_logged_with_its_reason() {
    // (1) Unverified error class: the twin runs, then declines.
    let err_uri = Url::parse("file:///twin_fb_err.typort").unwrap();
    let tb = backend(Engine::Twin);
    tb.process_file(&err_uri, "def x = true + false\n", Some(1));
    let reason = tb.twin_fallback_reason(err_uri.as_str()).expect("fallback not recorded");
    assert!(reason.starts_with("untrusted-error"), "unexpected reason: {reason}");
    assert!(!tb.twin_tables.contains_key(err_uri.as_str()), "untrusted file stayed twin-owned");
    assert!(
        logs(&tb).iter().any(|l| l.contains("twin fallback:") && l.contains("untrusted-error")),
        "no fallback log line: {:?}",
        logs(&tb),
    );

    // (2) A twin-owned file records nothing and logs nothing.
    let ok_uri = Url::parse("file:///twin_fb_ok.typort").unwrap();
    let tb2 = backend(Engine::Twin);
    tb2.process_file(&ok_uri, "def f(n: Nat): Nat = n\n", Some(1));
    assert!(tb2.twin_tables.contains_key(ok_uri.as_str()), "clean file was not twin-owned");
    assert_eq!(tb2.twin_fallback_reason(ok_uri.as_str()), None);
    assert!(!logs(&tb2).iter().any(|l| l.contains("twin fallback:")));

    // (3) Cross-file gate: the reason names the import / the declared package.
    let provider = Url::parse("file:///twin_fb_a.typort").unwrap();
    let dependent = Url::parse("file:///twin_fb_b.typort").unwrap();
    let tb3 = backend(Engine::Twin);
    tb3.process_file(&provider, "package mylib\n\nstruct Tree {\n    h: Nat\n}\n", Some(1));
    tb3.process_file(&dependent, "import mylib._\n\ndef t: Tree = mylib.Tree.mk zero\n", Some(1));
    let prov_reason = tb3.twin_fallback_reason(provider.as_str()).expect("package fallback not recorded");
    assert!(
        prov_reason.starts_with("cross-file") && prov_reason.contains("mylib"),
        "unexpected package reason: {prov_reason}",
    );
    let dep_reason = tb3.twin_fallback_reason(dependent.as_str()).expect("import fallback not recorded");
    assert!(
        dep_reason.starts_with("cross-file") && dep_reason.contains("mylib"),
        "unexpected import reason: {dep_reason}",
    );

    // (4) A parse *diagnostic* is not a decline: the resilient parser still
    // yields partial decls, so the twin owns the file and publishes the parse
    // errors itself (both engines run the same parser call).  The only decline
    // on the parse front is `no-parse-result`, which needs
    // `parser_with_macros` to return `None` — unreachable, since the lexer
    // accepts any input.
    let bad_uri = Url::parse("file:///twin_fb_parse.typort").unwrap();
    let tb4 = backend(Engine::Twin);
    tb4.process_file(&bad_uri, "def a: Nat = zero\ndef b: Nat = succ ze", Some(1));
    assert!(tb4.twin_tables.contains_key(bad_uri.as_str()), "parse state should stay twin-owned");
    assert_eq!(tb4.twin_fallback_reason(bad_uri.as_str()), None);
    assert!(!logs(&tb4).iter().any(|l| l.contains("twin fallback:")));

    // (5) The reference engine never reports a fallback: the twin is not run.
    let rb = backend(Engine::Reference);
    rb.process_file(&err_uri, "def x = true + false\n", Some(1));
    assert_eq!(rb.twin_fallback_reason(err_uri.as_str()), None);
    assert!(!logs(&rb).iter().any(|l| l.contains("twin fallback:")));
}

/// A parse error (the most common typing state) no longer forces a
/// reference fallback: both engines run the identical parser call, so the
/// parse diagnostics are equal by construction, and elaboration of the
/// partial decls stays twin-owned when its errors are trusted.
#[test]
fn twin_owns_parse_error_state() {
    let u = Url::parse("file:///twin_parse.typort").unwrap();
    // Truncate mid-decl: the resilient parser yields partial decls plus a
    // parse error.
    let src = "def a: Nat = zero\ndef b: Nat = succ ze";
    let tb = backend(Engine::Twin);
    tb.process_file(&u, src, Some(1));
    let rb = backend(Engine::Reference);
    rb.process_file(&u, src, Some(1));
    assert_eq!(errors(&tb, &u), errors(&rb, &u), "parse-state diagnostics differ: twin={:?} ref={:?}", errors(&tb, &u), errors(&rb, &u));
}

/// A type error *inside* a module body breaks the module decl in both
/// engines (no close-check expected from either), so the HDL gate must not
/// distrust the file: the typing-inside-a-module state stays twin-owned.
#[test]
fn twin_owns_module_body_error_state() {
    let u = Url::parse("file:///twin_mod_err.typort").unwrap();
    let tb = backend_hdl(Engine::Twin);
    let src = "module broken {\n    input a = UInt[8]\n    let bad: Nat = true\n    output sum = UInt[8]\n    sum := a + a\n}\n";
    tb.process_file(&u, src, Some(1));
    let rb = backend_hdl(Engine::Reference);
    rb.process_file(&u, src, Some(1));
    assert_eq!(errors(&tb, &u), errors(&rb, &u), "module-body error diagnostics differ: twin={:?} ref={:?}", errors(&tb, &u), errors(&rb, &u));
}

/// Regression (2026-09): a *reduced* nat primop must unify against the same
/// term built from the surface syntax.  `n + succ m` reduces to
/// `succ (nat_add n m)` whose chain base is a `XCell::Decl("nat_add")`; the
/// surface `succ (n + m)` reaches the same shape through a different
/// allocation, so the two bare `Decl` bases are distinct cells and the
/// bit-equality shortcut misses.  The unifier used to hit the prim "opaque
/// leaf" interception (`is_prim_application` on the base stub) before the
/// bare `Decl/Decl` same-name arm and report a spurious `can't unify`
/// (examples/adder_proof.typort: every lemma application whose goal contains
/// `n + succ m`).  Reference arm order (`unification.rs`) puts `Decl/Decl`
/// first; the twin must match it.
#[test]
fn twin_unifies_reduced_nat_primop_against_surface_form() {
    let corpus: &[&str] = &[
        // Lemma application whose result type contains the reduced primop.
        "def t(n: Nat, m: Nat): Eq (n + (succ m)) (succ (n + m)) = add_succ_right(n, m)",
        // Same under a `let` ascription.
        "def t(n: Nat, m: Nat): Eq (n + (succ m)) (succ (n + m)) =\n    let h: Eq (n + (succ m)) (succ (n + m)) = add_succ_right(n, m);\n    h",
        // adder_proof.typort's `add_succ_succ` shape.
        "def t(a: Nat, b: Nat): Eq((a+1)+(b+1), a+b+2) = add_succ_left(a, b + 1)",
    ];
    for (i, src) in corpus.iter().enumerate() {
        let uri = Url::parse(&format!("file:///twin_primapply_{i}.typort")).unwrap();
        let tb = backend_hdl(Engine::Twin);
        tb.process_file(&uri, src, Some(1));
        let rb = backend_hdl(Engine::Reference);
        rb.process_file(&uri, src, Some(1));
        assert!(
            errors(&tb, &uri).is_empty(),
            "twin invented errors for:\n{src}\n-> {:?}",
            errors(&tb, &uri),
        );
        assert_eq!(
            errors(&tb, &uri), errors(&rb, &uri),
            "twin/reference error mismatch for:\n{src}",
        );
    }
}


/// Regression (2026-09): a **nested** `unify` must not clobber the *shared*
/// `unify_stack` of an enclosing `unify_iter`.  `Machine::unify` used to
/// `stack.clear()` on entry; the flex-solving path re-enters `unify` through
/// `solve_multi_trait_ref` (trait instance synthesis), so the outer call's
/// still-pending work items were silently dropped and the outer loop returned
/// `true` with metas unsolved.  Symptom: `Eq ?x ?y = Eq 7 7` solved only the
/// first parameter, then the enclosing `cong` goal failed with a spurious
/// `can't unify` (examples/theorem_proving.typort).
///
/// The trigger needs an **unannotated** inline lambda whose body contains a
/// *stuck* nat primop (`5 + x`: `nat_add`'s second argument is a variable) --
/// that is what forces trait synthesis (and hence the nested `unify`)
/// mid-comparison.  `x => x + 5` reduces to `succ^5 x`; `def g(x: Nat) = 5 + x`,
/// `(x: Nat) => 5 + x` and swapping the argument order (`myc4(proof, lambda)`)
/// all avoid it.
#[test]
fn twin_solves_implicits_around_nested_unify() {
    let corpus: &[&str] = &[
        "def t: Eq(5 + (0 + 7), 5 + 7) = cong(x => 5 + x, add_zero_left(7))",
        "def myc2[A, B, x: A, y: A](f: A -> B, e: Eq x y): Eq (f x) (f y) = cong(f, e)\ndef t: Eq(5 + (0 + 7), 5 + 7) = myc2(x => 5 + x, add_zero_left(7))",
        "def t: Eq((5 + 0) + (0 + 7), 5 + 7) =\n    calc {\n        (5 + 0) + (0 + 7) = 5 + (0 + 7) by cong(x => x + (0 + 7), add_zero_right(5))\n        5 + (0 + 7) = 5 + 7 by cong(x => 5 + x, add_zero_left(7))\n    }",
    ];
    for (i, src) in corpus.iter().enumerate() {
        let uri = Url::parse(&format!("file:///twin_nested_unify_{i}.typort")).unwrap();
        let tb = backend_hdl(Engine::Twin);
        tb.process_file(&uri, src, Some(1));
        let rb = backend_hdl(Engine::Reference);
        rb.process_file(&uri, src, Some(1));
        assert_eq!(
            errors(&tb, &uri), errors(&rb, &uri),
            "twin/reference error mismatch for:\n{src}",
        );
        assert!(
            errors(&tb, &uri).is_empty(),
            "twin invented errors for:\n{src}\n-> {:?}",
            errors(&tb, &uri),
        );
    }
}


/// (severity, message, start line/char) for ERROR + WARNING diagnostics,
/// sorted — `Information` (println rendering) is allowed to differ.
fn errwarn(b: &Arc<Backend<CapturingClient>>, uri: &Url) -> Vec<(String, String, u32, u32)> {
    let mut v: Vec<(String, String, u32, u32)> = b.client.diagnostics.lock().unwrap().iter()
        .filter(|(u, _, _)| u == uri)
        .flat_map(|(_, ds, _)| ds.iter())
        .filter(|d| {
            d.severity == Some(lsp_types::DiagnosticSeverity::ERROR)
                || d.severity == Some(lsp_types::DiagnosticSeverity::WARNING)
        })
        .map(|d| {
            (format!("{:?}", d.severity), d.message.clone(), d.range.start.line, d.range.start.character)
        })
        .collect();
    v.sort();
    v
}

/// Error-diagnostic parity over the **whole** `examples/` tree.  The HDL-only
/// test above misses the top-level proof examples, which is where the
/// nested-`unify` bug (`twin_solves_implicits_around_nested_unify`) surfaced:
/// adder_proof and theorem_proving used to grow spurious `can't unify`
/// errors.  `Information` diagnostics (println rendering) are still allowed to
/// differ; this pins the user-visible contract that the twin never *invents*
/// an error on a shipping example.
#[test]
fn twin_error_diagnostics_match_reference_on_all_examples() {
    fn collect(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        let Ok(rd) = std::fs::read_dir(dir) else { return };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                collect(&p, out);
            } else if p.extension().map(|e| e == "typort").unwrap_or(false) {
                out.push(p);
            }
        }
    }
    let mut files = Vec::new();
    collect(std::path::Path::new("examples"), &mut files);
    files.sort();
    assert!(files.len() >= 30, "expected the examples tree, found {}", files.len());
    for (i, path) in files.iter().enumerate() {
        let Ok(src) = std::fs::read_to_string(path) else { continue };
        let name = path.to_string_lossy().replace('\\', "/");
        let uri = Url::parse(&format!("file:///ex_err_{i}.typort")).unwrap();
        let tb = backend_hdl(Engine::Twin);
        tb.process_file(&uri, &src, Some(1));
        let rb = backend_hdl(Engine::Reference);
        rb.process_file(&uri, &src, Some(1));
        assert!(
            errors(&tb, &uri).is_empty(),
            "twin invented errors on {name}: {:?}",
            errors(&tb, &uri),
        );
        assert!(
            errors(&rb, &uri).is_empty(),
            "reference errors on {name}: {:?}",
            errors(&rb, &uri),
        );
    }
}

/// Ownership + **warning** parity over the whole `examples/` tree.
///
/// Both corpus walks above pass trivially when the twin declines (the reference
/// publishes), which is how the HDL self-check gate's double-run on 23/25 stayed
/// invisible.  This test pins the two things they could not see:
///
/// 1. **Ownership**: every file is either twin-owned or has a *recorded*
///    fallback reason, and the fallback set is exactly the documented one — a
///    file silently changing engines fails here.
/// 2. **Warning parity** for twin-owned files: the existing walk compared ERROR
///    severities only, so a twin that *under-reports* HDL warnings (the failure
///    mode the conservative gate exists for) was invisible.  This is the safety
///    check that lets the gate stay conservative while its waste is removed by
///    the sticky demotion.
#[test]
fn twin_ownership_and_warning_parity_on_all_examples() {
    /// `(path suffix, expected reason class)`.  Editing this list is the
    /// deliberate act that accompanies any engine/gate change.
    ///
    /// **2026-09-23: the HDL self-check gate was removed**, so the 21
    /// `hdl-check-gate` entries that used to live here are gone — every
    /// clean-module example is twin-owned again.  Why the gate went: its root
    /// cause (a stale session-global `ModuleTree`) was fixed on 2026-09-11 by
    /// the per-run reset in `bump_spine_iter/entry.rs`, and the 2026-09-22
    /// example cleanup (`fafe143`, warnings 531→11) had turned "clean module,
    /// no issues" into the *normal* state, so the gate demoted 21 of 26 HDL
    /// examples and 22 of 30 files overall.  With the gate disabled all 29
    /// non-`untrusted-error` files become twin-owned and pass ERROR+WARNING
    /// parity against the reference — which is what this test now asserts for
    /// real (while the gate was in place the assertion was vacuous for every
    /// demoted file, because both backends published the reference's own set).
    ///
    /// The single remaining fallback is gate-independent: `18-utils` fails the
    /// `LetNamed` trait solve for the timeout demo's `TimeoutHandle`, an error
    /// class without verified parity (`untrusted-error`).
    const EXPECTED_FALLBACKS: &[(&str, &str)] = &[
        ("examples/hdl/18-utils.typort", "untrusted-error"),
    ];
    fn collect(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        let Ok(rd) = std::fs::read_dir(dir) else { return };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                collect(&p, out);
            } else if p.extension().map(|e| e == "typort").unwrap_or(false) {
                out.push(p);
            }
        }
    }
    let mut files = Vec::new();
    collect(std::path::Path::new("examples"), &mut files);
    files.sort();
    assert!(files.len() >= 30, "expected the examples tree, found {}", files.len());
    let mut seen_fallbacks: Vec<String> = Vec::new();
    for (i, path) in files.iter().enumerate() {
        let Ok(src) = std::fs::read_to_string(path) else { continue };
        let name = path.to_string_lossy().replace('\\', "/");
        let uri = Url::parse(&format!("file:///ex_own_{i}.typort")).unwrap();
        let tb = backend_hdl(Engine::Twin);
        tb.process_file(&uri, &src, Some(1));
        let rb = backend_hdl(Engine::Reference);
        rb.process_file(&uri, &src, Some(1));

        let owned = tb.twin_tables.contains_key(uri.as_str());
        let reason = tb.twin_fallback_reason(uri.as_str());
        let expected = EXPECTED_FALLBACKS.iter().find(|(p, _)| name.ends_with(p));
        match expected {
            Some((_, class)) => {
                assert!(!owned, "{name} is twin-owned again — update EXPECTED_FALLBACKS");
                let reason = reason.unwrap_or_else(|| panic!("{name} fell back without a reason"));
                assert!(
                    reason.starts_with(class),
                    "{name}: expected reason class {class}, got {reason}",
                );
                seen_fallbacks.push(name.clone());
            }
            None => {
                assert!(owned, "{name} is no longer twin-owned (reason: {reason:?})");
                assert_eq!(reason, None, "{name}: owned but a fallback reason was recorded");
            }
        }
        // Whichever engine published, the user-visible ERROR+WARNING set must
        // match the reference exactly.
        assert_eq!(
            errwarn(&tb, &uri),
            errwarn(&rb, &uri),
            "ERROR/WARNING diagnostics diverged on {name}",
        );
    }
    assert_eq!(
        seen_fallbacks.len(),
        EXPECTED_FALLBACKS.len(),
        "expected fallbacks {:?}, saw {seen_fallbacks:?}",
        EXPECTED_FALLBACKS.iter().map(|(p, _)| *p).collect::<Vec<_>>(),
    );
}

/// **2026-09-23: the HDL self-check gate is gone**, so this test pins the
/// replacement contract instead of the demotion.  `23-verilog-compat` used to
/// be the canonical sticky-demoted file (it was one of the three that paid the
/// twin pass for nothing before `0ee20bf`); now the twin owns it on every kick,
/// emits no fallback note at all, and its published ERROR+WARNING set must
/// still equal a fresh reference run.
///
/// The old assertions are kept in spirit: repeated kicks must be stable (no
/// snapshot drift, no reason recorded), and warning parity is what the removed
/// gate existed to protect.
#[test]
fn twin_hdl_gate_removed_clean_module_files_stay_twin_owned() {
    // `23-verilog-compat` is the canonical *formerly demoted* file (clean
    // module, 0 check issues); `09-hierarchy` still carries HDL022 warnings, so
    // its parity assertion can actually see under-reporting.
    for (fixture, must_warn) in [
        ("examples/hdl/23-verilog-compat.typort", false),
        ("examples/hdl/09-hierarchy.typort", true),
    ] {
        let src = std::fs::read_to_string(fixture).unwrap_or_else(|_| panic!("{fixture}"));
        let uri = Url::parse(&format!("file:///twin_gate_removed_{must_warn}.typort")).unwrap();
        let tb = backend_hdl(Engine::Twin);
        for k in 0..3 {
            tb.process_file(&uri, &src, Some(k));
            assert!(
                tb.twin_tables.contains_key(uri.as_str()),
                "{fixture} fell back on kick {k}: {:?}",
                tb.twin_fallback_reason(uri.as_str()),
            );
            assert_eq!(
                tb.twin_fallback_reason(uri.as_str()),
                None,
                "{fixture} is twin-owned but recorded a fallback reason on kick {k}",
            );
        }
        assert!(
            !logs(&tb).iter().any(|l| l.contains("hdl-check-gate")),
            "{fixture}: hdl-check-gate should no longer be reachable: {:?}",
            logs(&tb),
        );

        let rb = backend_hdl(Engine::Reference);
        rb.process_file(&uri, &src, Some(2));
        // Parity is compared on a **fresh** twin backend with a single kick:
        // `CapturingClient::publish_diagnostics` accumulates (it pushes, and
        // `errwarn` reads every entry for the URI), so the 3-kick backend above
        // would report each warning 6× against the reference's 2×.  The
        // ownership loop above is what needed the repeated kicks.
        let pb = backend_hdl(Engine::Twin);
        pb.process_file(&uri, &src, Some(2));
        assert_eq!(
            errwarn(&pb, &uri),
            errwarn(&rb, &uri),
            "{fixture} diverged from the reference",
        );
        if must_warn {
            // Without this the parity assertion above is satisfied by two empty
            // sets — exactly the blind spot the removed gate traded against.
            assert!(
                !errwarn(&rb, &uri).is_empty(),
                "{fixture} must carry check warnings for this test to see under-reporting",
            );
        }
    }
}

// ── Fallback-class set, and the observation surfaces the gate removal exposed ──

/// The fallback set is **exactly** the documented one — new classes must be a
/// deliberate act.
///
/// Two independent pins, because either alone is escapable (2026-09-30 R2):
///
/// 1. **Static, against the producer**: every string literal `src/lib.rs` passes
///    as the class argument of `note_twin_fallback`, plus the three literals the
///    dynamic `decline` variable can take, must appear in [`KNOWN`].  The corpus
///    walk below can only see classes that actually fire on `examples/**`, so a
///    new call site that never fires there used to be invisible — the gap this
///    test's own header claimed to have closed.  The literal scan closes it for
///    the shapes the producer uses today (any call whose class argument is a
///    literal, multi-line included); a producer refactor that hides the literal
///    makes the `>= 7` canary red instead of silently weakening the pin.
/// 2. **Corpus**: every class observed while walking `examples/**` must be in
///    [`KNOWN`], and the observed set is exactly the documented one — anything
///    else means the engine-ownership picture moved.
#[test]
fn twin_fallback_classes_are_exactly_the_known_set() {
    /// Every class `src/lib.rs` emits today.  `hdl-check-gate` was dropped here
    /// on 2026-09-30: production has had no call site since 2026-09-23, so
    /// keeping it in the permit list could only let a silent re-introduction
    /// pass — the negative pin in
    /// `twin_hdl_gate_removed_clean_module_files_stay_twin_owned` still guards
    /// that class explicitly.  Adding a call site means editing this list on
    /// purpose; the static pin below enforces it.
    const KNOWN: &[&str] = &[
        "cross-file",
        "untrusted-error",
        "symbol-defined-in-another-file",
        "error-state-with-println",
        "prelude-unavailable",
        "resident-unavailable",
        "prelude-prime-failed",
        "observe-failed",
        "no-document-id",
        "no-parse-result",
    ];
    // ── 1. static pin against the producer ──
    let lib_src = include_str!("../src/lib.rs");
    let needle = "note_twin_fallback(";
    let mut literal_classes: Vec<String> = Vec::new();
    for (pos, pat) in lib_src.match_indices(needle) {
        // The class argument follows the first comma.  A window (not a line) so
        // multi-line call sites are seen; non-literal arguments are skipped —
        // the dynamic `decline` values are covered by the explicit list below.
        let rest = &lib_src[pos + pat.len()..];
        let Some(comma) = rest.find(',') else { continue };
        let arg = rest[comma + 1..].trim_start();
        let Some(arg) = arg.strip_prefix('"') else { continue };
        if let Some(end) = arg.find('"') {
            literal_classes.push(arg[..end].to_string());
        }
    }
    assert!(
        literal_classes.len() >= 7,
        "static scan of src/lib.rs found only {literal_classes:?} — if the call sites \
         were reformatted, update this scan rather than lowering the bound",
    );
    for class in &literal_classes {
        assert!(
            KNOWN.contains(&class.as_str()),
            "src/lib.rs emits `{class}` but KNOWN lacks it",
        );
    }
    // The dynamic `decline` variable (`src/lib.rs` `twin_elaborate`) forwards one
    // of three literals; those are assignments rather than call arguments, so the
    // scan above cannot see them.
    for class in ["resident-unavailable", "prelude-prime-failed", "observe-failed"] {
        assert!(
            KNOWN.contains(&class),
            "dynamic `decline` value `{class}` missing from KNOWN",
        );
    }
    fn collect(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        let Ok(rd) = std::fs::read_dir(dir) else { return };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                collect(&p, out);
            } else if p.extension().map(|e| e == "typort").unwrap_or(false) {
                out.push(p);
            }
        }
    }
    let mut files = Vec::new();
    collect(std::path::Path::new("examples"), &mut files);
    files.sort();
    assert!(files.len() >= 30, "expected the examples tree, found {}", files.len());

    let mut seen: Vec<String> = Vec::new();
    for (i, path) in files.iter().enumerate() {
        let Ok(src) = std::fs::read_to_string(path) else { continue };
        let uri = Url::parse(&format!("file:///ex_cls_{i}.typort")).unwrap();
        let tb = backend_hdl(Engine::Twin);
        tb.process_file(&uri, &src, Some(1));
        if let Some(reason) = tb.twin_fallback_reason(uri.as_str()) {
            let class = reason.split([' ', '(']).next().unwrap_or("").to_string();
            assert!(
                KNOWN.contains(&class.as_str()),
                "{} fell back with an unknown class `{class}` (reason: {reason})",
                path.display(),
            );
            seen.push(class);
        }
    }
    // The corpus exercises exactly one class today; anything else means the
    // engine-ownership picture moved and this test's KNOWN list needs a look.
    assert_eq!(
        seen,
        vec!["untrusted-error".to_string()],
        "expected only untrusted-error on the corpus, saw {seen:?}",
    );
}

/// `goto_definition` on a twin-owned file must agree with the reference at
/// **every** offset of a source that exercises a local, a global def, a
/// constructor and a field projection.
///
/// This is the surface the HDL-gate removal exposed: while 22 of 30 example
/// files were demoted, goto/references/rename for them were served by the
/// reference engine, so no test could see twin-side differences.  See
/// [`twin_field_projection_def_span_is_known_degraded`] for the one difference
/// that is expected and deliberately pinned.
#[test]
fn twin_goto_definition_matches_reference_on_owned_file() {
    let src = "struct P {\n    x: Nat\n    y: Nat\n}\n\ndef get(p: P): Nat = p.x\n\ndef use(p: P): Nat = get p\n";
    let uri = Url::parse("file:///twin_goto_owned.typort").unwrap();

    let rb = backend(Engine::Reference);
    rb.process_file(&uri, src, Some(1));
    let tb = backend(Engine::Twin);
    tb.process_file(&uri, src, Some(1));
    assert!(
        tb.twin_tables.contains_key(uri.as_str()),
        "fixture must be twin-owned: {:?}",
        tb.twin_fallback_reason(uri.as_str()),
    );

    fn summary(
        b: &Arc<Backend<CapturingClient>>,
        uri: &Url,
        off: usize,
    ) -> Option<(String, u32, u32)> {
        match b.goto_definition_at(uri, off)? {
            lsp_types::GotoDefinitionResponse::Scalar(loc) => Some((
                loc.uri.to_string(),
                loc.range.start.line * 10_000 + loc.range.start.character,
                loc.range.end.line * 10_000 + loc.range.end.character,
            )),
            other => Some((format!("{other:?}"), 0, 0)),
        }
    }

    // The field-projection token is the one offset where the twin is *known* to
    // differ (its `def_span` degrades to the use site); that gap has its own
    // pinned test below, so it is skipped here rather than papered over.
    let field_token = src.rfind(".x").unwrap() + 1;

    let mut compared = 0usize;
    for off in 0..src.len() {
        if !src.is_char_boundary(off) || off == field_token {
            continue;
        }
        let (t, r) = (summary(&tb, &uri, off), summary(&rb, &uri, off));
        assert_eq!(
            t, r,
            "goto diverged at offset {off} ({:?}):\n  twin: {t:?}\n  ref : {r:?}",
            &src[off.saturating_sub(6)..(off + 6).min(src.len())],
        );
        if r.is_some() {
            compared += 1;
        }
    }
    assert!(compared > 0, "no offset resolved to a definition — test is vacuous");
    // Sanity: the skipped offset really is a divergence, otherwise the skip is
    // hiding nothing and the dedicated test below is stale.
    assert_ne!(
        summary(&tb, &uri, field_token),
        summary(&rb, &uri, field_token),
        "the field token no longer diverges — drop the skip and this comment",
    );
}

/// **Known degradation, deliberately pinned**: for a field projection `p.x` the
/// twin records `def_span == span` (the use-site token), because its term/value
/// representation drops binder spans — `Tm::Pi(&str, …)` / `SumDataV { name:
/// &str, … }` against the reference's `Span<SmolStr>` carriers.
///
/// Consequences on a twin-owned file: F12 on `p.x` lands on the cursor instead
/// of the field declaration, and references/rename anchored at the field
/// declaration cannot see its uses.  Fixing it means threading spans through
/// the twin's `Tm`/`SumDataV`/`SumParamV`, which is a representation change
/// across the whole machine — tracked, not done here.  This test exists so the
/// gap is measurable and so a fix shows up as a failure that must update it.
#[test]
fn twin_field_projection_def_span_is_known_degraded() {
    let src = "struct P {\n    x: Nat\n}\n\ndef get(p: P): Nat = p.x\n";
    let uri = Url::parse("file:///twin_field_def_span.typort").unwrap();
    let use_off = src.rfind(".x").unwrap() + 1;

    let rb = backend(Engine::Reference);
    rb.process_file(&uri, src, Some(1));
    let (r_span, r_def, _) = rb.resolved_hover_entry(uri.as_str(), use_off).expect("ref field hover");

    let tb = backend(Engine::Twin);
    tb.process_file(&uri, src, Some(1));
    let (t_span, t_def, _) = tb.resolved_hover_entry(uri.as_str(), use_off).expect("twin field hover");

    // Both engines agree on the *use-site* span (hover range is identical).
    assert_eq!(
        (t_span.start_offset, t_span.end_offset),
        (r_span.start_offset, r_span.end_offset),
        "use-site spans must agree",
    );
    // The reference points at the field's declaration token...
    assert_ne!(
        (r_def.start_offset, r_def.end_offset),
        (r_span.start_offset, r_span.end_offset),
        "reference must resolve the field to its declaration",
    );
    // ...the twin points at the use site (the pinned degradation).
    assert_eq!(
        (t_def.start_offset, t_def.end_offset),
        (t_span.start_offset, t_span.end_offset),
        "twin field def_span is no longer degraded — update this test (good news: \
         goto/references/rename on field projections should now work)",
    );
}

/// **Full-diagnostic** parity — INFORMATION (println rendering) included — on
/// the proof examples.
///
/// Every other parity assertion in this file goes through `errwarn`, which
/// filters to ERROR|WARNING on purpose ("Information is allowed to differ").
/// That left the *rendered values* of `println` completely unchecked, and the
/// 2026-09-23 tooling fix (`l13bench --file` now parses the user file with the
/// prelude's accumulated macros) surfaced exactly such a difference:
///
/// ```text
/// l13bench --file examples/adder_proof.typort --with-prelude core
///   → NF-DIVERGE basic=26307 fast=26357      (stable across --rounds)
/// l13bench --file examples/theorem_proving.typort --with-prelude core
///   → nf=42                                   (identical)
/// ```
///
/// Both engines' `tm_size` walk the same term shapes, so the 50-node gap is a
/// difference in the quoted normal form, not a metric artifact.  This test
/// pins the user-visible half of it: what `println` actually prints.
#[test]
fn twin_information_diagnostics_match_reference_on_proof_examples() {
    /// (severity, message) of the **last** publish for `uri`.
    fn last_diags(
        b: &Arc<Backend<CapturingClient>>,
        uri: &Url,
    ) -> Vec<(Option<lsp_types::DiagnosticSeverity>, String)> {
        let d = b.client.diagnostics.lock().unwrap();
        match d.iter().filter(|(u, _, _)| u == uri).last() {
            Some((_, ds, _)) => ds.iter().map(|d| (d.severity, d.message.clone())).collect(),
            None => Vec::new(),
        }
    }
    let info_only = |v: Vec<(Option<lsp_types::DiagnosticSeverity>, String)>| -> Vec<String> {
        v.into_iter()
            .filter(|(s, _)| *s == Some(lsp_types::DiagnosticSeverity::INFORMATION))
            .map(|(_, m)| m)
            .collect()
    };

    for (i, fixture) in [
        "examples/theorem_proving.typort",
        "examples/adder_proof.typort",
    ]
    .into_iter()
    .enumerate()
    {
        let src = std::fs::read_to_string(fixture).unwrap_or_else(|_| panic!("{fixture}"));
        let uri = Url::parse(&format!("file:///twin_info_{i}.typort")).unwrap();
        let tb = backend_hdl(Engine::Twin);
        tb.process_file(&uri, &src, Some(1));
        let rb = backend_hdl(Engine::Reference);
        rb.process_file(&uri, &src, Some(1));

        let (t, r) = (info_only(last_diags(&tb, &uri)), info_only(last_diags(&rb, &uri)));
        // Non-vacuity: the fixture must actually print something, otherwise the
        // comparison below is two empty vectors.
        assert!(
            !r.is_empty(),
            "{fixture}: fixture produced no INFORMATION rows — test is vacuous",
        );
        assert_eq!(t, r, "{fixture}: println rendering diverged");
    }
}

