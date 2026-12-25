//! L13a 作为 LSP 引擎（Engine::L13a）的端到端测试：诊断 / hover / goto /
//! inlay / completion 都走 Backend 的真实请求路径。

use std::sync::{Arc, Mutex};

use lsp_types::*;
use crate::client::ClientLike;
use crate::{Backend, Engine, offset_to_position, position_to_offset};

#[derive(Default)]
struct CapturingClient {
    diagnostics: Mutex<Vec<(Url, Vec<Diagnostic>, Option<i32>)>>,
}

impl ClientLike for CapturingClient {
    fn publish_diagnostics(&self, uri: Url, diagnostics: Vec<Diagnostic>, version: Option<i32>) {
        self.diagnostics.lock().unwrap().push((uri, diagnostics, version));
    }
    fn show_message(&self, _typ: MessageType, _message: String) {}
    fn log_message(&self, _typ: MessageType, _message: String) {}
}

fn new_l13a_backend() -> Arc<Backend<CapturingClient>> {
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude_skip_hdl();
    b
}

fn latest_diags(b: &Arc<Backend<CapturingClient>>, uri: &Url) -> Vec<Diagnostic> {
    b.client
        .diagnostics
        .lock()
        .unwrap()
        .iter()
        .rev()
        .find(|(u, _, _)| u == uri)
        .map(|(_, d, _)| d.clone())
        .unwrap_or_default()
}

#[test]
fn l13a_engine_hover_goto_inlay_completion() {
    let b = new_l13a_backend();
    let uri = Url::parse("file:///l13a_ok.typort").unwrap();
    let src = concat!(
        "enum MyNat {\n",
        "    zero\n",
        "    succ(x: MyNat)\n",
        "}\n",
        "def foo : String = \"x\"\n",
        "def bar : String = foo\n",
        "def p : MyNat = MyNat.zero\n",
        "def f = let x = \"a\"; x\n",
        "println bar\n",
    );
    b.process_file(&uri, src, Some(1));
    let diags = latest_diags(&b, &uri);
    assert!(
        !diags.iter().any(|d| d.severity == Some(DiagnosticSeverity::ERROR)),
        "unexpected errors: {:?}",
        diags.iter().map(|d| &d.message).collect::<Vec<_>>()
    );
    assert!(
        diags.iter().any(|d| d.severity == Some(DiagnosticSeverity::INFORMATION)),
        "println 应发布 INFORMATION 诊断: {:?}",
        diags.iter().map(|d| (&d.message, d.severity)).collect::<Vec<_>>()
    );

    let foo_def = src.find("foo").unwrap();
    let foo_use = src.rfind("foo").unwrap();
    assert_eq!(b.hover_type_at(uri.as_str(), foo_use).as_deref(), Some("String"));
    let entry = b.resolved_hover_entry(uri.as_str(), foo_use).expect("hover entry");
    assert_eq!(entry.1.start_offset as usize, foo_def);
    let hover = b
        .hover_at(&uri, offset_to_position(foo_use, &b.document_map.get(uri.as_str()).unwrap()).unwrap())
        .expect("hover response");
    match hover.contents {
        HoverContents::Markup(m) => assert!(m.value.starts_with("```typort\nfoo : "), "hover markdown: {}", m.value),
        _ => panic!("expected markdown hover"),
    }

    let gd = b.goto_definition_at(&uri, foo_use).expect("goto");
    match gd {
        GotoDefinitionResponse::Scalar(loc) => {
            assert_eq!(loc.uri, uri);
            assert_eq!(loc.range.start.line as usize, src[..foo_def].matches('\n').count());
        }
        other => panic!("unexpected goto response: {other:?}"),
    }

    let rope = b.document_map.get(uri.as_str()).unwrap().clone();
    let hints = b.inlay_hint_at(&uri).expect("inlay");
    let binder_end = src.find("let x").unwrap() + "let x".len();
    let pos = offset_to_position(binder_end, &rope).unwrap();
    assert!(
        hints.iter().any(|h| h.position == pos && matches!(&h.label, InlayHintLabel::String(s) if s == ": String")),
        "unannotated let 应推 : String inlay: {:?}",
        hints.iter().map(|h| (h.position, &h.label)).collect::<Vec<_>>()
    );

    let zero_use = src.find("MyNat.zero").unwrap() + "MyNat.".len();
    let pos = offset_to_position(zero_use, &rope).unwrap();
    let params = CompletionParams {
        text_document_position: TextDocumentPositionParams {
            text_document: TextDocumentIdentifier { uri: uri.clone() },
            position: pos,
        },
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
        context: None,
    };
    let comp = b.completion_at(params).expect("completion").expect("response");
    let labels: Vec<String> = match comp {
        CompletionResponse::Array(items) => items.into_iter().map(|i| i.label).collect(),
        CompletionResponse::List(list) => list.items.into_iter().map(|i| i.label).collect(),
    };
    assert!(labels.iter().any(|l| l == "zero"), "completion: {labels:?}");
    assert!(labels.iter().any(|l| l == "succ"), "completion: {labels:?}");
}

#[test]
fn l13a_engine_error_diagnostics_continue_after_failure() {
    let b = new_l13a_backend();
    let uri = Url::parse("file:///l13a_err.typort").unwrap();
    let src = concat!(
        "enum MyNat {\n",
        "    zero\n",
        "}\n",
        "def bad : MyNat = \"oops\"\n",
        "def good : MyNat = MyNat.zero\n",
        "println good\n",
    );
    b.process_file(&uri, src, Some(1));
    let diags = latest_diags(&b, &uri);
    assert!(
        diags.iter().any(|d| d.severity == Some(DiagnosticSeverity::ERROR) && !d.message.is_empty()),
        "应发布类型错误: {:?}",
        diags.iter().map(|d| (&d.message, d.severity)).collect::<Vec<_>>()
    );
    assert!(
        diags.iter().any(|d| d.severity == Some(DiagnosticSeverity::INFORMATION)),
        "失败后仍应继续处理 println: {:?}",
        diags.iter().map(|d| (&d.message, d.severity)).collect::<Vec<_>>()
    );
    let good_use = src.find("println good").unwrap() + "println ".len();
    assert!(b.hover_type_at(uri.as_str(), good_use).is_some());
}


#[test]
fn l13a_engine_macro_exports_do_not_leak_to_unrelated_or_closed_files() {
    let b = new_l13a_backend();
    let uri_a = Url::parse("file:///macro_a.typort").unwrap();
    let uri_b = Url::parse("file:///macro_b.typort").unwrap();
    let src_a = "#[macro_export]\nmacro_rules leakM {\n    () => { zero }\n}\n";
    b.process_file(&uri_a, src_a, Some(1));
    let src_b = "def y : Nat = leakM\n";
    b.process_file(&uri_b, src_b, Some(1));
    let diags_b = latest_diags(&b, &uri_b);
    assert!(
        diags_b.iter().any(|d| d.severity == Some(DiagnosticSeverity::ERROR)),
        "File B must NOT see File A's unimported macro, but got diags: {:?}",
        diags_b
    );
    // Edit File A to remove the macro and close it; File B must still not resolve it.
    b.process_file(&uri_a, "def unrelated : Nat = zero\n", Some(2));
    b.remove_file(&uri_a);
    b.process_file(&uri_b, src_b, Some(2));
    let diags_b2 = latest_diags(&b, &uri_b);
    assert!(diags_b2.iter().any(|d| d.severity == Some(DiagnosticSeverity::ERROR)));
}

#[test]
fn l13a_engine_full_prelude_supports_hdl_types() {
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    b.load_prelude();
    let uri = Url::parse("file:///l13a_full.typort").unwrap();
    let src = "def id8(x: UInt[8]): UInt[8] = x\n";
    b.process_file(&uri, src, Some(1));
    let diags = latest_diags(&b, &uri);
    assert!(
        !diags.iter().any(|d| d.severity == Some(DiagnosticSeverity::ERROR)),
        "unexpected errors: {:?}",
        diags.iter().map(|d| &d.message).collect::<Vec<_>>()
    );
    let u_use = src.find("UInt").unwrap();
    let entry = b.resolved_hover_entry(uri.as_str(), u_use).expect("prelude type hover");
    assert!(entry.1.path_id != 0 && entry.1.end_offset > entry.1.start_offset);
    let def_uri = b.document_id.iter().find(|e| *e.value() == entry.1.path_id).map(|e| e.key().clone());
    assert!(def_uri.map_or(false, |u| u.starts_with("builtin:///")), "def should point into builtin prelude");
}

/// match 分支体多错误汇总：两个分支体都类型错时，两条都要成为独立 ERROR
/// 诊断（首条经 Err、其余经 accumulated_errors），且各自指向自己的分支体 span。
#[test]
fn l13a_engine_match_branch_errors_are_all_reported() {
    let b = new_l13a_backend();
    let uri = Url::parse("file:///l13a_match_branch_multi_err.typort").unwrap();
    let src = concat!(
        "def bad(n: Nat): Nat =\n",
        "    match n {\n",
        "        case zero => \"zero\"\n",
        "        case succ(k) => \"succ\"\n",
        "    }\n",
    );
    b.process_file(&uri, src, Some(1));
    let diags = latest_diags(&b, &uri);
    let errs: Vec<&Diagnostic> = diags
        .iter()
        .filter(|d| {
            d.severity == Some(DiagnosticSeverity::ERROR) && d.message.contains("can't unify")
        })
        .collect();
    assert_eq!(
        errs.len(),
        2,
        "两个分支体的类型错误都应发布独立诊断: {:?}",
        diags
            .iter()
            .map(|d| (&d.message, d.severity, &d.range))
            .collect::<Vec<_>>()
    );
    assert_ne!(errs[0].range, errs[1].range, "两条诊断应分别指向各自的分支体");
}
/// L13a 默认引擎的 canonical quickfix 接线：未解源码洞的 ERROR 诊断带
/// data id，quickfix_map 里有同一 id 的闭包，调用后能拿到候选（L13 同款）。
#[test]
fn l13a_engine_unsolved_hole_quickfix_wiring() {
    let b = Backend::new_with_engine(CapturingClient::default(), Engine::L13a);
    let uri = Url::parse("file:///l13a_quickfix_engine.typort").unwrap();
    let src = "enum Nat {\n    zero\n    succ(x: Nat)\n}\n\ndef bad : Nat = _\n";
    b.process_file(&uri, src, Some(1));
    let diags = latest_diags(&b, &uri);
    let diag = diags
        .iter()
        .find(|d| d.message.contains("find unsolved meta"))
        .unwrap_or_else(|| {
            panic!(
                "no unsolved-hole diagnostic: {:?}",
                diags.iter().map(|d| &d.message).collect::<Vec<_>>()
            )
        });
    let id = diag
        .data
        .as_ref()
        .and_then(|v| v.as_str())
        .expect("unsolved-hole diagnostic must carry a quickfix id");
    let candidates: Vec<String> = b
        .quickfix_map
        .get(uri.as_str())
        .and_then(|m| {
            m.value()
                .get(id)
                .map(|fs| fs.iter().filter_map(|f| f()).collect())
        })
        .unwrap_or_default();
    assert_eq!(candidates, vec!["zero".to_string()]);
}

/// 错误 span 归因回归（Engine::L13a 端到端）：诊断下划线钉在出错的子表达式上，
/// 不是 0 宽 / 整个声明 / union 整段。
///
/// - 未解 hole → `_`（L13 `Raw::Hole(Span)` 的 meta_spans；此前回退到 def 名）;
/// - 「expected universe」→ 注解本身（此前回退到 def 名 / 整条 let）;
/// - 非穷尽 match → scrutinee（此前是 scrutinee ∪ pattern 的 union）;
/// - 非函数应用 → 被调函数（此前是 union 整个 App）;
/// - 缺失字段投影 → 字段名 token（此前是 union 整个 Obj）。
#[test]
fn l13a_engine_error_spans_anchor_at_faulting_subexpression() {
    let b = new_l13a_backend();
    // (name, src, diagnostic message needle, expected source slice)
    let cases: [(&str, &str, &str, &str); 6] = [
        ("hole", "def bad : Nat = _\n", "find unsolved meta", "_"),
        ("universe", "def bad : 0 = zero\n", "expected universe", "0"),
        (
            "non_exhaustive",
            "def bad (n : Nat): Nat = match n { case zero => zero }\n",
            "match 不完整",
            "n",
        ),
        ("app_non_fun", "def bad : Nat = zero 1\n", "can\u{27}t unify", "zero"),
        ("obj_missing", "def bad : Nat = Nat.nope\n", "cannot project field", "nope"),
        (
            "let_universe",
            "def bad : Nat = let x : 0 = zero; zero\n",
            "expected universe",
            "0",
        ),
    ];
    for (i, (name, src, needle, expected)) in cases.iter().enumerate() {
        let uri = Url::parse(&format!("file:///l13a_error_span_{i}_{name}.typort")).unwrap();
        b.process_file(&uri, src, Some(1));
        let diags = latest_diags(&b, &uri);
        let d = diags
            .iter()
            .find(|d| d.severity == Some(DiagnosticSeverity::ERROR) && d.message.contains(needle))
            .unwrap_or_else(|| {
                panic!(
                    "{name}: no ERROR containing {needle:?}; diagnostics: {:?}",
                    diags.iter().map(|d| (&d.message, &d.range)).collect::<Vec<_>>()
                )
            });
        let rope = ropey::Rope::from_str(src);
        let start = position_to_offset(d.range.start, &rope).unwrap();
        let end = position_to_offset(d.range.end, &rope).unwrap();
        assert_eq!(
            &src[start..end],
            *expected,
            "{name}: diagnostic should underline {expected:?}, range={:?}",
            d.range
        );
    }
}
