//! L13a 引擎侧 LSP 观察面测试（对齐 L13 的 hover / completion / inlay
//! 覆盖 + 公开单通道 API）。以 `cargo test --features l13a --lib` 运行。

use super::surface::SurfaceQuery;
use super::*;

fn with_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap()
}

fn at(src: &str, needle: &str, nth: usize) -> usize {
    src.match_indices(needle)
        .nth(nth)
        .unwrap_or_else(|| panic!("源里找不到第 {nth} 个 {needle:?}"))
        .0
}

fn run_surface(src: &str) -> (String, surface::LspSurface) {
    let s = src.to_owned();
    with_stack(move || run_with_surface(&s, 0).expect("surface run"))
}

fn hover_at(s: &surface::LspSurface, src: &str, off: usize) -> (String, String) {
    let e = s
        .hover_entry_at(0, off)
        .unwrap_or_else(|| panic!("offset {off} ({:?}) 无 hover 条目", &src[off..(off + 8).min(src.len())]));
    let def = &src[e.1.start_offset as usize..e.1.end_offset as usize];
    (e.2.clone(), def.to_owned())
}

#[test]
fn surface_api_default_run_unchanged_and_snapshot_complete() {
    with_stack(|| {
        let src = "def foo : String = \"x\"\ndef bar : String = foo\nprintln bar\n";
        let plain = run(src, 0).expect("run");
        let (out, s) = run_with_surface(src, 0).expect("surface");
        assert_eq!(out, plain);
        let def_off = at(src, "foo", 0);
        let use_off = at(src, "foo", 1);
        let (dt, ddef) = hover_at(&s, src, def_off);
        assert_eq!(dt, "String");
        assert_eq!(ddef, "foo");
        let (ut, udef) = hover_at(&s, src, use_off);
        assert_eq!(ut, "String");
        assert_eq!(udef, "foo");
        assert!(s.hover_entry_at(1, use_off).is_none(), "别的 path 一律 miss");
        assert_eq!(s.println_spans.len(), 1);
        assert_eq!(s.println_spans[0].1, "x");
    });
}

#[test]
fn surface_query_is_lazy_and_filters_channels() {
    with_stack(|| {
        let src = "def q = \"y\"\n";
        let (_, full) = run_with_surface(src, 0).expect("full");
        assert!(
            full.inlay_hint.iter().any(|(_, l)| l == ": String"),
            "无返回类型注解的 def 应推 inlay: {:?}",
            full.inlay_hint
        );
        let name_end = (at(src, "q", 0) + 1) as u32;
        let q = SurfaceQuery::view(name_end as usize, 0, name_end);
        let (_, view) = run_with_surface_query(src, 0, q).expect("view");
        assert!(view.inlay_hint.iter().any(|(p, l)| *p <= name_end && l == ": String"));
        let q_far = SurfaceQuery::view(0, 1 << 20, (1 << 20) + 10);
        let (_, far) = run_with_surface_query(src, 0, q_far).expect("far");
        assert!(far.inlay_hint.is_empty(), "视口外不应渲染 inlay: {:?}", far.inlay_hint);

        let src2 = "def foo : String = \"x\"\ndef bar : String = foo\n";
        let use_off = at(src2, "foo", 1);
        let (_, one) = run_with_surface_at(src2, 0, use_off).expect("at");
        assert_eq!(one.hover.len(), 1, "只应命中光标处条目: {:?}", one.hover);
        assert_eq!(one.hover_entry_at(0, use_off).unwrap().2, "String");
        let (_, all) = run_with_surface(src2, 0).expect("all");
        assert_eq!(&one.hover[0], all.hover_entry_at(0, use_off).unwrap());
    });
}

#[test]
fn infer_public_lsp_surface_api_mirrors_l13() {
    with_stack(|| {
        let src = "enum Nat {\n    zero\n}\ndef f = let x = \"a\"; x\n";
        let ast = parser::parser_with_span(&preprocess(src), 0).expect("parse");
        let mut infer = Infer::new();
        infer.lsp_collect = true;
        let mut cxt = Cxt::new(&infer);
        for d in ast {
            let (_, _, nc) = infer.infer(&cxt, d).expect("infer");
            cxt = nc;
        }
        let snap = infer.lsp_surface();
        assert_eq!(infer.lsp_hover(), snap.hover);
        assert_eq!(infer.lsp_completion(), snap.completion);
        assert_eq!(infer.lsp_inlay(), snap.inlay_hint);
        assert_eq!(infer.println_spans(), snap.println_spans);
        assert!(!snap.is_empty(), "采集开启时应产出观察条目");
        let def_f = at(src, "def f", 0) + 4;
        assert!(infer.hover_entry_at(0, def_f).is_some(), "def f 定义处应有 hover");

        infer.set_surface_query(SurfaceQuery::hover_only(usize::MAX));
        infer.clear_observation_tables();
        assert!(infer.lsp_hover().is_empty(), "clear 后 hover 表应清空");
        assert!(infer.lsp_completion().is_empty(), "clear 后 completion 表应清空");
        assert!(infer.lsp_inlay().is_empty(), "clear 后 inlay 表应清空");
    });
}

#[test]
fn pattern_constructor_and_binder_hover() {
    with_stack(|| {
        let src = concat!(
            "enum Nat {\n",
            "    zero\n",
            "    succ(x: Nat)\n",
            "}\n",
            "def g(n: Nat): Nat =\n",
            "    match n {\n",
            "        case zero => n\n",
            "        case succ(m) => m\n",
            "    }\n",
        );
        let (_, s) = run_surface(src);
        let zero_decl = at(src, "zero", 0);
        let zero_pat = at(src, "zero", 1);
        let succ_decl = at(src, "succ", 0);
        let succ_pat = at(src, "succ", 1);
        let m_pat = at(src, "case succ(m)", 0) + "case succ(".len();
        let m_use = at(src, "=> m", 0) + "=> ".len();

        let (zt, zd) = hover_at(&s, src, zero_pat);
        assert_eq!(zt, "0", "模式构造子 hover: {zt}");
        assert_eq!(zd, "zero", "def_span 应指向 enum 声明的 case");
        assert_eq!(
            (s.hover_entry_at(0, zero_pat).unwrap().1.start_offset as usize),
            zero_decl
        );
        let (st, sd) = hover_at(&s, src, succ_pat);
        assert!(st.contains("Nat"), "参数化构造子应给 Π 签名: {st}");
        assert_eq!(sd, "succ");
        assert_eq!(
            (s.hover_entry_at(0, succ_pat).unwrap().1.start_offset as usize),
            succ_decl
        );
        let (mt, md) = hover_at(&s, src, m_pat);
        assert_eq!(mt, "Nat", "模式变量定义处 hover = 其类型");
        assert_eq!(md, "m");
        let (mut_, _) = hover_at(&s, src, m_use);
        assert_eq!(mut_, "Nat");
    });
}

#[test]
fn qualified_constructor_hover_and_completion() {
    with_stack(|| {
        let src = concat!(
            "enum Nat {\n",
            "    zero\n",
            "    succ(x: Nat)\n",
            "}\n",
            "def q : Nat = Nat.zero\n",
        );
        let (_, s) = run_surface(src);
        let decl_zero = at(src, "zero", 0);
        let use_zero = at(src, "Nat.zero", 0);
        let e = s.hover_entry_at(0, use_zero).expect("限定构造子应有 hover");
        assert_eq!(e.2, "0", "限定构造子 hover 应显示十进制: {:?}", e.2);
        assert_eq!(e.1.start_offset as usize, decl_zero);
        let (_, s2) = run_surface(src);
        assert!(
            s2.completion.iter().any(|(_, n)| n == "zero"),
            "Nat. 的补全候选应含 zero: {:?}",
            s2.completion
        );
    });
}

#[test]
fn struct_member_hover_and_field_completion() {
    with_stack(|| {
        let src = concat!(
            "enum Nat {\n",
            "    zero\n",
            "}\n",
            "struct Point {\n",
            "    x: Nat\n",
            "    y: Nat\n",
            "}\n",
            "def p : Point = Point.mk zero zero\n",
            "def q : Nat = p.x\n",
        );
        let (_, s) = run_surface(src);
        let field_x = at(src, "x", 0);
        let member_x = at(src, "x", 1);
        let (t, def) = hover_at(&s, src, member_x);
        assert_eq!(t, "Nat");
        assert_eq!(def, "x");
        assert_eq!(
            s.hover_entry_at(0, member_x).unwrap().1.start_offset as usize,
            field_x,
            "成员 hover 的 def_span 应指向 struct 字段声明"
        );
        let recv = at(src, "p.x", 0) + 2;
        let _ = recv;
        let names: Vec<&str> = s.completion.iter().map(|(_, n)| n.as_str()).collect();
        assert!(names.contains(&"x") && names.contains(&"y"), "字段补全: {names:?}");
    });
}

#[test]
fn trait_method_hover_completion_and_impl_hover() {
    with_stack(|| {
        let src = concat!(
            "enum Nat {\n",
            "    zero\n",
            "    succ(x: Nat)\n",
            "}\n",
            "trait Show {\n",
            "    def show: String\n",
            "}\n",
            "impl Show for Nat {\n",
            "    def show: String = \"n\"\n",
            "}\n",
            "def r : String = (Nat.zero).show\n",
        );
        let (_, s) = run_surface(src);
        let trait_show = at(src, "show", 0);
        let trait_name_use = at(src, "impl Show", 0) + "impl ".len();
        let trait_name_decl = at(src, "trait Show", 0) + "trait ".len();
        let impl_show = at(src, "show", 1);
        let use_show = at(src, "show", 2);

        let et = s
            .hover_entry_at(0, trait_name_use)
            .expect("impl 头的 trait 名使用处应有 hover");
        assert_eq!(
            et.1.start_offset as usize, trait_name_decl,
            "impl 头的 trait 名应指向 trait 声明（不得 jump-to-self）: {:?}",
            et
        );

        let e = s.hover_entry_at(0, use_show).expect("trait 方法使用处应有 hover");
        assert!(e.2.contains("String") && e.2.contains("this"), "方法 hover: {:?}", e.2);
        assert_eq!(e.1.start_offset as usize, trait_show, "def_span 应指向 trait 方法声明");

        let ei = s.hover_entry_at(0, impl_show).expect("impl 方法名应有 hover");
        assert_eq!(ei.1.start_offset as usize, trait_show, "impl 方法名指向 trait 方法");

        assert!(
            s.completion.iter().any(|(_, n)| n == "show"),
            "接收者补全应含 trait 方法: {:?}",
            s.completion
        );
    });
}

#[test]
fn let_binder_hover_and_unannotated_inlay() {
    with_stack(|| {
        let src = "def f = let x = \"a\"; x\n";
        let (_, s) = run_surface(src);
        let binder = at(src, "x", 0);
        let use_x = at(src, "x", 1);
        let (t, def) = hover_at(&s, src, binder);
        assert_eq!(t, "String");
        assert_eq!(def, "x");
        assert_eq!(
            s.hover_entry_at(0, use_x).unwrap().1.start_offset as usize,
            binder
        );
        let x_end = (binder + 1) as u32;
        assert!(
            s.inlay_hint.iter().any(|(o, l)| *o == x_end && l == ": String"),
            "无注解 let 应推 inlay: {:?}",
            s.inlay_hint
        );
    });
}

#[test]
fn destructuring_let_inlay_anchors_at_pattern_end() {
    with_stack(|| {
        let src = concat!(
            "enum Nat {\n",
            "    zero\n",
            "}\n",
            "struct Tuple2[A, B] {\n",
            "    _1: A\n",
            "    _2: B\n",
            "}\n",
            "def f: Nat =\n",
            "    let (a, b) = (zero, zero);\n",
            "    a\n",
        );
        let (_, s) = run_surface(src);
        let pat = at(src, "(a, b) =", 0);
        let pat_end = (pat + "(a, b)".len()) as u32;
        let let_end = (at(src, "let", 0) + "let".len()) as u32;
        assert!(
            s.inlay_hint.iter().any(|(o, l)| *o == pat_end && l == ": Tuple2[Nat, Nat]"),
            "解构 let 的类型 inlay 应锚定在模式尾: {:?}",
            s.inlay_hint
        );
        assert!(
            !s.inlay_hint.iter().any(|(o, _)| *o == let_end),
            "解构 let 不应把 inlay 挂到 let 后面: {:?}",
            s.inlay_hint
        );
        assert!(
            s.hover_entry_at(0, at(src, "let", 0)).is_none(),
            "合成的解构绑定不应在 let 关键字上产生 hover"
        );
    });
}

#[test]
fn tuple_element_hover_is_most_specific() {
    with_stack(|| {
        let src = concat!(
            "enum Nat {\n",
            "    zero\n",
            "}\n",
            "struct Tuple2[A, B] {\n",
            "    _1: A\n",
            "    _2: B\n",
            "}\n",
            "def p : Tuple2[Nat, Nat] = (zero, zero)\n",
        );
        let (_, s) = run_surface(src);
        let tup = at(src, "(zero, zero)", 0);
        let first = tup + 1;
        let second = tup + 7;
        let (t1, _) = hover_at(&s, src, first);
        let (t2, _) = hover_at(&s, src, second);
        assert_eq!(t1, "Nat", "元组第一个元素 hover: {t1}");
        assert_eq!(t2, "Nat", "元组第二个元素 hover: {t2}");
    });
}

#[test]
fn failed_decl_channel_records_and_continues() {
    with_stack(|| {
        let src = concat!(
            "def good : String = \"ok\"\n",
            "def bad : String = \"ok\" \"ok\"\n",
            "println good\n",
        );
        let (err, s) = check_with_surface(src, 0);
        assert!(err.is_some(), "应报错");
        assert_eq!(s.failed_decls, vec!["bad".to_string()]);
        assert_eq!(s.println_spans.len(), 1, "失败后仍继续处理");
        assert_eq!(s.println_spans[0].1, "ok");
        let plain = run(src, 0).expect_err("run 也报错");
        assert_eq!(format!("{:?}", plain), format!("{:?}", err.unwrap()));
    });
}

#[test]
fn check_issues_channel_records_decl_index_and_line() {
    with_stack(|| {
        let src = concat!(
            "def r1 : Type 0 = report_check_issue \"HDL001\" \"m\" \"sig\" \"bad\"\n",
            // def-replay：r1 是 effectful 0 参 def，声明不求值；println r1 触发重放。
            "println r1\n",
            "println (get_global \"CheckIssues\")\n",
        );
        let (out, s) = run_with_surface(src, 0).expect("surface");
        assert!(
            s.check_issues.iter().any(|(d, l)| *d == 1 && l == "HDL001|m|sig|bad"),
            "自检行应进观察通道（触发重放的 decl 下标）: {:?}",
            s.check_issues
        );
        assert!(out.contains("HDL001|m|sig|bad"), "Ok 输出保留 CheckIssues: {out:?}");
    });
}

#[test]
fn core_prelude_surface_hovers_prelude_defs() {
    with_stack(|| {
        let src = "def n : Nat = succ zero\n";
        let (_, s) = prelude::run_with_core_prelude_surface(src, 0).expect("prelude surface");
        let succ_use = at(src, "succ", 0);
        let e = s.hover_entry_at(0, succ_use).expect("prelude 构造子使用处应有 hover");
        assert!(e.2.contains("Nat"), "prelude 构造子 hover: {:?}", e.2);
        assert!(
            e.1.path_id != 0 && e.1.end_offset > e.1.start_offset,
            "def_span 应指向 prelude 文件里的声明: {:?}",
            e.1
        );
        let nat_use = at(src, "Nat", 0);
        let en = s.hover_entry_at(0, nat_use).expect("prelude 类型使用处应有 hover");
        assert_eq!(en.2, "Type 0");
        assert!(en.1.path_id != 0, "Nat 的 def_span 应指向 prelude 声明");
    });
}

#[test]
fn core_prelude_surface_check_continues_after_failure() {
    with_stack(|| {
        let src = concat!(
            "def good : Nat = zero\n",
            "def bad : Nat = \"oops\"\n",
            "println good\n",
        );
        let (err, s) = prelude::check_with_core_prelude_surface(src, 0);
        assert!(err.is_some(), "应报错");
        assert_eq!(s.failed_decls, vec!["bad".to_string()]);
        assert_eq!(s.println_spans.len(), 1, "失败后仍继续处理: {:?}", s.println_spans);
        assert!(!s.println_spans[0].1.is_empty());
    });
}

#[test]
fn hover_renders_nat_literal_annotations_as_decimal() {
    with_stack(|| {
        let src = "def id8(x: UInt[8]): UInt[8] = x\n";
        let (_, s) = prelude::run_with_full_prelude_surface(src, 0).expect("full prelude surface");
        let def_off = at(src, "id8", 0);
        let e = s.hover_entry_at(0, def_off).expect("def-site hover");
        assert!(
            e.2.contains("UInt[8]"),
            "数字字面量注解应显示 UInt[8]，实际 {:?}",
            e.2
        );
        assert!(
            !e.2.contains("Nat.succ") && !e.2.contains("Nat::succ"),
            "hover 不得泄露展开后的 Nat.succ 链: {:?}",
            e.2
        );
    });
}

/// Lean 口径：hover 显示声明类型（源码记法），不把实现/证明展开成
/// match/内部 match，也不把 `2 + 3` 算成 `5`。prelude def 的源码类型要在
/// prelude 装载期就缓存，否则用户文件 hover 会回落到值渲染。
#[test]
fn hover_uses_declared_source_type_with_infix_notation() {
    with_stack(|| {
        let src = concat!(
            "def symm_eg: Eq (2 + 3) (3 + 2) = add_comm 2 3\n",
            "def symm_use: Eq (3 + 2) (2 + 3) = symm(add_comm 2 3)\n",
        );
        let (_, s) = prelude::run_with_full_prelude_surface(src, 0).expect("full prelude surface");
        let eg_off = at(src, "symm_eg", 0);
        let eg = s.hover_entry_at(0, eg_off).expect("def-site hover");
        assert_eq!(eg.2, "Eq (2 + 3) (3 + 2)");
        let add_off = at(src, "add_comm", 0);
        let add = s.hover_entry_at(0, add_off).expect("prelude def use hover");
        assert_eq!(add.2, "(n : Nat) → (m : Nat) → Eq (n + m) (m + n)");
        assert!(!add.2.contains("match"), "不应展开成 match: {:?}", add.2);
        assert!(!add.2.contains(".+"), "算符应按源码记法显示: {:?}", add.2);
        let symm_off = src.rfind("symm(").unwrap();
        let symm = s.hover_entry_at(0, symm_off).expect("symm use hover");
        assert!(symm.2.starts_with("[A] → "), "未注解隐式参数应简洁显示 [A]: {:?}", symm.2);
        assert!(!symm.2.contains(": _"), "不应泄露 _ 占位: {:?}", symm.2);
    });
}

#[test]
fn full_prelude_surface_hovers_hdl_prelude_type() {
    with_stack(|| {
        let src = "def id8(x: UInt[8]): UInt[8] = x\n";
        let (_, s) = prelude::run_with_full_prelude_surface(src, 0).expect("full prelude surface");
        let u_use = at(src, "UInt", 0);
        let e = s.hover_entry_at(0, u_use).expect("HDL prelude 类型使用处应有 hover");
        assert!(e.1.path_id != 0, "UInt 的 def_span 应指向 HDL prelude 声明");
        assert!(!e.2.is_empty());
    });
}

/// 未求解 `_` 洞必须报错（参考 L13 Def 臂的 `no_metas`）：`def bad : Nat = _`
/// 不能静默接受一个永不归约的 `?N`。
#[test]
fn unsolved_hole_after_def_body_is_rejected() {
    with_stack(|| {
        let src = "enum Nat {\n    zero\n}\ndef bad : Nat = _\n";
        let e = run_with_surface(src, 0).expect_err("未求解 hole 应报错");
        assert!(
            e.0.contains("find unsolved meta with type `Nat`"),
            "got: {}",
            e.0
        );
        let sp = e.1.expect("错误应带源码位置");
        // 源码 `_` 的 span（Raw::Hole 现在带 span，经 meta_spans 落到诊断）:
        // 与 L13 同口径指向 `_` 本身，而不是回退到 def 名。
        assert_eq!(&src[sp.start_offset as usize..sp.end_offset as usize], "_");
    });
}

/// 被后续 unify 解出的洞仍然通过：不是「见到 _ 就报错」。
#[test]
fn solved_hole_is_still_accepted() {
    with_stack(|| {
        let src = concat!(
            "enum Nat {\n    zero\n    succ(x: Nat)\n}\n",
            "def id[A : Type 0](x: A): A = x\n",
            "def z : Nat = id[_] zero\n",
        );
        run(src, 0).expect("洞被隐式类型参数解出");
    });
}

/// calc 宏展开出的模板 `let _c` 不该在 calc 块末尾冒 inlay。
#[test]
fn calc_macro_does_not_emit_template_let_inlays() {
    with_stack(|| {
        let src = concat!(
            "def three(n: Nat): Eq(n + 0) (0 + n) =\n",
            "    calc {\n",
            "        n + 0 = n by add_zero_right(n)\n",
            "        n = n by rfl\n",
            "        n = 0 + n by symm(add_zero_left(n))\n",
            "    }\n",
        );
        let (_, s) = prelude::run_with_core_prelude_surface(src, 0).expect("surface");
        assert!(
            s.inlay_hint.is_empty(),
            "calc 的模板 let 不应产生 inlay: {:?}",
            s.inlay_hint
        );
    });
}

/// 同一源码 let 被重复精化（class Phase A+create 复检、inherent impl 限定 def
/// + 字典 def）时，同一 (offset,label) 只保留一条 inlay。
#[test]
fn rechecked_let_does_not_duplicate_inlay() {
    with_stack(|| {
        let cases = [
            ("enum Nat {\n    zero\n}\nclass Box {\n    let x = let y = zero; y\n}\nprintln((Box.create).x)\n", 2usize),
            ("enum Nat {\n    zero\n}\nclass Box {\n    let x: Nat = zero\n    def get(k: Nat): Nat = let z = this.x; z\n}\nprintln((Box.create).get zero)\n", 1),
            ("enum Nat {\n    zero\n}\nimpl Nat {\n    def get(k: Nat): Nat = let z = k; z\n}\nprintln(zero.get zero)\n", 1),
        ];
        for (src, want) in cases {
            let (_, s) = run_with_surface(src, 0).expect("surface");
            let mut seen = std::collections::HashSet::new();
            for (o, l) in s.inlay_hint.iter() {
                assert!(seen.insert((*o, l.clone())), "重复 inlay: {o} {l:?}: {:?}", s.inlay_hint);
            }
            assert_eq!(s.inlay_hint.len(), want, "inlays: {:?}", s.inlay_hint);
        }
    });
}
