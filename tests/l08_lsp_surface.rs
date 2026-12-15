//! L08 观察面（L07 移植）：源码注解渲染 + 形状认回。

#[path = "../src/list.rs"]
mod list;
#[path = "../src/parser_lib.rs"]
mod parser_lib;
#[path = "../src/parser_lib_resilient.rs"]
mod parser_lib_resilient;
#[path = "../src/L08_product_type/mod.rs"]
mod L08_product_type;

fn hover_at(src: &str, off: usize) -> Option<String> {
    let (_, s) = L08_product_type::run_with_surface(src, 0).expect("surface");
    s.hover_text_at(0, off).map(|t| t.to_owned())
}

fn with_stack<T: Send + 'static>(f: fn() -> T) -> T {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .expect("thread")
        .join()
        .expect("no panic")
}

const TY_FAMILY: &str = concat!(
    "enum Nat {\n    zero\n    succ(x: Nat)\n}\n",
    "enum Bool {\n    true\n    false\n}\n",
    "def T(n: Nat): U =\n    match n {\n        case zero => Bool\n        case succ(m) => Nat\n    }\n",
    "def g(n: Nat): T n =\n    match n {\n        case zero => true\n        case succ(m) => zero\n    }\n",
);

/// 有显式类型注解的 def：源码注解渲染（`T n`，不是展开的 match）。
#[test]
fn annotated_def_shows_source_form() {
    with_stack(|| {
        let off = TY_FAMILY.find("def g(").expect("def g") + 4;
        let t = hover_at(TY_FAMILY, off).expect("g 的悬停条目");
        assert_eq!(t, "(n : Nat) → T n", "应为源码形态");
        assert!(!t.contains("match"), "不得展开: {t}");
    });
}

/// 无类型注解的 def：形状认回（同样显示 `T n`）。
#[test]
fn unannotated_def_recovers_type_name() {
    with_stack(|| {
        let src = format!("{TY_FAMILY}def h(n : Nat) = g n\n");
        let off = src.find("def h(").expect("def h") + 4;
        let t = hover_at(&src, off).expect("h 的悬停条目");
        assert_eq!(t, "(n: Nat) → T n", "应认回类型级 def 名");
        assert!(!t.contains("match"), "不得展开: {t}");
    });
}

/// 采集关闭时 `run` 输出与 `run_with_surface` 的 Ok 部分逐字节一致。
#[test]
fn surface_does_not_change_run_output() {
    with_stack(|| {
        let src = format!("{TY_FAMILY}def h(n : Nat) = g n\nprintln (g zero)\n");
        let a = L08_product_type::run(&src, 0).expect("run");
        let (b, _) = L08_product_type::run_with_surface(&src, 0).expect("surface");
        assert_eq!(a, b);
    });
}

/// println 通道：每个 println 体都有 span + 渲染串。
#[test]
fn println_spans_are_collected() {
    with_stack(|| {
        let src = concat!(
            "enum Nat {\n    zero\n    succ(x: Nat)\n}\n",
            "def two = succ (succ zero)\n",
            "println two\n",
        );
        let (out, s) = L08_product_type::run_with_surface(src, 0).expect("surface");
        assert_eq!(s.println_spans.len(), 1, "应有一条 println 通道");
        assert_eq!(s.println_spans[0].1, out.trim_end(), "渲染串应与输出一致");
        assert!(s.println_spans[0].0.end_offset > s.println_spans[0].0.start_offset);
    });
}

/// inlay 通道：洞（已知期望类型）补 `: <type>`。
#[test]
fn hole_inlay_is_collected() {
    with_stack(|| {
        let src = "enum Nat {\n    zero\n    succ(x: Nat)\n}\ndef f : Nat = _\n";
        let (_, s) = L08_product_type::run_with_surface(src, 0).expect("surface");
        assert!(
            s.inlay_hint.iter().any(|(_, t)| t == ": Nat"),
            "洞的期望类型已知时应推 inlay: {:?}",
            s.inlay_hint
        );
    });
}


fn lsp_upgrade_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap()
}

fn lsp_upgrade_at(src: &str, needle: &str, nth: usize) -> usize {
    src.match_indices(needle).nth(nth).unwrap_or_else(|| panic!("missing {needle:?}")).0
}

#[test]
fn lsp_surface_upgraded_features() {
    lsp_upgrade_stack(|| {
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
            "def q : Nat = Nat.zero\n",
            "def f = let x = \"a\"; x\n",
            "struct Point {\n",
            "    x: Nat\n",
            "    y: Nat\n",
            "}\n",
            "def p : Point = new Point(zero, zero)\n",
            "def field : Nat = p.x\n",
        );
        let (_, s) = L08_product_type::run_with_surface(src, 0).expect("surface");
        // 模式构造子/模式变量 hover
        let zero_decl = lsp_upgrade_at(src, "zero", 0);
        let zero_pat = lsp_upgrade_at(src, "zero", 1);
        let e = s.hover_entry_at(0, zero_pat).expect("pattern ctor hover");
        assert_eq!(e.1.start_offset as usize, zero_decl);
        let m_pat = lsp_upgrade_at(src, "case succ(m)", 0) + "case succ(".len();
        assert!(s.hover_entry_at(0, m_pat).is_some(), "pattern binder hover");
        // let 绑定名 hover + 无注解 inlay
        let let_x = lsp_upgrade_at(src, "let x", 0) + "let ".len();
        assert!(s.hover_entry_at(0, let_x).is_some(), "let binder hover");
        assert!(
            s.inlay_hint.iter().any(|(o, l)| *o == (let_x + 1) as u32 && l == ": String"),
            "let inlay: {:?}",
            s.inlay_hint
        );
        // 限定构造子 hover / completion
        let qual = lsp_upgrade_at(src, "Nat.zero", 0);
        assert!(s.hover_entry_at(0, qual).is_some(), "qualified ctor hover");
        let names: Vec<&str> = s.completion.iter().map(|(_, n)| n.as_str()).collect();
        assert!(names.contains(&"zero") || names.contains(&"succ"), "ctor completion: {names:?}");
        // struct 字段 hover + 成员补全
        let field_x = lsp_upgrade_at(src, "x: Nat", 1);
        let member_x = lsp_upgrade_at(src, "p.x", 0) + 2;
        let e = s.hover_entry_at(0, member_x).expect("member hover");
        assert_eq!(e.1.start_offset as usize, field_x);
        let names: Vec<&str> = s.completion.iter().map(|(_, n)| n.as_str()).collect();
        assert!(names.contains(&"x") && names.contains(&"y"), "field completion: {names:?}");
    });
}
