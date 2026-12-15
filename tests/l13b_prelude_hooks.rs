#![cfg(feature = "l13b")]
//! L13b prelude 钩子 / 语义回归钉（2026-12-09）。
//!
//! 本轮修掉的三类「装载器没复刻 L13」缺陷（详见 docs/wip/l13a-msd-team/FINAL.md §9.3）：
//!  1. `nat_to_dec` / `width_range` / `nat_is_ground` 从未注册（L13 有
//!     `register_nat_builtins`）→ show/hdl 成片 `name not in scope`；
//!  2. `string_to_global_type` 对类型声明返回 `e.ty`（enum 是 `U(0)`），HDL 的
//!     `create_global("WhenStack", …)` 期望 `WhenStack` 却拿到 `U(0)`；
//!  3. `str_eq` 返回 String 字面量且注册类型是 String，prelude 却 `match` 它当
//!     Boolean；以及无注解 `let` 绑 match 直接 `infer_expr` 失败。

use elaboration_zoo_lsp::L13b_hybrid;

fn core(src: &str) -> Option<String> {
    L13b_hybrid::check_with_prelude(src, 0, false)
        .error
        .map(|e| e.0)
}

#[test]
fn str_eq_is_boolean_after_bool_loads() {
    let src = concat!(
        "def se1: Boolean = str_eq(\"a\", \"a\")\n",
        "def se2: Boolean = match str_eq(\"a\", \"b\") {\n",
        "    case true => false\n",
        "    case false => true\n",
        "}\n",
    );
    assert!(core(src).is_none(), "str_eq Boolean mapping: {:?}", core(src));
}

#[test]
fn unannotated_let_bound_to_match_works() {
    let src = concat!(
        "def ul(x: Option[Nat]): Nat =\n",
        "    let y = match x {\n",
        "        case None => zero\n",
        "        case Some(n) => n\n",
        "    };\n",
        "    y\n",
    );
    assert!(core(src).is_none(), "unannotated let match: {:?}", core(src));
}

#[test]
fn nat_to_dec_is_registered() {
    let src = "def nt: String = nat_to_dec (succ (succ zero))\n";
    assert!(core(src).is_none(), "nat_to_dec missing: {:?}", core(src));
}

#[test]
#[ignore = "loads the full HDL prelude (~7s)"] 
fn hdl_when_context_usable() {
    let src = "def w: Option[Expr] = wrapLevels whenStackEmpty None\n";
    let e = L13b_hybrid::check_with_prelude(src, 0, true)
        .error
        .map(|e| e.0);
    assert!(e.is_none(), "WhenStack/wrapLevels: {:?}", e);
}

/// **全量 prelude 零失败 decl**（2026-12-09 里程碑）：core + HDL + show 装载后
/// `prelude_cxt_diag` 不应有任何 `error.is_some()` 的 decl。
/// 曾慢（~40s，默认忽略）；2026-12-10 派发性能修复后约 7s，已改为**常开**门禁。
/// 这是装载完备度的总门禁，与 L13 参考版对齐。
#[test]
fn full_prelude_loads_without_failed_decls() {
    let mut infer = L13b_hybrid::Infer::new();
    let (_cxt, diags) = L13b_hybrid::prelude_cxt_diag(&mut infer, true).expect("prelude load");
    let fails: Vec<String> = diags
        .iter()
        .filter(|d| d.error.is_some())
        .map(|d| {
            format!(
                "{} #{} {}: {}",
                d.file,
                d.index,
                d.name,
                d.error.clone().unwrap_or_default()
            )
        })
        .collect();
    assert!(fails.is_empty(), "{} failed decls: {:#?}", fails.len(), fails);
}

/// Verilog-compat 的 `case ... default:` 标签值（`CaseDefault`）必须能按裸名解析。
/// 2026-12-09 以前它被 hdl-bus 里 vacuous 的 `enum SwitchKey { default }` 占名，
/// 每次装载都报 `redefine default`。
#[test]
#[ignore = "loads the full HDL prelude (~7s)"]
fn verilog_compat_default_label_resolves() {
    let src = "def dflt: CaseDefault = default\n";
    let e = L13b_hybrid::check_with_prelude(src, 0, true)
        .error
        .map(|e| e.0);
    assert!(e.is_none(), "CaseDefault label: {:?}", e);
}

/// **prelude 的宏表必须喂给用户源**（2026-12-10）：`calc`（`calc.typort`）、
/// `switch … is … default …`（`hdl-macros.typort`）等表面语法都是 prelude 里的
/// `#[macro_export] macro_rules!`。此前用户源走空宏表的 `parse_bridged`，
/// `calc { … }` 直接报一串 parse error（`examples/adder_proof` 等 4/5 示例的根因）。
#[test]
fn prelude_calc_macro_reaches_user_source() {
    let src = concat!(
        "def c1: Eq zero zero =\n",
        "    calc {\n",
        "        zero = zero by rfl\n",
        "    }\n",
    );
    assert!(core(src).is_none(), "calc macro: {:?}", core(src));
}

/// 健全性：`calc` 链写出的两端必须真相等——假等式仍要被拒。
#[test]
fn prelude_calc_macro_still_checks_steps() {
    let src = concat!(
        "def bad: Eq zero (succ zero) =\n",
        "    calc {\n",
        "        zero = succ zero by rfl\n",
        "    }\n",
    );
    assert!(core(src).is_some(), "false calc chain must be rejected");
}

/// **未解 meta 接收者的派发**（2026-12-10）：`let f = x => x + 5; f zero` 里 `x` 的
/// 类型先是 fresh meta（`Flex`），`x + 5` 的投影必须能派发；此前 `trait_wrap` 的
/// `typ_ok` 门槛直接排除 `Flex` ⇒ `cannot project field +`
/// （`examples/theorem_proving.typort` 的 `add_cong` / `add_cong_complex` 即此，
/// 与 L13 参考版行为对齐：L13 用 `can_satisfy` + unify 探针放行候选）。
#[test]
fn flex_receiver_dispatch_works() {
    let src = concat!(
        "def tf: Nat =\n",
        "    let f = x => x + 5;\n",
        "    f zero\n",
        "\n",
        "def tg: String =\n",
        "    let g = x => x + \"!\";\n",
        "    g \"hi\"\n",
    );
    assert!(core(src).is_none(), "flex receiver dispatch: {:?}", core(src));
}


/// **元组模式对形参的精化**（2026-12-10）：`match (a, b) { case (nil, nil) => … }`
/// 必须把 `a`/`b`（被匹配的**形参**）解成 `nil`，期望类型里的 `to_nat a` 才会归约。
/// 此前 `walk_con` 给每个字段传占位 rigid、且 `project` 在 `SumCase.typ` 被 σ 包裹
/// 时连字段名都不查 ⇒ 第二字段无法精化（`examples/adder_proof` 的
/// `vec_adder_correct` 基例即此；本钉是它的 20 行最小化版本）。
#[test]
fn tuple_pattern_refines_parameters() {
    let src = concat!(
        "def to_nat[len: Nat](v: Vec[Boolean] len): Nat = match v {\n",
        "    case nil => zero\n",
        "    case cons(b, rest) => double(to_nat(rest)) + bool_to_nat(b)\n",
        "}\n",
        "\n",
        "def vec_adder[len: Nat](ci: Boolean, a: Vec[Boolean] len, b: Vec[Boolean] len):",
        "    Tuple2[Vec[Boolean] len, Boolean] =\n",
        "    match a {\n",
        "        case nil => (nil, ci)\n",
        "        case cons(abit, arest) => (cons(abit, arest), ci)\n",
        "    }\n",
        "\n",
        "def vac_base(ci: Boolean, a: Vec[Boolean] zero, b: Vec[Boolean] zero):\n",
        "    Eq(to_nat(vec_adder(ci, a, b)._1) + succ(zero) * bool_to_nat(vec_adder(ci, a, b)._2),\n",
        "       to_nat(a) + to_nat(b) + bool_to_nat(ci)) =\n",
        "    match (a, b) {\n",
        "        case (nil, nil) => match ci {\n",
        "            case false => rfl\n",
        "            case true => rfl\n",
        "        }\n",
        "    }\n",
    );
    assert!(core(src).is_none(), "tuple pattern refinement: {:?}", core(src));
}
/// `examples/theorem_proving.typort` 用全量 HDL prelude 通过（2026-12-10 起）。
/// 它覆盖 `calc` 宏 + 未解 meta 接收者派发两条路径（慢：装载 ~7s，默认忽略）。
#[test]
#[ignore = "loads the full HDL prelude (~7s)"]
fn theorem_proving_example_checks() {
    let src = std::fs::read_to_string("examples/theorem_proving.typort").expect("read example");
    let e = L13b_hybrid::check_with_prelude(&src, 0, true)
        .error
        .map(|e| e.0);
    assert!(e.is_none(), "theorem_proving: {:?}", e);
}
/// trait 默认方法体（2026-12-09）：impl 未提供的方法由默认体填充，顺序按
/// trait 声明（mk 字段序）。hdl-types 的 `impl Data for Bool` 依赖 `<>` 的默认体。
#[test]
fn trait_default_method_body_is_filled() {
    let src = concat!(
        "trait G {\n",
        "    def g: Nat = zero\n",
        "}\n",
        "\n",
        "enum E {\n",
        "    mk\n",
        "}\n",
        "\n",
        "impl G for E {\n",
        "}\n",
        "\n",
        "def u(e: E): Nat = e.g\n",
    );
    assert!(core(src).is_none(), "trait default body: {:?}", core(src));
}
