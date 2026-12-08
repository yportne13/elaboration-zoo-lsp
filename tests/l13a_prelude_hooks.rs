//! L13a prelude 钩子 / 语义回归钉（2026-12-09）。
//!
//! 本轮修掉的三类「装载器没复刻 L13」缺陷（详见 docs/wip/l13a-msd-team/FINAL.md §9.3）：
//!  1. `nat_to_dec` / `width_range` / `nat_is_ground` 从未注册（L13 有
//!     `register_nat_builtins`）→ show/hdl 成片 `name not in scope`；
//!  2. `string_to_global_type` 对类型声明返回 `e.ty`（enum 是 `U(0)`），HDL 的
//!     `create_global("WhenStack", …)` 期望 `WhenStack` 却拿到 `U(0)`；
//!  3. `str_eq` 返回 String 字面量且注册类型是 String，prelude 却 `match` 它当
//!     Boolean；以及无注解 `let` 绑 match 直接 `infer_expr` 失败。

use elaboration_zoo_lsp::L13a_hybrid;

fn core(src: &str) -> Option<String> {
    L13a_hybrid::check_with_prelude(src, 0, false)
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
#[ignore = "loads the full HDL prelude (~25s); run manually to validate WhenStack/create_global"] 
fn hdl_when_context_usable() {
    let src = "def w: Option[Expr] = wrapLevels whenStackEmpty None\n";
    let e = L13a_hybrid::check_with_prelude(src, 0, true)
        .error
        .map(|e| e.0);
    assert!(e.is_none(), "WhenStack/wrapLevels: {:?}", e);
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
