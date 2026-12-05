//! L07 的语法面与真 prelude 的差距（2026-12-05）。
//!
//! 关键区分:「缺依赖」与「语法不支持」。上一轮按声明切块分类时两者混在一起，
//! 这里用最小片段逐项钉死。结论见 docs/l07-msl-degree-analysis-2026-12-04.md §5。

fn probe(src: &str) -> Result<(), String> {
    let s = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || elaboration_zoo_lsp::L07_sum_type::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")))
        .unwrap()
        .join()
        .unwrap()
}

fn is_syntax_err(e: &str) -> bool {
    e.contains("parse error")
}

fn report(name: &str, src: &str) -> bool {
    match probe(src) {
        Ok(()) => {
            println!("[OK   ] {name}");
            true
        }
        Err(e) => {
            let kind = if is_syntax_err(&e) { "SYNTAX" } else { "SEMANTIC" };
            let mut t = e.replace('\n', " ");
            t.truncate(90);
            println!("[{kind}] {name}: {t}");
            false
        }
    }
}

const H: &str = r#"enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def rfl[A][a: A]: Eq a a =
    refl a
"#;

/// 逐项钉住 L07 parser 的接受面。每一项**单独**一条用例，避免互相干扰。
#[test]
fn l07_parser_surface() {
    report("仅 enum + refl", H);
    report("再一个 def", &format!("{H}\ndef id2(x: Nat): Nat = x\n"));
    report("空格应用 f x y", &format!("{H}\ndef f(a: Nat, b: Nat): Nat = a\n\ndef g(z: Nat): Nat = f z z\n"));
    report("逗号括号应用 f(z, z)", &format!("{H}\ndef f(a: Nat, b: Nat): Nat = a\n\ndef g(z: Nat): Nat = f(z, z)\n"));
    report("类型位置中缀 z + z", &format!("{H}\ndef g(z: Nat): Eq (z + z) z = rfl\n"));
    report("数字字面量 0", &format!("{H}\ndef g(z: Nat): Nat = 0\n"));
    report("impl 块", &format!("{H}\nimpl Add[Nat, Nat] for Nat {{\n    def +(that: Nat): Nat = that\n}}\n"));
    report("trait 块", &format!("{H}\ntrait Show {{\n    def show: Nat\n}}\n"));
}

/// 真 `src/prelude/core/nat.typort` 在 L07 上**第一步就过不去**：
/// 它用 `impl Add/Mul/Sub/Div/Rem` 定义中缀、用 `nat_add(x, y)` 逗号应用、
/// 用数字字面量 `0`/`1` ——这三样 L07 parser 全不支持。
/// 所以「L07 能不能装起真 prelude」不是判等问题，是**语法面代差**问题。
#[test]
fn real_prelude_is_out_of_scope_for_l07_parser() {
    let real = include_str!("../src/prelude/core/nat.typort");
    let ok = report("真 nat.typort 整份", real);
    assert!(
        !ok,
        "若 L07 竟能接受真 prelude，本断言需更新（说明语法面已追平）"
    );
}
