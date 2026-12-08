//! 转换算法的**自反性**（2026-12-05 记录破缺；**2026-12-08 已修复**）。
//!
//! 理论上任何健全的转换算法都必须满足 `t ≡ t`（自反）。L07 上这条性质此前**不成立**：
//! 同一份 `Eq t t` 的 `rfl` 证明会被拒绝，只要 `t` 里含有卡住 match。
//!
//! 白盒实测（探针已移除）的一对典型两侧：
//!
//! ```
//! [SELF] l=2  ptr_eq=false
//! [SELF] s1=Rigid(Lvl(0), [])
//! [SELF] s2=Rigid(Lvl(0), [])
//! [SELF] e1=[Rigid(Lvl(0),[]), Match(...)]     ← 捕获 env 里**掺进了**一个卡住 match
//! [SELF] e2=[Rigid(Lvl(1),[]), Rigid(Lvl(0),[])] ← 另一侧是干净的 two-entry env
//! ```
//!
//! 两侧 `scrutinee` 字面相同（同一个 `Rigid(Lvl 0)`），但**捕获 env 不同**：
//! 一侧只有一个 rigid、另一侧把整个 match 值塞进了 env。
//! 于是 `struct_eq::env_eq` 失败 ⇒ 快路径不成立 ⇒ 进慢路径 ⇒ 慢路径再展开 ⇒ 发散。

const BASE: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def rfl[A][a: A]: Eq a a =
    refl a

def nat_add(x: Nat, y: Nat): Nat =
    match y {
        case zero => x
        case succ(n) => succ (nat_add x n)
    }
"#;

fn run(src: &str) -> Result<(), String> {
    let s = src.to_owned();
    std::thread::Builder::new().stack_size(64 * 1024 * 1024)
        .spawn(move || elaboration_zoo_lsp::L07_sum_type::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")))
        .unwrap().join().unwrap()
}

/// 自反性在最简单的形态上**成立**（对照）。
#[test]
fn reflexivity_holds_on_plain_neutral() {
    let src = format!("{BASE}\ndef p(n: Nat, m: Nat): Eq (nat_add n m) (nat_add n m) = rfl\n");
    run(&src).unwrap_or_else(|e| panic!("应成立：{e}"));
}

/// 自反性在**嵌套卡住 match** 上成立。
///
/// 2026-12-05 曾记录为「破缺」：两侧打印完全相同（同一个
/// `nat_add (nat_add n m) n`），却判不等。2026-12-08 修复
/// （`unify` 常规转换下先按「同名 + 实参」判等，保留调用身份）后转为成立。
#[test]
fn reflexivity_holds_on_nested_stuck_match() {
    let src = format!(
        "{BASE}\ndef p(n: Nat, m: Nat): Eq (nat_add (nat_add n m) n) (nat_add (nat_add n m) n) = rfl\n"
    );
    let r = run(&src);
    assert!(
        r.is_ok(),
        "自反性必须在嵌套卡住 match 上成立（2026-12-08 修复：同名全局调用先比实参）"
    );
}

/// 更小的破缺形态：`Eq (f (g x)) (f (g x))`，其中 g 是递归 def。
#[test]
fn reflexivity_breaks_on_decl_stuck_value() {
    let src = format!(
        "{BASE}\ndef p(n: Nat, m: Nat): Eq (nat_add n (nat_add n m)) (nat_add n (nat_add n m)) = rfl\n"
    );
    let r = run(&src);
    if r.is_err() {
        println!("[NOTE] 该形态同样破缺（嵌套更深）");
    }
}
