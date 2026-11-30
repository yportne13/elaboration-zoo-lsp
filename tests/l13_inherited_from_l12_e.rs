//! L12 `tests.rs` 的逐用例回灌·第四批（2026-11-28 R35）：DEMO 全串。
//!
//! `DEMO_SRC` 在 L12 是 `mod.rs` 的 const；L13 没有该常量，故把语料**内联**在本文件。
//! 其余（file_*/ 可变全局 / string_to_global_type）在 L13 都有同名 builtin。

use elaboration_zoo_lsp::L13_namespace::run;

const DEMO_SRC: &str = r#"
def Eq[A : Type 0](x: A, y: A): Type 1 = (P : A -> Type 0) -> P x -> P y
def refl[A : Type 0, x: A]: Eq[A] x x = _ => px => px
def the(A : Type 0)(x: A): A = x

enum Nat {
    zero
    succ(x: Nat)
}

def two : Nat = succ (succ zero)
def four : Nat = succ (succ two)

def add(x: Nat, y: Nat): Nat =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def six : Nat = add four two
println six

def pr1 = f => x => f x
println pr1

def mystr = "hello world"
println mystr

def add_tail(x: String): String = string_concat x "!"

def mystr2 = add_tail mystr
println mystr2

def eq1 = str_eq "foo" "foo"
println eq1

def eq2 = str_eq "foo" "bar"
println eq2

def ind = str_indent2 "line1\nline2"
println ind

def demo_path = "l12_builtin_demo.txt"
def demo_write : Type 0 = file_write_all_text demo_path "hello file"
def demo_append : Type 0 = file_append_all_text demo_path "!"
def read_back : String = file_read_all_text demo_path
println read_back

def exists1 : String = file_exists demo_path
println exists1

def demo_delete : Type 0 = file_delete demo_path
def exists2 : String = file_exists demo_path
println exists2

def st : Type 0 = string_to_global_type "String"
println st

def st_nat : Type 0 = string_to_global_type "Nat"
println st_nat

def store1 : Type 0 = create_global "greeting" "hi"
def upd1 : Type 0 = change_mutable "greeting" (s => string_concat s "!")
def g1 : String = get_global "greeting"
println g1

def g2 : String = get_global_default "greeting" "fallback"
println g2

def g3 : String = get_global_default "missing_name" "fallback"
println g3

def upd2 : Type 0 = change_mutable_default "greeting" (s => string_concat s "?") "x"
def g4 : String = get_global "greeting"
println g4

def rep1 : Type 0 = report_check_issue "E1" "demo_mod" "sig" "message"
def issues : String = get_global "CheckIssues"
println issues

"#;

/// **已修（R37，known-diff #17 关闭）**：L12 的 DEMO 全串整段跑通。
///
/// 修法是移植 L12 的**宽松合一臂**（`String` ↔ 卡住 `Decl`），但关键是**臂的位置**：
/// R36 把它放在 `LiteralType` 臂旁边，而 `(Val::Decl(..), _)` 的通配**在它之前**，
/// 于是永远不可达（探针实测零命中）。R37 把宽松臂**移到该通配之前**，DEMO 立即通过。
///
/// 这条测试现在同时钉三件事：① 宽松臂存在；② 它的**位置**正确（不可被通配抢先）；
/// ③ DEMO 语料整段跑通。
#[test]
fn test_demo() {
    let _guard = elaboration_zoo_lsp::L13_namespace::FILE_IO_LOCK.lock().unwrap();
    let r = run(DEMO_SRC, 0).map(|_| ());
    assert!(r.is_ok(), "DEMO_SRC 应整段跑通：{:?}", r);
}

