#![allow(unused)]
use elaboration_zoo_lsp::L07_sum_type;

fn l07(src: &str) -> Result<(), String> {
    let s = src.to_owned();
    std::thread::Builder::new().stack_size(64*1024*1024)
        .spawn(move || L07_sum_type::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")))
        .unwrap().join().unwrap()
}

const HDR: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
}
enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}
"#;

fn p(n: &str, src: &str) { println!("{n:34} = {:?}", l07(src).map(|_| ())); }

#[test]
fn probe_decl_grading() {
    // 1) 卡住 match vs 卡住 match（已知 Undecided）
    p("stuck_vs_stuck", &format!("{HDR}
def add(x: Nat, y: Nat): Nat =
    match x {{
        case zero => y
        case succ(n) => succ (add n y)
    }}
def f(x: Nat, y: Nat, e: Eq[Nat] (add x zero) (add y zero)): Nat =
    match e {{
        case refl(a) => a
    }}
"));
    // 2) Decl 卡住 vs 构造子（应 Undecided，不是 Absurd）
    //    add zero zero 会归约；用一个在变量上卡住的 def
    p("decl_vs_ctor", &format!("{HDR}
def add(x: Nat, y: Nat): Nat =
    match x {{
        case zero => y
        case succ(n) => succ (add n y)
    }}
def f(x: Nat, e: Eq[Nat] (add x zero) zero): Nat =
    match e {{
        case refl(a) => a
    }}
"));
    // 3) Decl 卡住 vs Decl 同名（应比 spine 后 Undecided 或 Ok）
    p("decl_vs_same_decl", &format!("{HDR}
def g(x: Nat): Nat = x
def f(x: Nat, e: Eq[Nat] (g x) (g x)): Nat =
    match e {{
        case refl(a) => a
    }}
"));
    // 4) 真矛盾仍要 Absurd
    p("true_absurd", &format!("{HDR}
def f(e: Eq[Nat] zero (succ zero)): Nat =
    match e {{
        case refl(a) => zero
    }}
"));
}
