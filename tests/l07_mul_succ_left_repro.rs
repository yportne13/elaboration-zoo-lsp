//! L07–L13 在「stuck match 上做归纳证明」上的判定差（2026-12-04）。
//!
//! 起因：src/prelude/core/nat.typort 的 mul_succ_left 在 L07–L12 上被误拒，
//! 而同一份源码在 L13 上通过。本文件把这件事故意抽成最小可复现黑盒用例，
//! 逐层跑 L07..L13 的参考版入口，钉住「当前判定」而不是「应有判定」。
//!
//! 语料与 prelude 的差异（已核对）：
//! - prelude 的 nat.typort 用 + / * 中缀（op.typort 的方法投影）。这里改写成
//!   直接调用 nat_add / nat_mul：L07 上方法投影是 Decl 应用，归约路径与直接
//!   调用同构（D 组另做了一次全改名对照）。
//! - prelude 把 nat_add/nat_mul 在加载后换成 u64 primop
//!   （register_nat_builtins）；L07 不存在该机制，L13 有。D 组证明 L13 的
//!   通过不依赖 primop。
//!
//! 结论（实测，见 docs/l07-msl-degree-analysis-2026-12-04.md）：
//! - L07..L12：Err；L13：Ok（A 与 D 两组都如此）→ 判等不完备，非证明有错。
//! - 失败信息里两侧只差一层 match：一侧是 succ(match k{...})，另一侧是
//!   succ(match k{ zero => match (match k{...}){...}; ... })——同一个中性
//!   k 在某一侧被多 split 了一次。

use elaboration_zoo_lsp::L07_sum_type;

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

def cong[A, B, x: A, y: A](f: A -> B, e: Eq x y): Eq (f x) (f y) =
    match e {
        case refl(a) => refl (f a)
    }

def symm[A, x: A, y: A](e: Eq[A] x y): Eq[A] y x =
    match e {
        case refl(a) => refl[A] a
    }

def trans[A, x: A, y: A, z: A](e1: Eq[A] x y, e2: Eq[A] y z): Eq[A] x z =
    match e1 {
        case refl(a) => e2
    }

def nat_add(x: Nat, y: Nat): Nat =
    match y {
        case zero => x
        case succ(n) => succ (nat_add x n)
    }

def nat_mul(x: Nat, y: Nat): Nat =
    match y {
        case zero => zero
        case succ(n) => nat_add x (nat_mul x n)
    }

def cong_succ[x: Nat, y: Nat](e: Eq x y): Eq (succ x) (succ y) =
    cong succ e

def add_succ_left(n: Nat, m: Nat): Eq (nat_add (succ n) m) (succ (nat_add n m)) =
    match m {
        case zero => refl[Nat] (succ n)
        case succ(k) => cong_succ (add_succ_left n k)
    }

def add_assoc(n: Nat, m: Nat, k: Nat): Eq (nat_add (nat_add n m) k) (nat_add n (nat_add m k)) =
    match k {
        case zero => rfl
        case succ(l) => cong_succ (add_assoc n m l)
    }
"#;

// A：完整递归证明（prelude mul_succ_left 的原形）。
const A_FULL: &str = r##"
def mul_succ_left(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (nat_add (nat_mul n m) m) =
    match m {
        case zero => rfl
        case succ(k) =>
            let p1 = cong (nat_add (succ n)) (mul_succ_left n k);
            let p2 = add_succ_left n (nat_add (nat_mul n k) k);
            let p3 = symm (cong succ (add_assoc n (nat_mul n k) k));
            trans p1 (trans p2 p3)
    }
"##;

// B：与 A 同形，但 p1 由假设参数提供。关键的判别组：如果 A 失败是因为
// 「证明有洞」或「语料非法」，B 也必须失败。实测 B 通过 ⇒ A 的证明成立。
const B_HYP: &str = r##"
def step(n: Nat, k: Nat, ih: Eq (nat_mul (succ n) k) (nat_add (nat_mul n k) k)): Eq (nat_mul (succ n) (succ k)) (nat_add (nat_mul n (succ k)) (succ k)) =
    let p1 = cong (nat_add (succ n)) ih;
    let p2 = add_succ_left n (nat_add (nat_mul n k) k);
    let p3 = symm (cong succ (add_assoc n (nat_mul n k) k));
    trans p1 (trans p2 p3)
"##;

// C：递归 def 在 L07–L12 的 p_def 里不能前向引用（同一文件内尚未登记完成的
// 递归名不在作用域）。这是语料约束，不是缺陷：A 的递归调用在 body 里，属于受
// 支持的自递归形态。
const C_TOPLEVEL: &str = r##"
def probe1(n: Nat, k: Nat): Eq (nat_add (succ n) (nat_mul (succ n) k)) (nat_add (succ n) (nat_add (nat_mul n k) k)) =
    cong (nat_add (succ n)) (mul_succ_left n k)
"##;

// D：全改名对照（my_add / my_mul / ms_asl / ms_ac）。用来把 L13 的通过归因
// 于判等算法，而不是 nat 原生 primop 注册。
const BASE_RENAMED: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def rfl[A][a: A]: Eq a a =
    refl a

def cong[A, B, x: A, y: A](f: A -> B, e: Eq x y): Eq (f x) (f y) =
    match e {
        case refl(a) => refl (f a)
    }

def symm[A, x: A, y: A](e: Eq[A] x y): Eq[A] y x =
    match e {
        case refl(a) => refl[A] a
    }

def trans[A, x: A, y: A, z: A](e1: Eq[A] x y, e2: Eq[A] y z): Eq[A] x z =
    match e1 {
        case refl(a) => e2
    }

def my_add(x: Nat, y: Nat): Nat =
    match y {
        case zero => x
        case succ(n) => succ (my_add x n)
    }

def my_mul(x: Nat, y: Nat): Nat =
    match y {
        case zero => zero
        case succ(n) => my_add x (my_mul x n)
    }

def cong_succ[x: Nat, y: Nat](e: Eq x y): Eq (succ x) (succ y) =
    cong succ e

def ms_ac(n: Nat, m: Nat, k: Nat): Eq (my_add (my_add n m) k) (my_add n (my_add m k)) =
    match k {
        case zero => rfl
        case succ(l) => cong_succ (ms_ac n m l)
    }
"#;

const D_RENAMED_PROOF: &str = r##"
def ms_asl(n: Nat, m: Nat): Eq (my_add (succ n) m) (succ (my_add n m)) =
    match m {
        case zero => refl[Nat] (succ n)
        case succ(k) => cong_succ (ms_asl n k)
    }

def msl(n: Nat, m: Nat): Eq (my_mul (succ n) m) (my_add (my_mul n m) m) =
    match m {
        case zero => rfl
        case succ(k) =>
            let p1 = cong (my_add (succ n)) (msl n k);
            let p2 = ms_asl n (my_add (my_mul n k) k);
            let p3 = symm (cong succ (ms_ac n (my_mul n k) k));
            trans p1 (trans p2 p3)
    }
"##;

const LAYERS: [&str; 7] = ["L07", "L08", "L09", "L10", "L11", "L12", "L13"];

fn check(input: &str) -> Result<String, String> {
    let input = input.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || L07_sum_type::run(&input, 0).map_err(|e| format!("{e:?}")))
        .unwrap()
        .join()
        .unwrap()
}

fn run_layer(name: &str, src: &str) -> Result<(), String> {
    let s = src.to_owned();
    let n = name.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || match n.as_str() {
            "L07" => elaboration_zoo_lsp::L07_sum_type::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")),
            "L08" => elaboration_zoo_lsp::L08_product_type::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")),
            "L09" => elaboration_zoo_lsp::L09_mltt::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")),
            "L10" => elaboration_zoo_lsp::L10_typeclass::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")),
            "L11" => elaboration_zoo_lsp::L11_macro::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")),
            "L12" => elaboration_zoo_lsp::L12_canonical::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")),
            "L13" => elaboration_zoo_lsp::L13_namespace::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")),
            _ => Err("unknown layer".to_string()),
        })
        .unwrap()
        .join()
        .unwrap()
}

/// 判别组：B（p1 由假设供）在 L07 上必须通过。它排除「证明有洞 / 语料非法」
/// 这类解释——B 与 A 的三段链、let 绑定、trans 嵌套完全相同。
#[test]
fn hypothesis_version_is_accepted_on_l07() {
    if let Err(e) = check(&format!("{BASE}{B_HYP}")) {
        panic!("B 在 L07 上被拒：{e}");
    }
}

/// 语料约束钉子：L07–L12 不允许对尚未定义完的递归 def 做前向引用。
#[test]
fn forward_reference_to_recursive_def_is_out_of_scope() {
    let err = check(&format!("{BASE}{C_TOPLEVEL}")).unwrap_err();
    assert!(
        err.contains("name not in scope: mul_succ_left"),
        "前向引用应报未入作用域，实际：{err}"
    );
}

/// 判定差（2026-12-04 实测 L07–L12 全 Err / L13 Ok；**2026-12-08 L07 已修好**）。
///
/// 修法：`unify` 在**常规转换**（`spec = None`）下先按「同名全局 + 实参逐对相等」
/// 判等，保住调用身份；模式特化（`spec = Some`）不走这条捷径，以免把「判不出」
/// 当成「相等」（泄漏用例见 docs §6.1d/§6.1e）。
///
/// **L08–L12 尚未 copy-forward**，故仍拒绝；本测试钉住「哪些层还没跟上」。
#[test]
fn verdict_gap_after_l07_fix() {
    let src = format!("{BASE}{A_FULL}");
    for layer in LAYERS {
        match run_layer(layer, &src) {
            Ok(()) => println!("[LAYER] {layer:4} OK"),
            Err(e) => println!("[LAYER] {layer:4} ERR {}", e.chars().take(120).collect::<String>()),
        }
    }
    // 2026-12-08：L07 已修复；L08–L12 尚未 copy-forward、L13 一直是基线。
    assert!(
        run_layer("L07", &src).is_ok(),
        "L07 应接受 A（2026-12-08 修复：常规转换先按「同名 + 实参」判等）"
    );
    assert!(run_layer("L13", &src).is_ok(), "L13 应接受 A（一直如此）");
    for layer in ["L08", "L09", "L10", "L11", "L12"] {
        assert!(
            run_layer(layer, &src).is_err(),
            "{layer} 尚未 copy-forward，应仍拒绝；同步后请更新本测试"
        );
    }
}

/// 归因分离：把 nat_add/nat_mul 全部改名后，L13 仍然接受 ⇒ 它的通过来自
/// 判等算法，而不是 register_nat_builtins 的 u64 primop。
#[test]
fn l13_success_does_not_depend_on_nat_primops() {
    let src = format!("{BASE_RENAMED}{D_RENAMED_PROOF}");
    assert!(
        run_layer("L13", &src).is_ok(),
        "改名后 L13 也应接受（否则归因应指向 primop）"
    );
    assert!(
        run_layer("L07", &src).is_ok(),
        "改名后 L07 也应接受（2026-12-08 修复后，通过与否与 nat 命名无关）"
    );
}

// E：彻底换掉数据类型（Nt / z / s），排除 L13 的「原生 Nat 压缩表示」
// （Val::Nat(u64)，见 src/L13_namespace/syntax.rs）参与判等的可能。
// 若 L13 仍通过，则 DELIVERY §1 的「根因是 Nat 表示差异」不成立。
const BASE_GENERIC: &str = r#"
enum Nt {
    z
    s(n: Nt)
}

enum Id[A](x: A, y: A) {
    refl(a: A) -> Id a a
}

def rfl[A][a: A]: Id a a =
    refl a

def cong[A, B, x: A, y: A](f: A -> B, e: Id x y): Id (f x) (f y) =
    match e {
        case refl(a) => refl (f a)
    }

def symm[A, x: A, y: A](e: Id[A] x y): Id[A] y x =
    match e {
        case refl(a) => refl[A] a
    }

def trans[A, x: A, y: A, z: A](e1: Id[A] x y, e2: Id[A] y z): Id[A] x z =
    match e1 {
        case refl(a) => e2
    }

def gadd(x: Nt, y: Nt): Nt =
    match y {
        case z => x
        case s(n) => s (gadd x n)
    }

def gmul(x: Nt, y: Nt): Nt =
    match y {
        case z => z
        case s(n) => gadd x (gmul x n)
    }

def cong_s[x: Nt, y: Nt](e: Id x y): Id (s x) (s y) =
    cong s e

def g_asl(n: Nt, m: Nt): Id (gadd (s n) m) (s (gadd n m)) =
    match m {
        case z => refl[Nt] (s n)
        case s(k) => cong_s (g_asl n k)
    }

def g_ac(n: Nt, m: Nt, k: Nt): Id (gadd (gadd n m) k) (gadd n (gadd m k)) =
    match k {
        case z => rfl
        case s(l) => cong_s (g_ac n m l)
    }
"#;

const E_GENERIC_PROOF: &str = r##"
def g_msl(n: Nt, m: Nt): Id (gmul (s n) m) (gadd (gmul n m) m) =
    match m {
        case z => rfl
        case s(k) =>
            let p1 = cong (gadd (s n)) (g_msl n k);
            let p2 = g_asl n (gadd (gmul n k) k);
            let p3 = symm (cong s (g_ac n (gmul n k) k));
            trans p1 (trans p2 p3)
    }
"##;

/// 根因判别：数据类型完全不是 Nat（Nt/z/s）时，L13 是否仍接受？
/// 若 OK ⇒ 「Nat 原生表示」不是根因，真因是卡住 match 判等（见本文件 A）。
#[test]
fn l13_accepts_generic_datatype_version() {
    let src = format!("{BASE_GENERIC}{E_GENERIC_PROOF}");
    for layer in LAYERS {
        match run_layer(layer, &src) {
            Ok(()) => println!("[GENERIC] {layer:4} OK"),
            Err(e) => println!("[GENERIC] {layer:4} ERR {}", e.chars().take(110).collect::<String>()),
        }
    }
    assert!(run_layer("L13", &src).is_ok(), "L13 应接受非 Nat 版本（否则 Nat 表示是真因）");
    assert!(
        run_layer("L07", &src).is_ok(),
        "L07 也应接受非 Nat 版本（2026-12-08 修复后，卡住 match 判等不再依赖类型名）"
    );
}