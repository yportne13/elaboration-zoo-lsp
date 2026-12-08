#![cfg(feature = "l07-twin")]
//! L07_sum_type 双 oracle 互检套件（参考版 `run` ↔ 性能版 `bump_spine_iter::
//! run_fast`）。`#[path]` 只编 list.rs / parser_lib.rs / L07_sum_type/mod.rs
//! （不含 LSP / L02-L06 / L13），迭代快数倍（tests/l06_blackbox.rs 同款）。
//!
//! 判据：**Ok 输出逐字节一致 / Err 判定一致**。错误文案的 Debug-Span 偏移
//! 是文档化偏差（快版导出项的 span 全零），不比内容。
//!
//! 覆盖边界（2026-11-08 修复轮）：`quote` 已对 `Sum`/`SumCase`/`Obj` 迭代化
//! （深值不再爆栈），`Lam`/`Pi`/`Match` 分支体仍递归 quote——本套件对这两
//! 类仍按栈深限制挑负载。parity 的 Err 侧只比**判定**不比正文：L07 参考版
//! 的 P3 三档（`Absurd`/`Undecided`/`Fuel`）在孪生版仍是 bool，**未镜像段
//! 仍可能出现判定分裂**（例如可达性探测把"判不出"当可达/不可达的边界），
//! 已由下方新增的实现级回归钉（R1 空类型零臂 match、P1 两跳环、P2 预算）
//! 部分覆盖；发现新的分裂时按"新钉 + 说明"处理，而不是放宽判据。
//!
//! 深递归（依赖匹配的精化合一链、深值 quote）远超测试线程默认 2MB 栈，
//! 两侧都在 256MB 栈线程里跑（L07 tests.rs 的 64MB 惯例再放宽——快版
//! quote 分支体重求值 + 参考版递归 quote 的深度都吃栈）。


#[path = "../src/list.rs"]
mod list;

#[path = "../src/parser_lib.rs"]
mod parser_lib;
#[path = "../src/parser_lib_resilient.rs"]
mod parser_lib_resilient;

#[path = "../src/L07_sum_type/mod.rs"]
mod L07_sum_type;

use L07_sum_type::bump_spine_iter as fast;
use L07_sum_type::FILE_IO_LOCK;

/// 在大栈线程里跑参考版 `run`。
fn run_basic(src: &str) -> Result<String, L07_sum_type::Error> {
    let input = src.to_owned();
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || L07_sum_type::run(&input, 0))
        .unwrap()
        .join()
        .unwrap()
}

/// 在大栈线程里跑快版 `run_fast`。
fn run_fast(src: &str) -> Result<String, L07_sum_type::Error> {
    let input = src.to_owned();
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || fast::run_fast(&input, 0))
        .unwrap()
        .join()
        .unwrap()
}

/// Oracle：参考版与性能版的 Ok 输出逐字节一致；Err 判定一致。
fn assert_parity(src: &str) {
    let b = run_basic(src);
    let f = run_fast(src);
    match (&b, &f) {
        (Ok(b), Ok(f)) => assert_eq!(
            b, f,
            "Ok 输出双实现不一致，src:\n{src}\n--- basic ---\n{b}--- fast ---\n{f}"
        ),
        (Err(_), Err(_)) => {}
        _ => panic!(
            "判定不一致（basic={}，fast={}），src:\n{src}",
            b.map(|_| "Ok").unwrap_or("Err"),
            f.map(|_| "Ok").unwrap_or("Err")
        ),
    }
}

// 基础与 builtin
// --------------------------------------------------------------------------------

#[test]
fn parity_demo_src() {
    // DEMO 全串：enum + 依赖 match + 字符串 builtin + 文件 IO + 可变全局
    // （两个实现先后跑，各自写删同一文件，幂等；文件 IO 经锁串行）
    let _guard = FILE_IO_LOCK.lock().unwrap();
    assert_parity(L07_sum_type::DEMO_SRC);
}

#[test]
fn parity_u_enum_strings() {
    for src in [
        "println U\n",
        "println \"hello\"\n",
        "def s : String = \"abc\"\nprintln s\n",
        // builtin 组：拼接 / 判等 / 缩进 / 部分应用卡住 / 动态类型
        "def c : String = string_concat \"foo\" \"bar\"\nprintln c\n",
        "println (str_eq \"foo\" \"foo\")\nprintln (str_eq \"foo\" \"bar\")\n",
        "def f = s => string_concat s\nprintln f\n",
        "def st : U = string_to_global_type \"String\"\nprintln st\n",
        "def st : U = string_to_global_type \"Missing\"\nprintln st\n",
        "def ind = str_indent2 \"line1\nline2\"\nprintln ind\n",
        // 可变全局族
        "def store : U = create_global \"k\" \"v\"\ndef upd : U = change_mutable \"k\" (s => string_concat s \"!\")\ndef g1 : String = get_global \"k\"\nprintln g1\n",
        "def g3 : String = get_global_default \"nope\" \"fb\"\nprintln g3\n",
        "def v : String = get_global \"missing\"\nprintln v\n",
        // 字面量合一自反性（unify 缺 (LiteralIntro,LiteralIntro) 臂的回归）
        "enum Eq[A](x: A, y: A) {\n    refl[a: A] -> Eq[A] a a\n}\n\ndef ok: Eq[String] \"ab\" \"ab\" = refl\n\nprintln \"literal-eq\"\n",
        // 含字面量实参的卡住 prim 自等式（同缺臂的另一形态）
        "enum Eq[A](x: A, y: A) {\n    refl[a: A] -> Eq[A] a a\n}\n\ndef p(x: String): String = string_concat x \"a\"\n\ndef ok(x: String): Eq[String] (p x) (p x) = refl\n\nprintln \"prim-eq\"\n",
        // 不同字面量仍必须被拒（两侧 Err）
        "enum Eq[A](x: A, y: A) {\n    refl[a: A] -> Eq[A] a a\n}\n\ndef bad: Eq[String] \"ab\" \"cd\" = refl\n",
    ] {
        assert_parity(src);
    }
}

// tests.rs 的既有用例源码（enum / match / GADT / 等式推理 / 卡住 match 各形态）
// --------------------------------------------------------------------------------

#[test]
fn parity_tests_rs_basic() {
    // test_basic：ADT + 多态 + 高阶函数 + map/Option
    assert_parity(
        r#"
enum Bool {
    true
    false
}

enum Nat {
    zero
    succ(x: Nat)
}

enum List[A] {
    nil
    cons(head: A, tail: List[A])
}

def listid(x: List[Bool]): List[Bool] = x

def create0: List[Bool] = nil

def create1: List[Bool] = cons true nil

def create2: List[Bool] = cons true (cons false nil)

def two = succ (succ zero)

def not(x: Bool): Bool =
    match x {
        case true => false
        case false => true
    }

println (not true)

def add(x: Nat, y: Nat) =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def mul(x: Nat, y: Nat) =
    match x {
        case zero => zero
        case succ(n) => add y (mul n y)
    }

def four = add two two

println four

def is_zero(x: Nat): Bool =
    match x {
        case zero => true
        case succ(n) => false
    }

println (is_zero zero)

println (is_zero four)

enum Option[T] {
    Some(t: T)
    None
}

def map[R, X](x: Option[R], f: R -> X): Option[X] =
    match x {
        case None => None
        case Some(t) => Some (f t)
    }

def some_four = Some four

def is_false = map (some_four) (x => is_zero x)

println "Option(false) is"
println is_false

println (mul two four)
"#,
    );
}

#[test]
fn parity_tests_rs_index() {
    // test_index：索引族 Eq / Vec、构造子返回类型、投影
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl[a: A] -> Eq[A] a a
}

def two = succ (succ zero)

def three = succ (succ (succ zero))

def test: Eq two two = refl

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def t = cons zero (cons two (cons three (cons two nil)))

println t.len

def head[T, L: Nat](x: Vec[T] (succ L)): T =
    match x {
        case cons(x, _) => x
    }

println (head (cons zero nil))

def length[T, l: Nat](x: (Vec[T] l)): Nat =
    match x {
        case nil => zero
        case cons(_, xs) => succ (xs.len)
    }
"#,
    );
}

#[test]
fn parity_tests_rs_dependent_match() {
    // test_dependent_match + test_dependent_match_nested_eval：索引精化
    // 传播到分支体与返回类型、嵌套 match 的 scrutinee 是计算出的值
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def t[len: Nat](x: Vec[Nat] len, y: Vec[Nat] len): Vec[Nat] (succ len) =
    match x {
        case nil => cons zero nil
        case cons(x, xs) => match y {
            case cons(y, ys) => cons x (t xs ys)
        }
    }
"#,
    );
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def t[len: Nat](x: Vec[Nat] len, y: Vec[Nat] len): Vec[Nat] (succ len) =
    match x {
        case nil => cons zero nil
        case cons(x, xs) => match y {
            case cons(y, ys) => match t xs ys {
                case cons(z, zs) => cons zero (cons zero zs)
            }
        }
    }
"#,
    );
}


/// **已知分裂（2026-12-08，待移植）**：`mul_succ_left` 上 REF = Ok、TWIN = Err。
///
/// 参考版在 `unify` 入口、`force` 之前加了「同名全局 + 实参逐对相等」的捷径
/// （见 `src/L07_sum_type/unification.rs` 与 docs §6.1h），迭代版 `unify_iter`
/// 还没有等价工作项，所以在同一条递归证明链上仍发散。
///
/// **撤销条件**：把同一捷径移植到 `bump_spine_iter::unify_iter`（在 `UItem::Pair`
/// 弹出、`force` 之前插入「同 tag = Decl 且同名 => 排队比 spine」），然后本测试
/// 改为 `assert_parity(src)`。在此之前它是**已知差异的钉子**，不是免罪符。
#[test]
fn known_split_mul_succ_left_twin_weaker() {
    let src = r#"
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

def asl(n: Nat, m: Nat): Eq (nat_add (succ n) m) (succ (nat_add n m)) =
    match m {
        case zero => refl[Nat] (succ n)
        case succ(k) => cong_succ (asl n k)
    }

def ac(n: Nat, m: Nat, k: Nat): Eq (nat_add (nat_add n m) k) (nat_add n (nat_add m k)) =
    match k {
        case zero => rfl
        case succ(l) => cong_succ (ac n m l)
    }

def msl(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (nat_add (nat_mul n m) m) =
    match m {
        case zero => rfl
        case succ(k) =>
            let p1 = cong (nat_add (succ n)) (msl n k);
            let p2 = asl n (nat_add (nat_mul n k) k);
            let p3 = symm (cong succ (ac n (nat_mul n k) k));
            trans p1 (trans p2 p3)
    }
"#;
    let b = run_basic(src);
    let f = run_fast(src);
    assert!(
        b.is_ok(),
        "参考版应接受 mul_succ_left（2026-12-08 修复）；实际：{:?}",
        b.map(|_| "Ok")
    );
    assert!(
        f.is_err(),
        "已知分裂已消失（孪生版也接受了）——请改成 assert_parity 并删除 docs §6.1h 的分叉条目"
    );
}

#[test]
fn parity_tests_rs_eq_reasoning() {
    // test_eq_reasoning：cong / symm / trans / rfl
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def rfl[A][a: A]: Eq a a =
    refl a

def cong[A, B, f: A -> B, x: A, y: A](e: Eq x y): Eq (f x) (f y) =
    match e {
        case refl(a) => refl (f a)
    }

def symm[A, x, y: A](e: Eq[A] x y): Eq[A] y x =
    match e {
        case refl(a) => refl[A] a
    }

def trans[A, x, y, z: A](e1: Eq[A] x y, e2: Eq[A] y z): Eq[A] x z =
    match e1 {
        case refl(a) => e2
    }
"#,
    );
}

#[test]
fn parity_tests_rs_lambda_strings() {
    // test_lambda_calculus_and_strings：纯依赖 λ 演算 + 字符串内建 + enum
    assert_parity(
        r#"
def Eq[A : U](x: A, y: A): U = (P : A -> U) -> P x -> P y
def refl[A : U, x: A]: Eq[A] x x = _ => px => px

def the(A : U)(x: A): A = x

def m : U -> U -> U -> U = _
def test = a => b => c => the (Eq (m a b c) (m c b a)) refl

def pr1 = f => x => f x

def Nat : U =
    (N : U) -> (N -> N) -> N -> N
def mul : Nat -> Nat -> Nat =
    a => b => N => s => z => a _ (b _ s) z
def ten : Nat =
    N => s => z => s (s (s (s (s (s (s (s (s (s z)))))))))
def hundred = mul ten ten

println hundred

def mystr = "hello world"

def add_tail(x: String): String = string_concat x "!"

def mystr2 = add_tail mystr

println mystr2

enum Bool {
    true
    false
}

enum Nat {
    zero
    succ(x: Nat)
}

def two = succ (succ zero)

def add(x: Nat, y: Nat): Nat =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def four = add two two

println four
"#,
    );
}

#[test]
fn parity_tests_rs_generic_and_catch_all() {
    // test_generic_match + test_catch_all_mixed
    assert_parity(
        r#"
enum Bool {
    true
    false
}

enum Nat {
    zero
    succ(x: Nat)
}

enum List[A] {
    nil
    cons(head: A, tail: List[A])
}

def length(x: List[Bool]): Nat =
    match x {
        case nil => zero
        case cons(h, t) => succ (length t)
    }

println (length (cons true (cons false nil)))

def add(x: Nat, y: Nat) =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def sum(x: List[Nat]): Nat =
    match x {
        case nil => zero
        case cons(h, t) => add h (sum t)
    }

println (sum (cons (succ zero) (cons (succ (succ zero)) nil)))
"#,
    );
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Bool {
    true
    false
}

def is_zero(x: Nat): Bool =
    match x {
        case zero => true
        case other => false
    }

println (is_zero zero)
println (is_zero (succ zero))

def const_zero(x: Nat): Nat =
    match x {
        case n => zero
        case zero => zero
        case succ(k) => succ k
    }

println (const_zero (succ (succ zero)))
"#,
    );
}

#[test]
fn parity_tests_rs_gadt() {
    // test_gadt_accessible（Ok）+ test_projection_typing（Ok）
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def only_nil(v: Vec[Nat] zero): Nat =
    match v {
        case nil => zero
    }
"#,
    );
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def two = succ (succ zero)

def t = cons zero (cons two nil)

def n: Nat = t.len

def m: Nat = (cons two nil).len
"#,
    );
}

/// S1 回归钉（FINDING-struct-eq-pending）：参考版 `struct_eq` 曾漏比卡住
/// match 的 pending 值，使 `refl` 能证明两个闭实例化不同的函数相等；孪生版
/// 一直正确 ⇒ 修复前该用例是 run=Ok / run_fast=Err 的判定分裂。现在两侧都
/// 必须拒绝。
#[test]
fn parity_struct_eq_match_pending() {
    const SRC: &str = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def pfun(n: Nat): Nat -> Nat =
    match n {
        case zero => k => k
        case succ(j) => k => k
    }

def f(x: Nat): Nat =
    match (pfun x zero) {
        case zero => zero
        case succ(m) => succ m
    }

def g(x: Nat): Nat =
    match (pfun x (succ zero)) {
        case zero => zero
        case succ(m) => succ m
    }

def bad : Eq[Nat -> Nat] f g =
    refl f
"#;
    // 显式"两侧都拒绝"：防止未来某侧把该输入静默改成 Ok 后，assert_parity
    // 的 Err/Err 分支反而变成空转绿。
    let b = run_basic(SRC);
    let f = run_fast(SRC);
    assert!(
        b.is_err(),
        "参考版应拒绝（struct_eq 漏比 pending 会把 refl 证出来），basic={b:?}\nsrc:\n{SRC}"
    );
    assert!(
        f.is_err(),
        "孪生版应拒绝（结构快路径须报 pending 不同），fast={f:?}\nsrc:\n{SRC}"
    );
    assert_parity(SRC);
}

/// P1 孪生跟修守卫：浅 occurs 只挡单步环；经模式槽中转的两跳环
/// （`x := a`、`a := succ x`）组合出的 σ 循环，两侧都必须拒绝。
#[test]
fn parity_occurs_transitive_chain() {
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def bad(x: Nat, e: Eq[Nat] x (succ x)): Nat =
    match e {
        case refl(a) => zero
    }
"#,
    );
}

/// R1 回归钉（review `FINAL.md` F1，2026-11-08）：**合法的空类型零臂 match**
/// 必须被两侧接受。`T Bool` / `T String` 都没有可达构造子（构造子 `c` 返回
/// `T Nat`，与 `Bool`/`String` 的位置不相容）⇒ 零臂 match 是空类型消去。
/// 修复前参考版把 `String ≐ Nat` 这类冲突分档成 `Undecided`（判不出来）而
/// 拒绝；`Bool ≐ Nat` 走 Sum×Sum 分档成 Absurd 而接受——同一语义两种判定。
/// 现在两侧都应 Ok 且输出逐字节一致（`println "ok"`）。
#[test]
fn parity_empty_type_zero_arm_match() {
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Bool {
    true
    false
}

enum T(A : U) {
    c -> T Nat
}

def f1(e: T Bool): Nat =
    match e { }

def f2(e: T String): Nat =
    match e { }

println "ok"
"#,
    );
}

/// P13 回归钉（L07-RISKS）：两个递归 def 的卡住索引方程互比。
///
/// 结构快路径失效后双实现都会逐层重求值分支体——参考版与孪生版现在同用
/// `MATCH_CMP_BUDGET`（总次数 64 / 每顶层合一入口一份 / 快路径后计数，
/// review R3 已对齐）。缺任一侧的预算都会退化成分钟级：修复前参考版 256 s、
/// 孪生版 26.3 s（debug）。两侧判定必须一致（Err），且各自耗时 < 10 s。
#[test]
fn parity_stuck_match_equation_bounded() {
    let src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def add(x: Nat, y: Nat): Nat =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def f(x: Nat, y: Nat, e: Eq[Nat] (add x zero) (add y zero)): Nat =
    match e {
        case refl(a) => a
    }
"#;
    assert_parity(src);
    // 耗时上界（review R3/R4）：两侧预算都失效时唯一的下限是 fuel 池
    // （修复前参考版 256 s、孪生版 26.3 s）；预算生效后应回到有界时间。
    // 各 <10 s 是"预算确实生效"的宽容上界（debug + 大栈线程创建开销）。
    let t0 = std::time::Instant::now();
    let b = run_basic(src);
    let dt_basic = t0.elapsed();
    let t1 = std::time::Instant::now();
    let f = run_fast(src);
    let dt_fast = t1.elapsed();
    assert!(
        b.is_err() && f.is_err(),
        "两侧都应 Err（卡住 match 比较按不可判定保守失败）\nsrc:\n{src}\nbasic={b:?}\nfast={f:?}"
    );
    assert!(
        dt_basic < std::time::Duration::from_secs(10),
        "参考版耗时 {dt_basic:?} ≥ 10 s：MATCH_CMP_BUDGET 未生效"
    );
    assert!(
        dt_fast < std::time::Duration::from_secs(10),
        "孪生版耗时 {dt_fast:?} ≥ 10 s：MATCH_CMP_BUDGET 未生效"
    );
}

#[test]
fn parity_tests_rs_stuck_match() {
    // test_stuck_match_unify / _splice / _applied_with_outer_binder /
    // test_hole_in_branch：卡住 match 的合一、splice、外层 binder 实参
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Bool {
    true
    false
}

def V(n: Nat): U =
    match n {
        case zero => Bool
        case succ(m) => Bool
    }

def useV(n: Nat)(x: V n): V n = x

def intoV(n: Nat): V n =
    match n {
        case zero => true
        case succ(m) => false
    }

println (useV zero (intoV zero))
println (useV (succ zero) (intoV (succ zero)))
"#,
    );
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def f(n: Nat): Nat -> Nat =
    match n {
        case zero => succ
        case succ(k) => succ
    }

println f
println (f zero)
println ((f zero) zero)
"#,
    );
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def pick(n: Nat): Nat -> Nat =
    match n {
        case zero => k => k
        case succ(k) => k => succ k
    }

def test(m: Nat, j: Nat): Nat = (pick m) j

println test
"#,
    );
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Bool {
    true
    false
}

enum Eq[A](x: A, y: A) {
    refl[a: A] -> Eq[A] a a
}

def two = succ (succ zero)

def add(x: Nat, y: Nat) =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def mul(x: Nat, y: Nat) =
    match x {
        case zero => zero
        case succ(n) => add y (mul n y)
    }

def ck(x: Nat): Eq (add x x) (mul two x) =
    match x {
        case zero => refl[Nat][zero]
        case succ(xx) => _
    }

println "final"
"#,
    );
}

#[test]
fn parity_tests_rs_nested_patterns() {
    // test_nested_patterns + test_nested_pattern_outer_ref：嵌套模式 +
    // 深层绑定器的 de Bruijn 对齐
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum List[A] {
    nil
    cons(head: A, tail: List[A])
}

def add(x: Nat, y: Nat) =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def second_or_zero(x: List[Nat]): Nat =
    match x {
        case nil => zero
        case cons(h, nil) => zero
        case cons(h, cons(h2, t)) => h2
    }

println (second_or_zero (cons (succ zero) (cons (succ (succ zero)) nil)))
println (second_or_zero (cons (succ zero) nil))
println (second_or_zero nil)
"#,
    );
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum List[A] {
    nil
    cons(head: A, tail: List[A])
}

def add(x: Nat, y: Nat) =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def second_or(x: List[Nat], d: Nat): Nat =
    match x {
        case nil => d
        case cons(h, nil) => add h d
        case cons(h, cons(h2, t)) => add h2 d
    }

println (second_or nil (succ zero))
println (second_or (cons (succ (succ zero)) nil) (succ zero))
println (second_or (cons zero (cons (succ (succ (succ zero))) nil)) (succ zero))
"#,
    );
}

#[test]
fn parity_tests_rs_recursive_defs() {
    // test_recursive_defs：自递归 + 后定义引用先定义（decl 表自引用占位）
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Bool {
    true
    false
}

def even(x: Nat): Bool =
    match x {
        case zero => true
        case succ(n) => even n
    }

def odd(x: Nat): Bool =
    match x {
        case zero => false
        case succ(n) => even n
    }

println (even (succ (succ zero)))
println (odd (succ zero))
"#,
    );
}

#[test]
fn parity_tests_rs_eq_proofs() {
    // test_eq_add_zero_right / add_succ_right / add_comm / add_assoc /
    // mul_zero_right / mul_one_right / bits_adder：依赖递归函数的索引族
    // 等式推理（stuck match 与精化的组合推理全链路）
    let prefix = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def rfl[A][a: A]: Eq a a =
    refl a

def cong[A, B, f: A -> B, x: A, y: A](e: Eq x y): Eq (f x) (f y) =
    match e {
        case refl(a) => refl (f a)
    }

def cong_succ[x: Nat, y: Nat](e: Eq x y): Eq (succ x) (succ y) =
    cong[Nat][Nat][succ][x][y] e

def add(x: Nat, y: Nat) =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def mul(x: Nat, y: Nat) =
    match x {
        case zero => zero
        case succ(n) => add y (mul n y)
    }
"#;
    assert_parity(&format!(
        r#"{prefix}
def add_zero_right(a: Nat): Eq (add a zero) a =
    match a {{
        case zero => refl zero
        case succ(t) => cong_succ (add_zero_right t)
    }}
"#
    ));
    assert_parity(&format!(
        r#"{prefix}
def add_succ_right(a: Nat, b: Nat): Eq (add a (succ b)) (succ (add a b)) =
    match a {{
        case zero => rfl[Nat][succ b]
        case succ(t) => cong_succ (add_succ_right t b)
    }}
"#
    ));
    // add_comm（含 symm/trans 与 b 侧卡住的搬运）
    assert_parity(&format!(
        r#"{prefix}
def symm[A, x, y: A](e: Eq[A] x y): Eq[A] y x =
    match e {{
        case refl(a) => refl[A] a
    }}

def trans[A, x, y, z: A](e1: Eq[A] x y, e2: Eq[A] y z): Eq[A] x z =
    match e1 {{
        case refl(a) => e2
    }}

def add_zero_right(a: Nat): Eq (add a zero) a =
    match a {{
        case zero => refl zero
        case succ(t) => cong_succ (add_zero_right t)
    }}

def add_succ_right(a: Nat, b: Nat): Eq (add a (succ b)) (succ (add a b)) =
    match a {{
        case zero => rfl[Nat][succ b]
        case succ(t) => cong_succ (add_succ_right t b)
    }}

def add_comm(a: Nat, b: Nat): Eq (add a b) (add b a) =
    match a {{
        case zero => trans (refl b) (symm (add_zero_right b))
        case succ(t) => trans (cong_succ (add_comm t b)) (symm (add_succ_right b t))
    }}
"#
    ));
    // add_assoc
    assert_parity(&format!(
        r#"{prefix}
def add_assoc(a: Nat, b: Nat, c: Nat): Eq (add (add a b) c) (add a (add b c)) =
    match a {{
        case zero => rfl
        case succ(t) => cong_succ (add_assoc t b c)
    }}
"#
    ));
    // mul_zero_right / mul_one_right（let 绑定的中间引理）
    assert_parity(&format!(
        r#"{prefix}
def trans[A, x, y, z: A](e1: Eq[A] x y, e2: Eq[A] y z): Eq[A] x z =
    match e1 {{
        case refl(a) => e2
    }}

def mul_zero_right(n: Nat): Eq[Nat] (mul n zero) zero =
    match n {{
        case zero => rfl
        case succ(k) => trans (refl (add zero (mul k zero))) (mul_zero_right k)
    }}
"#
    ));
    assert_parity(&format!(
        r#"{prefix}
def trans[A, x, y, z: A](e1: Eq[A] x y, e2: Eq[A] y z): Eq[A] x z =
    match e1 {{
        case refl(a) => e2
    }}

def add_zero_left(m: Nat): Eq[Nat] (add zero m) m =
    rfl

def mul_one_right(n: Nat): Eq[Nat] (mul n (succ zero)) n =
    match n {{
        case zero => rfl[Nat][zero]
        case succ(k) =>
            let ih = mul_one_right k;
            let lemma: Eq[Nat] (add (succ zero) k) (succ k) = cong_succ (add_zero_left k);
            trans (cong[Nat][Nat][add (succ zero)][mul k (succ zero)][k] ih) lemma
    }}
"#
    ));
    // bits_adder（L13 迁移：Vec[Bool] 递归全加器，嵌套模式 + 隐式槽）
    assert_parity(
        r#"
enum Bool {
    true
    false
}

enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

enum Product[A, B] {
    product(a: A, b: B)
}

def half_adder(lhs: Bool, rhs: Bool): Product[Bool][Bool] =
    match lhs {
        case false => product false rhs
        case true => match rhs {
            case false => product false true
            case true => product true false
        }
    }

def full_adder(lhs: Bool, rhs: Bool, carrier: Bool): Product[Bool][Bool] =
    match lhs {
        case false => half_adder rhs carrier
        case true => match rhs {
            case false => half_adder true carrier
            case true => product true carrier
        }
    }

def bits_adder_carrier[len: Nat](lhs: Vec[Bool] len, rhs: Vec[Bool] len, carrier: Bool): Vec[Bool] (succ len) =
    match lhs {
        case nil => cons carrier nil
        case cons[_](n, taill) => match rhs {
            case cons[_](m, tailr) => match bits_adder_carrier taill tailr carrier {
                case cons[_](c, tail) => match full_adder n m c {
                    case product(a, b) => cons a (cons b tail)
                }
            }
        }
    }

def bits_adder[len: Nat](lhs: Vec[Bool] len, rhs: Vec[Bool] len): Vec[Bool] (succ len) =
    bits_adder_carrier lhs rhs false

println bits_adder (cons true nil) (cons false nil)
"#,
    );
}

// Err 判定 parity（名称不在 scope / icit 失配 / match 不完整 / 分支不可达 /
// can't unify）
// --------------------------------------------------------------------------------

#[test]
fn parity_error_cases() {
    for src in [
        // 名称不在 scope
        "println nope\n",
        // icit 失配
        "def g : U -> U -> U = x => y => x\nprintln (g U)\n",
        // 命名 λ 不可推断
        "def h = [B = x] y => y\nprintln h\n",
        // 字面量 vs U
        "def bad : U = \"not a type\"\nprintln bad\n",
        // match 不能被推断
        "enum Bool {\n    true\n    false\n}\ndef bad =\n    match true {\n        case true => false\n    }\n",
    ] {
        assert_parity(src);
    }
    // match 不完整：缺少构造子
    assert_parity(
        r#"
enum Bool {
    true
    false
}

def bad(x: Bool): Bool =
    match x {
        case true => false
    }
"#,
    );
    // 分支不可达：Vec[Nat] zero 上没有 cons
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def bad(v: Vec[Nat] zero): Nat =
    match v {
        case cons(x, xs) => x
    }
"#,
    );
    // can't unify：Eq two three 不可证
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl[a: A] -> Eq[A] a a
}

def two = succ (succ zero)

def three = succ (succ (succ zero))

def bad: Eq two three = refl
"#,
    );
    // can't unify：卡住内建（string_concat 实参非字面量）不无条件判等
    assert_parity(
        r#"
enum Eq[A : U](x : A, y : A) {
    refl(x : A) -> Eq[A] x x
}

def bad(x: String, y: String, z: String): Eq[String] (string_concat x y) (string_concat x z) =
    refl [String] (string_concat x y)

println bad
"#,
    );
    // 已登记名不冒充 String（宽松臂把关）
    assert_parity(
        r#"
def bad : String = get_global "file_delete"
println bad
"#,
    );
}

// 2026-09-18 评审修复轮的 parity 钉：嵌套覆盖检查 / stale-solvable 臂序
// 污染 / 构造子良构性——双实现对判定（Ok/Err）与 Ok 输出逐字节一致。
// --------------------------------------------------------------------------------

#[test]
fn parity_review_fixes_2026_09_18() {
    for src in [
        // P0 嵌套覆盖缺失：缺 cons(h, cons(..))——两版都应 Err（不完整）
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum List[A] {
    nil
    cons(head: A, tail: List[A])
}

def f(x: List[Nat]): Nat =
    match x {
        case nil => zero
        case cons(h, nil) => h
    }
"#,
        // P0 三层嵌套：深度 2 位置缺 cons
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum List[A] {
    nil
    cons(head: A, tail: List[A])
}

def f(x: List[Nat]): Nat =
    match x {
        case nil => zero
        case cons(h, nil) => h
        case cons(h, cons(h2, nil)) => h2
    }
"#,
        // P1 stale-solvable：big 在前 + 荒谬 ident 臂 + mk 兜底——
        // 修复前参考版臂序依赖（big 前静默接受），两版都应 Err（不可达）
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum W(f: Nat -> Nat) {
    big(a: Nat, b: Nat, c: Nat, d: Nat) -> W (n => succ zero)
    mk -> W (n => succ zero)
    ident -> W (n => n)
}

def t(w: W (n => succ zero)): Nat =
    match w {
        case big(a, b, c, d) => a
        case ident => zero
        case mk => succ zero
    }
"#,
        // P1 构造子良构性：ret 不是本 enum（phantom 构造子）
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Foo {
    c -> Nat
}
"#,
        // P1 构造子良构性：隐式参数位特化（Foo[Bool]）
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Bool {
    true
    false
}

enum Foo[A] {
    c -> Foo[Bool]
}
"#,
    ] {
        assert_parity(src);
    }
    // 正向对照 ①：构造子重绑定参数（p[A,B] -> Pack[A][B] a b）合法，
    // 两版 Ok 输出逐字节一致
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Bool {
    true
    false
}

enum Pack[A, B](x: A, y: B) {
    p[A, B](a: A, b: B) -> Pack[A][B] a b
}

def sw: Pack[Nat][Bool] zero true = p[Nat][Bool] zero true
println sw.y
"#,
    );
    // 对照 ②：索引精化下的嵌套可达性 + 臂荒谬——Vec 长度恰 2 上 nil 臂
    // 不可达（Err），且尾部（长度 1）上 cons(h2,t) 不可达不触发——两版
    // 判定一致（Err 侧）
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def f(v: Vec[Nat] (succ (succ zero))): Nat =
    match v {
        case nil => zero
        case cons(h, nil) => h
        case cons(h, cons(h2, t)) => h2
    }
println (f (cons zero (cons zero nil)))
"#,
    );
}

// 深负载：church / strchain / globals / match 链 / 多 enum 依赖索引
// --------------------------------------------------------------------------------

fn parse_or_panic(src: &str) -> Vec<fast::SourceDecl> {
    match fast::parse(src, 0) {
        Ok(ast) => ast,
        Err(e) => panic!("parse failed: {e}\nsrc:\n{src}"),
    }
}

#[test]
fn deep_workloads_parity() {
    // church：2^(k+1) 翻倍链（nf 节点数 = 2n + 4）
    let src = fast::church_src(8);
    let ast = parse_or_panic(&src);
    let n = 1u64 << 9;
    let basic = {
        let ast = ast.clone();
        std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(move || L07_sum_type::bench_check(&ast))
            .unwrap()
            .join()
            .unwrap()
    };
    let mut t = fast::Tycker::new();
    assert!(t.bench_check(&ast), "church 未通过（fast）");
    assert!(basic, "church 未通过（basic）");
    let basic_nf = {
        let ast = ast.clone();
        std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(move || L07_sum_type::bench_check_nf(&ast))
            .unwrap()
            .join()
            .unwrap()
    };
    assert_eq!(t.bench_check_nf_memo(&ast), basic_nf, "church nf 节点数");
    assert_eq!(basic_nf, 2 * n + 4, "church nf 公式");
    // Ok 输出互检（含 println）
    assert_parity(&format!("{}println p_8\n", fast::church_src(8)));

    // strchain：builtin 触发链（nf 节点数 = 1）
    let src = fast::strchain_src(9);
    let ast = parse_or_panic(&src);
    assert!(t.bench_check(&ast), "strchain 未通过");
    assert_eq!(t.bench_check_nf_memo(&ast), 1, "strchain nf 节点数");
    let src_print = fast::strchain_src(5) + "println s0\n";
    assert_parity(&src_print);

    // globals：可变全局 + 重入 prim（nf 节点数 = 1）
    let src = fast::globals_src(9);
    let ast = parse_or_panic(&src);
    assert!(t.bench_check(&ast), "globals 未通过");
    assert_eq!(t.bench_check_nf_memo(&ast), 1, "globals nf 节点数");

    // match 链：自递归依赖 match（编译期特化 + 运行时首匹配）
    let src = fast::match_src(6);
    let ast = parse_or_panic(&src);
    assert!(t.bench_check(&ast), "match 链未通过");
    let basic_nf = {
        let ast = ast.clone();
        std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(move || L07_sum_type::bench_check_nf(&ast))
            .unwrap()
            .join()
            .unwrap()
    };
    assert_eq!(t.bench_check_nf_memo(&ast), basic_nf, "match 链 nf 节点数");
    assert_parity(&src);
    // 卡住 match 的深 parity：递归函数值直接打印（分支体简化表 quote 的
    // 发散路径）
    assert_parity(
        &format!(
            "{}def g(m : Nat) : Nat = succ (f_6 m)\nprintln g\n",
            fast::match_src(6)
        ),
    );

    // enum 负载：多 enum + Vec 风格 GADT + 索引等式 + 投影 + 递归 length
    assert_parity(&fast::enum_src());
}

#[test]
fn parity_stuck_prim_and_match_mix() {
    // 卡住 match（实参非字面量的 builtin）+ 卡住投影 + pending 应用链
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def f(n: Nat): String -> String =
    match n {
        case zero => s => string_concat s "!"
        case succ(k) => s => string_concat "!" s
    }

println (f zero "a")
println (f (succ zero) "a")
println (f zero)
println f
"#,
    );
    // 投影 + 卡住投影的 unify / quote
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def two = succ (succ zero)

def t = cons two nil

def useLen[L: Nat](v: Vec[Nat] L): Nat = v.len

println (useLen t)
"#,
    );
}

#[test]
fn steady_state_reuse() {
    // 稳态复用：同一 Tycker 连续多轮（decl 表 / mutable_map / pm 事实表轮
    // 清空），输出与每轮新建的一致
    let _guard = FILE_IO_LOCK.lock().unwrap();
    let src = L07_sum_type::DEMO_SRC;
    let steady_src = src.to_owned();
    let r1 = std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || {
            let mut steady = fast::Tycker::new();
            steady.run_input(&steady_src, 0).unwrap()
        })
        .unwrap()
        .join()
        .unwrap();
    let steady_src = src.to_owned();
    let r2 = std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || {
            let mut steady = fast::Tycker::new();
            steady.run_input(&steady_src, 0).unwrap();
            steady.run_input(&steady_src, 0).unwrap()
        })
        .unwrap()
        .join()
        .unwrap();
    let fresh = run_fast(src).unwrap();
    assert_eq!(r1, r2, "稳态两轮不一致");
    assert_eq!(r1, fresh, "稳态与一次性不一致");
}

// 第一轮评审回归（快版/参考版行为分歧的复现用例）
// --------------------------------------------------------------------------------

#[test]
fn parity_review1_obj_lenient_flex_arms() {
    // 宽松臂遇中性链类型（裸 Rigid 头的 `F Nat`）：参考版干净 Err，快版
    // 曾因链头未验 tag 直接 v_xcell_of 解引用打包立即数（野指针读）。
    // 两侧都必须 Err（宽松臂只放行卡住 Decl/Prim 头）。
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def bar (F : U -> U) (x : F Nat) : String = x
"#,
    );

    // 卡住投影带实参链（HK_OBJ 路径）：def 期 eval 把 use3 的体卡成
    // Obj(stuck-match, g, [Nat])，引用期归约走 eval 期的选支 + 投影命中
    // （ObjSel + β）。`println use3` 覆盖卡住 Obj 链的 quote 与 force 的
    // HK_OBJ miss 重建；force 的"投影命中 + 实参 vapp1 β"路径需要 receiver
    // 在创建与读取之间被解出，表面程序不可构造（评审逐臂对照背书，见
    // 7073447），此处看守的是 miss 重建 / quote / eval 命中三个伴生路径。
    assert_parity(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Box {
    mk(g: U -> U)
}

def getb (n : Nat) : Box =
    match n {
        case zero => mk (X => X)
        case succ(x) => mk (X => X)
    }

def use3 (n : Nat) : U = (getb n).g Nat

println use3
println (use3 zero)
println (use3 (succ zero))
"#,
    );

    // 投影命中发生在 eval 期（全局 ctor 值直接取 λ 字段再应用）
    assert_parity(
        r#"
enum Box {
    mk(g: U -> U)
}

def b1 : Box = mk (X => X)

def use4 : U = (b1.g) Nat

println use4
"#,
    );

    // ≥2 实参的 flex 链作 binder 注解：ty_precheck 须放行（参考版
    // `Val::Flex(_, _) => Ok(())` 不看 spine 形状；快版曾只看栈顶槽的 f，
    // 把 `?m a b` 误判成非 flex 而在预检拒绝）。前置断言参考版确实接受，
    // 避免 Err/Err 假绿。
    let flex_src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

def usef (a : U) (b : U) (T : _ a b) (u : T) : U = a

println (usef Nat Nat Nat zero)
"#;
    assert!(
        run_basic(flex_src).is_ok(),
        "回归前置条件：参考版应接受 flex 链注解\n{flex_src}"
    );
    assert_parity(flex_src);
}

// 本层归属钉子的回流（2026-09 跨章节用例清点）
// --------------------------------------------------------------------------------

// 下面两例钉的是 **L07 本层的修复**（2b4ff68「enum 无标注隐式参数域钉 U」），
// 但此前只存在于 `tests/l08_fast_parity.rs`——L07 侧仅有黑盒三轮的参考版
// 覆盖（`l07_blackbox_v3::pack_annotated_params`），孪生版无 parity 钉子。
// 现按「用例归属修复所在的章节」回流到本套件；L08 套件中的同名副本继续钉
// L08 自己那份代码（L08 的 `Decl::Enum` 臂曾丢失该钉，见 l08 处注释）。
// L07 无 `struct` 语法，故省略 L08 副本中的 struct 子源。

/// 多索引 GADT 的隐式参数无标注（域洞）：声明处域钉 U。构造子上显式供给
/// 枚举隐式实参 `p[Nat][Bool]` 是对域洞求解机制的回归钉——缺钉时
/// `?m Nat := U` 因 invert 倒序不了 Decl 头 spine 而误报 can't unify。
/// 注意参考版与快版曾**同缺**此钉（双向一致的 Err），普通 assert_parity
/// 查不出，须按 Ok 期望值断言。
#[test]
fn parity_multi_index_gadt_unannotated_impl_params() {
    let src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Bool {
    true
    false
}

enum Pack[A, B](x: A, y: B) {
    p[A, B](a: A, b: B) -> Pack[A][B] a b
}

enum Pack2[A : U, B : U](x: A, y: B) {
    p2[A, B](a: A, b: B) -> Pack2[A][B] a b
}

def sw: Pack[Nat][Bool] zero true = p[Nat][Bool] zero true

println sw
println sw.x
println sw.y

def un(p: Pack[Nat][Bool] zero true): Bool =
    match p {
        case p(a, b) => b
    }
println (un (p[Nat][Bool] zero true))

println (p2 zero false).x
"#;
    let expected = "Pack::p([Nat] [Bool] Nat::zero Bool::true)\n\
                    Nat::zero\n\
                    Bool::true\n\
                    Bool::true\n\
                    Nat::zero\n";
    let b = run_basic(src);
    let f = run_fast(src);
    let b = b.unwrap_or_else(|e| panic!("basic 应 Ok：{e:?}\nsrc:\n{src}"));
    let f = f.unwrap_or_else(|e| panic!("fast 应 Ok：{e:?}\nsrc:\n{src}"));
    assert_eq!(b, expected, "basic 输出不符，src:\n{src}");
    assert_eq!(f, expected, "fast 输出不符，src:\n{src}");
}

/// 多隐式无标注参数（`[A, B]`）时第 2+ 个参数的域是 fresh_meta 的
/// AppPruning 部分应用 meta（`?m A`）：使用点显式供给枚举隐式实参
/// （`p1[Nat][Bool]`）需解 `?m A := U`，invert 对非变量 spine 实参直接
/// Err → 误报 can't unify。声明处钉 U 后该 meta 不再产生。末源是显式标注
/// 的索引族形态，确认钉不影响既有合法写法。
#[test]
fn parity_enum_struct_impl_hole_pinned_u() {
    for src in [
        // enum：多隐式无标注参数 + 显式实例化（修复的原始触发形态）
        "enum Nat {\n    zero\n    succ(x: Nat)\n}\nenum Bool {\n    true\n    false\n}\nenum P1[A, B] {\n    p1[A, B](a: A, b: B) -> P1[A][B]\n}\nprintln (p1[Nat][Bool] zero true)\n",
        // enum：无标注隐式参数 + 注解处显式实例化 + 全显式构造子应用
        "enum Nat {\n    zero\n    succ(x: Nat)\n}\nenum Bool {\n    true\n    false\n}\nenum P1[A, B] {\n    p1[A, B](a: A, b: B) -> P1[A][B]\n}\ndef s1: P1[Nat][Bool] = p1[Nat][Bool][Nat][Bool] zero true\nprintln s1\n",
        // 显式标注的隐式域与显式索引不动：annotated 索引族形态仍通过
        "enum Nat {\n    zero\n    succ(x: Nat)\n}\nenum Q[A : U](a: A) {\n    q[A](a: A) -> Q[A] a\n}\ndef t: Q[Nat] zero = q[Nat] zero\nprintln t\n",
    ] {
        let b = run_basic(src);
        let f = run_fast(src);
        assert!(
            b.is_ok() && f.is_ok(),
            "两版都应 Ok（域钉 U 缺失会误报 can't unify），src:\n{src}\nbasic={b:?}\nfast={f:?}"
        );
        assert_parity(src);
    }
}

/// P0 回归钉：孪生 vapp1 经 VSub→闭包路径重入 eval_iter 会清空调用方
/// 在飞的 work 栈（2026-09-17 评审轮独立复现）。触发形态：match 臂内对
/// **let 绑定的 λ** 做多参应用，且结果流入类型注解——臂上下文经
/// subst_cxt 把 env 槽包成 VSub 后，Tm::Var 的 tag-1 快路径把 tag-7 的
/// VSub 当"非闭包"压进 vals，ChainWrap→vapp1 的 VSub 臂 force 出闭包，
/// 闭包臂用外层自己的 work/vals 重入 eval_iter，入口 clear 把外层任务
/// 静默丢弃——注解求值拿到截断的部分应用闭包而非 zero，快版误报
/// can't unify。修复：vapp1 的 VSub→闭包 β 改用本次私有草稿栈（force
/// 同款纪律）。
#[test]
fn parity_vsub_slot_applied_closure_workbuf() {
    let src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def h(n: Nat): Nat =
    let g : Nat -> Nat -> Nat = (x => (y => y));
    match n {
        case zero =>
            let a = g zero zero;
            let v : Vec[Nat] a = nil;
            zero
        case succ(m) => g m m }
println (h zero)
"#;
    let expected = "Nat::zero\n";
    let b = run_basic(src);
    let f = run_fast(src);
    let b = b.unwrap_or_else(|e| panic!("basic 应 Ok：{e:?}\nsrc:\n{src}"));
    let f = f.unwrap_or_else(|e| panic!("fast 应 Ok（workbuf 清栈已修）：{e:?}\nsrc:\n{src}"));
    assert_eq!(b, expected, "basic 输出不符，src:\n{src}");
    assert_eq!(f, expected, "fast 输出不符，src:\n{src}");
}

/// README §7.7 回归钉：孪生 arena 内 XCell::VSub 持有的 Rc<SubstV>
/// 克隆曾被 bump reset 跳过 Drop（跨轮慢泄漏）。修复 = wrap_sub 登记裸
/// 指针 + clear_round 逐指针归还。观察口：σ 链条目的存活计数
/// (SUBSTV_ALIVE)——同一 Tycker 连跑两轮含 match 精化的程序，每轮
/// 结束后计数都应回落到轮前基线。必须同线程跑（登记表是 thread_local）。
#[test]
fn fast_substv_reclaimed_across_rounds() {
    use std::sync::atomic::Ordering::Relaxed;
    let src = r#"enum Nat {
    zero
    succ(x: Nat)
}

enum List[A] {
    nil
    cons(head: A, tail: List[A])
}

def len[A](xs: List[A]): Nat =
    match xs {
        case nil => zero
        case cons(x, rest) => succ (len rest)
    }

def add(x: Nat, y: Nat) =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

println (add (len (cons zero (cons zero nil))) (succ zero))
"#;
    let base = fast::SUBSTV_ALIVE.load(Relaxed);
    // 同一 Tycker 复用两轮（LSP 式场景）：每轮 clear_round 都应归还 arena
    // 克隆——计数不回落 = 泄漏回归。
    let mut t = fast::Tycker::new();
    let out1 = t.run_input(src, 0).expect("第 1 轮应 Ok");
    let after1 = fast::SUBSTV_ALIVE.load(Relaxed);
    let out2 = t.run_input(src, 0).expect("第 2 轮应 Ok");
    let after2 = fast::SUBSTV_ALIVE.load(Relaxed);
    assert_eq!(out1, out2, "两轮输出应一致");
    assert_eq!(
        (after1, after2),
        (base, base),
        "σ 链条目跨轮未回收（arena 克隆泄漏）：base={base} after1={after1} after2={after2}"
    );
}
