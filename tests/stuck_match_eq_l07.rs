//! 跨层「`cong` 传假设」回归钉子（2026-12-02）。
//!
//! ## 缺陷是什么
//!
//! `cong f h` 里 `h` 是**假设**（rigid 变量），端点含卡住的 `match` 时，L07–L12 的
//! `unify` 会拒绝这个完全合法的推理。L13 不会。
//!
//! 典型触发：`h : Eq (nat_mul (succ n) k) (nat_add (nat_mul n k) k)` —— 两端各自卡在
//! 同一个 `match k` 上（经由 `nat_mul` / `nat_add` 两条展开路径）。`cong` 精化后要把
//! `f x` / `f y` 都归约再比，而 L07–L12 只走「结构相等快路径」，快路径失效后进
//! 「逐分支重求值」，递归 def 的分支体每层展开新的卡住 match（fresh rigid 层级递增、
//! 永不收敛）⇒ 耗尽预算 ⇒ 判 Undecided。
//!
//! ## 为什么 L07 的 82 个既有测试没兜住
//!
//! `src/L07_sum_type/tests.rs` 里 `cong` 只出现 2 次，且都是安全形态：`cong[全显式]`
//! 或 `cong succ e`。**没有任何用例让 `cong` 的假设端点卡在 `match`**。既有语料的
//! `add` 递归在**第一**参数（一步展开、不产生嵌套 match），而真实 prelude 的
//! `nat_mul` 递归在**第二**参数（展开后嵌一层 match）。
//!
//! ## 判定口径（三类）
//!
//! 1. **对照（必须永远 Ok）**：`ih` 一端抽象 / 两端同一个卡住项。
//! 2. **修复目标（2026-12-03 起应为 Ok）**：`cong` 传带卡住端点的假设。
//!    修复：`Match vs Match` 结构快路径失效后，对「两侧 env 长度不同」的
//!    情形按当前层级的**规范形（quote/readback）**判等（有预算守卫）。
//! 3. **安全阀（必须永远 Err）**：`rfl` 直接证两个**不同**的卡住项。这条断言的是
//!    **假命题**（它需要归纳证明，不是定义相等）。修复**不得**让它翻绿。
//!
//! 每条用例自带最小 `Nat`/`Eq`/`cong`/`nat_add`/`nat_mul`，**不依赖 prelude**。
//!
//! ## 语法注意
//!
//! L07–L12 的 `p_def` **不允许返回类型前换行**：`def f(...):` 换行再写 `Eq ... =` 会
//! 报 `parse error: leftover token`。所有用例的签名与返回类型必须同行。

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
"#;

fn check(input: &str) -> String {
    let input = input.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || L07_sum_type::run(&input, 0).unwrap_or_else(|e| panic!("check failed: {e:?}")))
        .unwrap()
        .join()
        .unwrap()
}

#[allow(dead_code)]
fn check_err(input: &str) -> String {
    let input = input.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || match L07_sum_type::run(&input, 0) {
            Err(e) => format!("{e:?}"),
            Ok(out) => panic!("expected error, got ok:\n{out}"),
        })
        .unwrap()
        .join()
        .unwrap()
}

// ══ 类 1：对照（必须永远 Ok）══════════════════════════════════════════════

#[test]
fn control_one_side_stuck_is_accepted() {
    let src = format!(
        r#"{BASE}
def step(n: Nat, k: Nat, ih: Eq (nat_mul (succ n) k) k): Eq (nat_add (succ n) (nat_mul (succ n) k)) (nat_add (succ n) k) =
    cong (nat_add (succ n)) ih
"#
    );
    check(&src);
}

#[test]
fn control_self_stuck_is_accepted() {
    let src = format!(
        r#"{BASE}
def same(n: Nat, k: Nat): Eq (nat_mul (succ n) k) (nat_mul (succ n) k) =
    rfl
"#
    );
    check(&src);
}

// ══ 类 2：修复目标（2026-12-03 修复后应为 Ok）══════════════════════════

#[test]
fn cong_over_stuck_hypothesis_is_accepted() {
    let src = format!(
        r#"{BASE}
def step(n: Nat, k: Nat, ih: Eq (nat_mul (succ n) k) (nat_add (nat_mul n k) k)): Eq (nat_add (succ n) (nat_mul (succ n) k)) (nat_add (succ n) (nat_add (nat_mul n k) k)) =
    cong (nat_add (succ n)) ih
"#
    );
    check(&src);
}

#[test]
fn nonrecursive_cong_over_stuck_is_accepted() {
    let src = format!(
        r#"{BASE}
def pred(n: Nat): Nat =
    match n {{
        case zero => zero
        case succ(m) => m
    }}

def step(n: Nat, k: Nat, ih: Eq (nat_mul (succ n) k) (nat_add (nat_mul n k) k)): Eq (pred (nat_mul (succ n) k)) (pred (nat_add (nat_mul n k) k)) =
    cong pred ih
"#
    );
    check(&src);
}

// ══ 类 2b：模式 binder 的 α-等价（2026-12-04 修复）══════════════════════════
//
// `PatternDetail::Bind` 携带源码名字，早期实现直接 `p1 == p2` 比较模式，
// 于是 `case x => x` 与 `case y => y` 被判成不同分支 ⇒ 同一个函数的两处
// 定义被反成不相等。模式的名字不是值的身份；两条分支体后续在相同的
// fresh rigid 槽下比较，位置对齐由模式骨架保证。

#[test]
fn alpha_equivalent_match_binders_are_accepted() {
    let src = format!(
        r#"{BASE}
def f(n: Nat): Nat =
    match n {{
        case x => x
    }}

def g(n: Nat): Nat =
    match n {{
        case y => y
    }}

def alpha(n: Nat): Eq[Nat] (f n) (g n) =
    refl (f n)
"#
    );
    check(&src);
}

/// 反方向仍必须拒绝：构造子不同（`zero` vs `succ`）不是 α-改名。
#[test]
fn distinct_constructors_still_rejected() {
    let src = format!(
        r#"{BASE}
def f(n: Nat): Nat =
    match n {{
        case zero => zero
    }}

def g(n: Nat): Nat =
    match n {{
        case succ(m) => m
    }}

def bad(n: Nat): Eq[Nat] (f n) (g n) =
    refl (f n)
"#
    );
    let _ = check_err(&src);
}

// ══ 类 3：安全阀（必须永远 Err）══════════════════════════════════════════

#[test]
fn safety_rfl_over_inductive_claim_must_stay_rejected() {
    let src = format!(
        r#"{BASE}
def bogus(n: Nat, k: Nat): Eq (nat_add (succ n) (nat_mul (succ n) k)) (nat_add (succ n) (nat_add (nat_mul n k) k)) =
    rfl
"#
    );
    let _ = check_err(&src);
}
