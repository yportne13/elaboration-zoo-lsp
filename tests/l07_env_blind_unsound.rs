//! env-blind 快路径的**健全性反例**（2026-12-05）。
//!
//! 背景：实测把 `env_eq` 从 `Match/Match` 快路径里拿掉，`mul_succ_left` 在 L07 上变绿。
//! 但 `Val::Match(scrut, env, cases)` **是闭包**——`cases` 的自由索引指向 `env`，
//! 所以 env 在被用到的槽位上决定值。若两侧 scrutinee 相同、cases 相同，
//! 而被用到的 env 槽不同，二者**语义不同**。
//!
//! 本文件构造这样的用例：若 env-blind 快路径真的放行，健全性已被破坏。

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

// 只看 y 做 match，但在 zero 分支返回 x：
//   pick a b  ≡  b 是 zero 时得 a，否则得 b 的前驱。
def pick(x: Nat, y: Nat): Nat =
    match y {
        case zero => x
        case succ(n) => n
    }
"#;

fn run(src: &str) -> Result<(), String> {
    let s = src.to_owned();
    std::thread::Builder::new().stack_size(64 * 1024 * 1024)
        .spawn(move || elaboration_zoo_lsp::L07_sum_type::run(&s, 0).map(|_| ()).map_err(|e| format!("{e:?}")))
        .unwrap().join().unwrap()
}

/// **健全性钉子（2026-12-05，已在 docs §17.8 实测过）**：
///
/// 把 `env_eq` 从 `Match/Match` 快路径里拿掉，会让本用例**变绿**（假命题被证成）。
/// 因此这条测试是「不许走 env-blind 那条捷径」的**永久门禁**。
///
/// 撤销条件：只有当 `≡` 的判据能证明「env 在被读到的槽上相同」时，
/// 才可以考虑弱化 env 比较；在那之前**不得**放宽。
/// 健全性反例：`pick zero b` 与 `pick (succ zero) b` 在 `b = zero` 时分别是
/// `zero` 与 `succ zero`，**不相等**。用 `rfl` 证它们相等必须被拒。
///
/// 两侧的 `Val::Match` 有：相同 scrutinee（`b`）、相同 cases（同一个 def）、
/// 不同的捕获 env（x 槽一个是 `zero`、一个是 `succ zero`）。
/// env-blind 快路径会判相等 ⇒ **假命题被证成**。
#[test]
fn env_blind_fastpath_must_not_accept_this() {
    let src = format!(
        "{BASE}\ndef unsound(b: Nat): Eq (pick zero b) (pick (succ zero) b) = rfl\n"
    );
    let r = run(&src);
    assert!(
        r.is_err(),
        "健全性已被破坏：env-blind 快路径把 `pick zero b` 与 `pick (succ zero) b` 判成相等。\n  实际结果：{r:?}"
    );
}

/// 对照：两侧 **完全相同** 的调用必须接受（这是自反性应有的样子）。
#[test]
fn identical_call_is_accepted() {
    let src = format!("{BASE}\ndef ok(b: Nat): Eq (pick zero b) (pick zero b) = rfl\n");
    run(&src).unwrap_or_else(|e| panic!("同一调用应判等：{e}"));
}
