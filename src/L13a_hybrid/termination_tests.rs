//! L13a 终止性检查回归：健全的结构/SCT 判据 + 显式 `//#[trusted]` 指令。
//!
//! 主判据（termination.rs）：模式字段大小锚点 + 构造子重建 + size-change
//! termination 闭包。本文件钉住：
//! - 拒绝：直接自调用、零参循环证明、计算值/let 计算值实参、swap+sub、
//!   构造子包裹增长 `bad (succ k)`、把自身当值传；
//! - 接受：结构递归、嵌套 match 链、ping-pong swap（SCT 真正递减度量）、
//!   构造子重建（`myOfNat a` 小于 `myOfNat (succ a)`）、let 别名、
//!   元组 scrutinee 解构、inherent 方法自递归；
//! - `//#[trusted]` 只作用于紧随的 def，且预处理器等长替换不破坏 span。

use super::preprocess;

fn run_ok(src: &str) -> String {
    let src = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            super::prelude::run_with_core_prelude(&src, 0)
                .unwrap_or_else(|e| panic!("expected OK, got error: {e:?}"))
        })
        .unwrap()
        .join()
        .unwrap()
}

fn run_err(src: &str) -> String {
    let src = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || match super::prelude::run_with_core_prelude(&src, 0) {
            Err(e) => e.0,
            Ok(out) => panic!("expected termination error, got OK: {out}"),
        })
        .unwrap()
        .join()
        .unwrap()
}

const TERM: &str = "cannot prove termination of recursive call to";

#[test]
fn rejects_direct_self_call_with_param_arg() {
    let e = run_err("def loop(x: Nat): Nat = loop x\n");
    assert!(e.contains(TERM), "got: {e}");
    assert!(e.contains("'loop'"), "got: {e}");
}

#[test]
fn rejects_cyclic_zero_param_proof() {
    let e = run_err("def p: Eq 1 2 = p\n");
    assert!(e.contains(TERM) && e.contains("'p'"), "got: {e}");
}

#[test]
fn rejects_computed_argument() {
    let e = run_err(
        "def cs(n: Nat): Nat =\n    match n {\n        case zero => zero\n        case succ(k) => cs (nat_add k k)\n    }\n",
    );
    assert!(e.contains(TERM), "got: {e}");
}

#[test]
fn rejects_let_computed_argument() {
    let e = run_err(concat!(
        "def mydiv(x: Nat, y: Nat): Nat =\n",
        "    match x {\n",
        "        case zero => zero\n",
        "        case succ(_) =>\n",
        "            match y {\n",
        "                case zero => x\n",
        "                case succ(_) =>\n",
        "                    let sub = nat_sub x y;\n",
        "                    match sub {\n",
        "                        case zero => zero\n",
        "                        case succ(_) => mydiv sub y\n",
        "                    }\n",
        "            }\n",
        "    }\n",
    ));
    assert!(e.contains(TERM), "got: {e}");
}

#[test]
fn rejects_gcd_shape_swap_and_sub() {
    let e = run_err(concat!(
        "def g2(a: Nat, b: Nat): Nat =\n",
        "    match b {\n",
        "        case zero => a\n",
        "        case succ(_) =>\n",
        "            match nat_compare(a, b) {\n",
        "                case lt => g2(b, a)\n",
        "                case eq => a\n",
        "                case gt => g2(nat_sub(a, b), b)\n",
        "            }\n",
        "    }\n",
    ));
    assert!(e.contains(TERM), "got: {e}");
}

/// 健全性改进（L13 Level A 接受）：重建的 `succ k` 等于被匹配的 `n`，不严格更小。
#[test]
fn rejects_constructor_growth() {
    let e = run_err(concat!(
        "def bad(n: Nat): Nat =\n",
        "    match n {\n",
        "        case zero => zero\n",
        "        case succ(k) => bad (succ k)\n",
        "    }\n",
    ));
    assert!(e.contains(TERM), "got: {e}");
}

#[test]
fn accepts_structural_recursion() {
    let out = run_ok(concat!(
        "def s(n: Nat): Nat =\n",
        "    match n {\n",
        "        case zero => zero\n",
        "        case succ(k) => s k\n",
        "    }\n",
        "println (s 3)\n",
    ));
    assert_eq!(out.trim(), "0", "out: {out}");
}

#[test]
fn accepts_nested_match_chain() {
    let out = run_ok(concat!(
        "def ne(n: Nat): Nat =\n",
        "    match n {\n",
        "        case zero => zero\n",
        "        case succ(m) => match m {\n",
        "            case zero => zero\n",
        "            case succ(k) => ne k\n",
        "        }\n",
        "    }\n",
        "println (ne 5)\n",
    ));
    assert_eq!(out.trim(), "0", "out: {out}");
}

/// swap 组合：`weird b k` → `(b,k)` 经两步使原 (a,b) 都严格下降；SCT 闭包证明它终止。
#[test]
fn accepts_ping_pong_swap_by_sct() {
    let out = run_ok(concat!(
        "def weird(a: Nat, b: Nat): Nat =\n",
        "    match a {\n",
        "        case zero => b\n",
        "        case succ(k) => weird b k\n",
        "    }\n",
        "println (weird 3 5)\n",
    ));
    assert_eq!(out.trim(), "2", "out: {out}");
}

#[test]
fn accepts_constructor_reconstruction() {
    let out = run_ok(concat!(
        "enum MyInt {\n",
        "    myOfNat(n: Nat)\n",
        "    myNeg\n",
        "}\n",
        "def cm(x: MyInt): Nat =\n",
        "    match x {\n",
        "        case myOfNat(n) => match n {\n",
        "            case zero => zero\n",
        "            case succ(a) => succ (cm (myOfNat a))\n",
        "        }\n",
        "        case myNeg => zero\n",
        "    }\n",
        "println (cm (myOfNat 2))\n",
    ));
    assert_eq!(out.trim(), "2", "out: {out}");
}

#[test]
fn accepts_let_alias_of_pattern_field() {
    let out = run_ok(concat!(
        "def go(n: Nat): Nat =\n",
        "    match n {\n",
        "        case zero => zero\n",
        "        case succ(k) => let z = k; go z\n",
        "    }\n",
        "println (go 2)\n",
    ));
    assert_eq!(out.trim(), "0", "out: {out}");
}

/// `match (n, m)` 的 scrutinee 是 Tuple2 构造子：模式字段 `k` 必须锚回实参 `n`。
#[test]
fn accepts_tuple_scrutinee_decomposition() {
    let out = run_ok(concat!(
        "def fst(n: Nat, m: Nat): Nat =\n",
        "    match (n, m) {\n",
        "        case (zero, b) => b\n",
        "        case (succ(k), b) => fst(k, b)\n",
        "    }\n",
        "println (fst 3 7)\n",
    ));
    assert_eq!(out.trim(), "7", "out: {out}");
}

/// inherent impl 方法登记成限定 def `Lst.lenOf`，自递归走 `t.lenOf` 的显式参数。
#[test]
fn accepts_inherent_method_self_recursion() {
    let out = run_ok(concat!(
        "enum Lst {\n",
        "    mnil\n",
        "    mcons(h: Nat, t: Lst)\n",
        "}\n",
        "impl Lst {\n",
        "    def lenOf: Nat = match this {\n",
        "        case mnil => zero\n",
        "        case mcons(_, t) => succ (t.lenOf)\n",
        "    }\n",
        "}\n",
        "def l2: Lst = mcons(1, mcons(2, mnil))\n",
        "println l2.lenOf\n",
    ));
    assert_eq!(out.trim(), "2", "out: {out}");
}

#[test]
fn trusted_directive_skips_check_for_annotated_def() {
    // 只精化不调用（带参 def 的体是闭包值，不会实际自旋）。
    let _ = run_ok("//#[trusted] unit test: intentionally non-terminating\ndef tl(x: Nat): Nat = tl x\n");
}

#[test]
fn trusted_directive_preserves_source_length_and_is_line_leading() {
    let src = "//#[trusted] reason\ndef f(x: Nat): Nat = x\n";
    let out = preprocess(src);
    assert_eq!(out.len(), src.len(), "span 偏移要求等长替换");
    assert!(out.starts_with("  #[trusted] "), "out={out:?}");
    let inline = "def s: String = \"//#[trusted] x\"\n";
    assert_eq!(preprocess(inline), inline, "字符串里的同形文本不得改写");
}
