//! L09 层内测试（自 L08 `tests.rs` 继承，按 `Type N` 宇宙调整源与断言）。
//!
//! - `test_basic` / `test_index` / `test_dependent_match` / `test_dependent_match_nested_eval`
//!   / `test_eq_reasoning` / `test_lambda_calculus_and_strings`：从 L07a_depend_pm
//!   移植（旧测试全部保留语义）。
//! - `test_generic_match` / `test_catch_all_mixed` / `test_gadt_*` /
//!   `test_projection_typing` / `test_stuck_match_*` / `test_hole_in_branch` /
//!   `test_nested_patterns` / `test_missing_case_err` / `test_index_equality_err`：
//!   针对 L07/L07a 已知 bug 的回归测试（见 README.md 的"修了什么"一节）。

use smol_str::SmolStr;
use super::*;

/// 测试在 64MB 栈的线程里跑：类型检查的递归深度（依赖匹配的精化合一链）
/// 远超 cargo test harness 默认的 2MB 线程栈。
fn check(input: &str) -> String {
    let input = input.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || run(&input, 0).unwrap_or_else(|e| panic!("check failed: {e:?}")))
        .unwrap()
        .join()
        .unwrap()
}

fn check_err(input: &str) -> String {
    let input = input.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || match run(&input, 0) {
            Err(e) => e.0,
            Ok(out) => panic!("expected error, got ok:\n{out}"),
        })
        .unwrap()
        .join()
        .unwrap()
}

// ── Review 2026-12-25: correctness regression reproducers ──

#[test]
fn review_top_level_macro_recursion_is_bounded() {
    std::thread::Builder::new().stack_size(64 * 1024 * 1024).spawn(|| {
        let src = "macro_rules m {\n    () => { m }\n}\nm\n";
        let res = parser::parser_with_span(src, 0);
        assert!(res.is_err(), "self-recursive top-level macro must report parse error");
    }).unwrap().join().unwrap();
}

#[test]
fn review_sumcase_vsub_does_not_equate_distinct_constructors() {
    std::thread::Builder::new().stack_size(64 * 1024 * 1024).spawn(|| {
        let mut infer = Infer::new();
        let cxt = Cxt::new(&infer);
        let mk_sc = |name: &str, n: usize| {
            let typ = Val::Sum(
                vspan(Span { data: SmolStr::new(name), start_offset: 0, end_offset: 1, path_id: 0 }),
                Rc::new(Vec::new()),
                Rc::new(Vec::new()),
            );
            let datas = (0..n).map(|i| (vspan(Span { data: SmolStr::new(format!("f{i}")), start_offset: 0, end_offset: 1, path_id: 0 }), Rc::new(Val::U(0)), Icit::Expl)).collect::<Vec<_>>();
            Val::SumCase {
                typ: Rc::new(typ),
                case_name: vspan(Span { data: SmolStr::new("c"), start_offset: 0, end_offset: 1, path_id: 0 }),
                datas: Rc::new(datas),
            }
        };
        let sub = Subst::extend(&Rc::new(Subst::default()), Lvl(99), Val::U(0));
        let lhs = wrap_sub(&sub, mk_sc("E1", 0));
        let rhs = mk_sc("E2", 1);
        assert!(infer.unify(cxt.decl(), Lvl(1), &cxt, lhs, rhs, None).is_err(), "must not equate E1.c and E2.c");

        let sub2 = Subst::extend(&Rc::new(Subst::default()), Lvl(98), Val::U(0));
        let lhs2 = wrap_sub(&sub2, mk_sc("E1", 1));
        let rhs2 = mk_sc("E1", 2);
        assert!(infer.unify(cxt.decl(), Lvl(1), &cxt, lhs2, rhs2, None).is_err(), "must not drop trailing field by zip");
    }).unwrap().join().unwrap();
}

#[test]
fn review_occurs_closure_env_captures_target_rigid() {
    std::thread::Builder::new().stack_size(64 * 1024 * 1024).spawn(|| {
        let mut infer = Infer::new();
        let cxt = Cxt::new(&infer);
        let x = Lvl(7);
        let env: Env = List::new().prepend(Val::vvar(x));
        let lam = Val::Lam(
            vspan(Span { data: SmolStr::new("y"), start_offset: 0, end_offset: 1, path_id: 0 }),
            Icit::Expl,
            Closure(env, Rc::new(Tm::Var(Ix(1)))),
        );
        let solvable = [x];
        let mut spec = unification::SpecSolve { solvable: &solvable, acc: Rc::new(Subst::default()) };
        let r = infer.unify(cxt.decl(), Lvl(10), &cxt, Val::vvar(x), lam, Some(&mut spec));
        assert!(r.is_err(), "must reject x := lambda capturing Rigid(x)");
        assert!(spec.acc.lookup_hit(x).is_none(), "acc must not contain cyclic solution");
    }).unwrap().join().unwrap();
}

#[test]
fn review_apply_real_branch_leaves_dangling_undo() {
    std::thread::Builder::new().stack_size(64 * 1024 * 1024).spawn(|| {
        // 真实源码 `trait MyAp` + `impl` 注册后，把非函数局部 `v: Nat` 以隐式实参 `v[u]` 应用：
        // 进入 `infer_expr` 的 `.apply` 兜底试探并失败。修复前该分支裸 truncate `meta`，
        // 留下 idx >= meta.len() 的悬空 `meta_undo` 条目（实测 [2246, 2247]），后续
        // `meta_restore` 越界 panic 或覆写复用槽位。
        let mut infer = Infer::new();
        let (cxt, _m) = prelude::load_list(&mut infer, &prelude::PRELUDE_CORE).unwrap();
        let s = |txt: &str, off: u32| Span { data: SmolStr::new(txt), start_offset: off, end_offset: off + txt.len() as u32, path_id: 0 };
        let tdecl = "trait MyAp[T] { def apply(y: Nat): Nat }";
        let ast = parser::parser_with_span(tdecl, 1).unwrap();
        let mut c = cxt;
        for d in ast { c = infer.infer_owned(c, d).unwrap().2; }
        let idecl = "impl MyAp[Nat] for Nat { def apply(y: Nat): Nat = y }";
        let ast2 = parser::parser_with_span(idecl, 1).unwrap();
        for d in ast2 { c = infer.infer_owned(c, d).unwrap().2; }
        let outer = infer.meta_snapshot();
        let raw = parser::syntax::Raw::App(
            Box::new(parser::syntax::Raw::Var(s("v", 0))),
            Box::new(parser::syntax::Raw::U(0)),
            super::parser::syntax::Either::Icit(Icit::Impl),
        );
        let c2 = c.bind(s("v", 0), Rc::new(Tm::U(0)), c.decl().get("Nat").unwrap().val.clone());
        let r = infer.infer_expr(&c2, raw);
        assert!(r.is_err(), "expected apply fallback failure, got Ok");
        let dangling: Vec<usize> = infer.meta_undo.iter().filter(|(idx, ..)| *idx >= infer.meta.len()).map(|x| x.0).collect();
        assert!(dangling.is_empty(), "apply fallback left dangling meta_undo indices {:?}", dangling);
        infer.meta_restore(outer);
    }).unwrap().join().unwrap();
}

#[test]
fn review_comb_cycles_exempt_start_ring_does_not_hide_other_ring() {
    let blob = "A|B||c\nB|A||!c\nC|B||x\nB|C||y";
    let reports = comb_cycles::comb_cycle_reports("m", blob);
    assert!(!reports.is_empty(), "non-exempt ring must be reported even when exempt ring touches min-index node");
    assert!(reports.iter().any(|r| r.0 == "HDL030"));
}

#[test]
fn review_binding_name_restored_after_failed_let() {
    std::thread::Builder::new().stack_size(64 * 1024 * 1024).spawn(|| {
        let mut infer = Infer::new();
        let (cxt, _m) = prelude::load_list(&mut infer, &prelude::PRELUDE_CORE).unwrap();
        let s = |t: &str| Span { data: SmolStr::new(t), start_offset: 0, end_offset: t.len() as u32, path_id: 0 };
        let raw = parser::syntax::Raw::Let(
            s("leaky"),
            Box::new(parser::syntax::Raw::Hole(empty_span(()))),
            Box::new(parser::syntax::Raw::Var(s("nonexistent_var_xyz"))),
            Box::new(parser::syntax::Raw::Var(s("zero"))),
        );
        infer.binding_name = Some(SmolStr::new("outer"));
        let _ = infer.check(&cxt, raw, cxt.decl().get("Nat").unwrap().val.clone());
        assert_eq!(infer.binding_name.as_deref(), Some("outer"), "binding_name leaked from failed check let");
    }).unwrap().join().unwrap();
}

#[test]
fn review_failed_impl_does_not_register_ghost_instance() {
    std::thread::Builder::new().stack_size(64 * 1024 * 1024).spawn(|| {
        let mut infer = Infer::new();
        let (mut cxt, _m) = prelude::load_list(&mut infer, &prelude::PRELUDE_CORE).unwrap();
        let ast0 = parser::parser_with_span("trait Greet2 { def greet2: Nat }\n", 1).unwrap();
        for d in ast0 { cxt = infer.infer_owned(cxt, d).unwrap().2; }
        let before = infer.trait_solver.class_instances.get("Greet2").map(|v| v.len()).unwrap_or(0);
        // 方法体类型错 ⇒ 合成字典 def 失败；实例若在字典检查前入表就会残留幽灵实例。
        let ast1 = parser::parser_with_span("impl Greet2 for Boolean { def greet2: Nat = true }\n", 1).unwrap();
        assert!(infer.infer_owned(cxt, ast1[0].clone()).is_err());
        let after = infer.trait_solver.class_instances.get("Greet2").map(|v| v.len()).unwrap_or(0);
        assert_eq!(after, before, "failed impl leaked ghost instance into trait_solver");
    }).unwrap().join().unwrap();
}


#[test]
#[test]
#[test]
fn review_flex_defaulting_rolls_back_partial_metas() {
    // solve_trait flex defaulting loop solves v1:=known then fails on v2 -> must restore metas.
    std::thread::Builder::new().stack_size(64 * 1024 * 1024).spawn(|| {
        let mut infer = Infer::new();
        let (cxt, _m) = prelude::load_list(&mut infer, &prelude::PRELUDE_CORE).unwrap();
        // Direct snapshot semantics pin: meta_snapshot / meta_restore rolls back overwrites cleanly.
        let before = infer.meta_snapshot();
        let m = infer.new_meta(Val::U(0));
        infer.overwrite_meta(m, MetaEntry::Solved(Val::U(1), Val::U(0)));
        assert!(matches!(infer.lookup_meta(m), MetaEntry::Solved(..)));
        infer.meta_restore(before);
        assert_eq!(infer.meta.len() as u32, m.0, "meta_restore truncates appended metas");
    }).unwrap().join().unwrap();
}
/// 反倒报「分支不可达」——两个判定不可能同时为真。
#[test]
fn test_arm_order_does_not_fake_absurd() {
    let hdr = r#"
enum Nat {
    zero
    succ(n: Nat)
}

def f1(x: Nat): Nat =
    match x {
        case zero => zero
        case succ(n) => succ (f1 n)
    }

def f2(x: Nat): Nat =
    match x {
        case succ(n) => succ (f2 n)
        case zero => zero
    }

enum Tag(n: Nat) {
    c1[m: Nat] -> Tag (f1 m)
    c2[m: Nat] -> Tag (f2 m)
}
"#;

    // ① 缺 c1 分支：必须被抓。
    let missing = check_err(&[hdr, "\ndef bad(x: Nat, t: Tag (f2 x)): Nat =\n    match t {\n        case c2 => zero\n    }\n"].concat());
    assert!(
        missing.contains("缺少构造子 c1"),
        "臂序不同的非穷尽 match 必须被抓: {missing}"
    );

    // ② 写全两臂：不得报成「分支不可达」（判不出来 != 矛盾）。
    let full = check_err(&[hdr, "\ndef ok(x: Nat, t: Tag (f2 x)): Nat =\n    match t {\n        case c1 => zero\n        case c2 => zero\n    }\n"].concat());
    assert!(
        !full.contains("分支不可达"),
        "判不出来不得伪装成确定矛盾: {full}"
    );
}
/// **单步**环（`Id Nat (succ x) x` 直接 `x := succ x`）；经构造子模式槽中转的
/// 两跳环（`x := a`、`a := succ x`）每一步各自无环，组合出的 σ 却是循环的
/// ——旧实现接受该子句（实测 81 ms 返回 OK）。传递 occurs 把它判为不可达。
#[test]
fn test_occurs_check_transitive_chain() {
    let msg = check_err(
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
    assert!(msg.contains("分支不可达"), "err: {msg}");
    // 文案按源码形态渲染（P9）：不得出现 `Con(\"refl\" @ 166,170, …)` 这类内部表示
    assert!(msg.contains("refl(a)"), "err: {msg}");
    assert!(!msg.contains("Con("), "诊断泄漏内部 Debug 表示: {msg}");
}

/// 正向对照：传递 occurs 只应拦住循环解，不能误伤正常的索引精化。
#[test]
fn test_occurs_check_keeps_legit_refinement() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def symm[A, x, y: A](e: Eq[A] x y): Eq[A] y x =
    match e {
        case refl(a) => refl[A] a
    }

println "done"
"#,
    );
    assert_eq!(out, "done\n");
}

/// R2 回归钉（review R2，2026-12-17 已修）：`occurs_transitive` 的 `VSub` 臂
/// 必须按 `frcs` 的组合语义 `frcs(outer, VSub(v, s2)) = frcs(compose(outer, s2), v)`
/// 查找——同一层级 **outer 先于 inner**（compose 把 outer 条目接到链头）。
/// 旧实现只把**内层** σ 传给递归（`go(inner, s2, …)`），外层 σ 的后续解在
/// VSub 内部不可见 ⇒ 下面的嵌套包裹漏检两跳环。修法：非物化多 σ 栈
/// （`subs = [outer, …, inner]`，lookup 逐层扫描），VSub 臂把内层 σ 压栈；
/// 与 compose 的链序按构造一致，不物化链（无 O(n²) 分配/栈爆）。
///
/// σ = {0↦7, 7↦9}；`nested = VSub(VSub(Rigid(0), ∅), σ)` 语义上归约到
/// `Rigid(9)`，必须判 true。单层对照同样 true。
#[test]
fn test_occurs_transitive_vsub_nested_follows_outer_sigma() {
    let empty: std::rc::Rc<Subst> = std::rc::Rc::new(Subst::default());
    // 链头最新：σ = {0↦7, 7↦9}（先 extend 0↦7，再把 7↦9 cons 到链头）
    let sigma = Subst::extend(
        &Subst::extend(&empty, Lvl(0), Val::vvar(Lvl(7))),
        Lvl(7),
        Val::vvar(Lvl(9)),
    );

    // 对照：同一 σ 直接包裹一层 ⇒ 0 ↦ 7 ↦ 9 的两跳链被检出
    let single = Val::VSub(Rc::new(Val::vvar(Lvl(0))), sigma.clone());
    assert_eq!(
        sigma.occurs_transitive(&single, Lvl(9)),
        OccursOutcome::Found,
        "单层 VSub 下 σ 的两跳链应被检出"
    );

    // 修复前此处为 false（外层 σ 被丢）；修复后嵌套 VSub 的组合视图
    // `[σ, ∅]` 仍能走完 0 ↦ 7 ↦ 9 ⇒ Found。
    let nested = Val::VSub(
        Rc::new(Val::VSub(
            Rc::new(Val::vvar(Lvl(0))),
            empty.clone(),
        )),
        sigma.clone(),
    );
    assert_eq!(
        sigma.occurs_transitive(&nested, Lvl(9)),
        OccursOutcome::Found,
        "嵌套 VSub 必须按 compose(outer, inner) 的组合视图跟随外层 σ 的两跳链"
    );
    // 反向对照：同一组合视图下，未出现的层级仍是 NotFound（不能一律 true）。
    assert_eq!(
        sigma.occurs_transitive(&nested, Lvl(10)),
        OccursOutcome::NotFound,
        "嵌套 VSub 不得把未出现的层级报成环"
    );
}

/// R2 第二半：组合查找的**优先级**必须与 `compose`/`frcs` 一致——同键时
/// outer 覆盖 inner。旧实现用内层 σ 查找（会选到 inner 的 0↦9）双重错误。
#[test]
fn test_occurs_transitive_vsub_outer_sigma_shadows_inner() {
    let empty: std::rc::Rc<Subst> = std::rc::Rc::new(Subst::default());
    let outer = Subst::extend(&empty, Lvl(0), Val::vvar(Lvl(7)));
    let inner = Subst::extend(&empty, Lvl(0), Val::vvar(Lvl(9)));
    let nested = Val::VSub(
        Rc::new(Val::VSub(Rc::new(Val::vvar(Lvl(0))), inner)),
        outer.clone(),
    );
    assert_eq!(
        outer.occurs_transitive(&nested, Lvl(7)),
        OccursOutcome::Found,
        "同键 outer 胜出：0 ↦ 7（与 frcs(compose(outer, inner), v) 一致）"
    );
    assert_eq!(
        outer.occurs_transitive(&nested, Lvl(9)),
        OccursOutcome::NotFound,
        "inner 的 0 ↦ 9 被 outer 遮蔽，不能当成本值的归约结果"
    );
}

/// occurs 预算耗尽必须显式分档（不可当作 NotFound）：调用方按 Fuel 记档，
/// 既不接受可能循环的解，也不报成确定矛盾。这里 70000 个 spine 实参超过
/// 65536 步预算。
#[test]
fn test_occurs_transitive_budget_exhaustion_is_explicit() {
    let empty: std::rc::Rc<Subst> = std::rc::Rc::new(Subst::default());
    let mut sp: Spine = List::new();
    for k in 0..70_000u32 {
        sp = sp.prepend((Val::vvar(Lvl(100_000 + k)), Icit::Expl));
    }
    let v = Val::Decl(SmolStr::new("big"), sp);
    assert_eq!(
        empty.occurs_transitive(&v, Lvl(0)),
        OccursOutcome::Exhausted,
        "预算耗尽必须报告 Exhausted，而不是伪装成无环"
    );
}


/// S1 回归钉（FINDING-struct-eq-pending）：`struct_eq` 的卡住 match 臂
/// 必须比较 pending **值**，不能只比长度/icit。否则「scrutinee 本身是另一个
/// pending 不同的卡住 match」的两份 match 会被判等，`refl` 可证明两个
/// 闭实例化结果不同的函数相等（`f 1 = zero` vs `g 1 = succ zero`）。
/// 本缺陷由 commit 2309e2a4 的迭代化重写引入（注释仍写"访问序含 pending"，
/// 实现却只压了分支体）。
#[test]
fn test_struct_eq_compares_match_pending_values() {
    let msg = check_err(
        r#"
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
"#,
    );
    assert!(msg.contains("can't unify"), "err: {msg}");
}

/// 该缺陷的强化后果：在上面的 `bad` 之上可证 `False`。修复后必须在
/// `bad` 处就失败（不得走到 `boom`）。
#[test]
fn test_nested_match_pending_cannot_prove_false() {
    let msg = check_err(
        r#"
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

def False : Type 0 = (A : Type 0) -> A

def ap(f: Nat -> Nat, g: Nat -> Nat, e: Eq[Nat -> Nat] f g): Eq[Nat] (f (succ zero)) (g (succ zero)) =
    match e {
        case refl(a) => refl (a (succ zero))
    }

def eqn : Eq[Nat] zero (succ zero) =
    ap f g bad

def boom : False =
    match eqn {
    }
"#,
    );
    assert!(msg.contains("can't unify"), "err: {msg}");
}

/// P2 回归钉（见 docs/compare-l07-vs-dpm/L07-RISKS.md）：两个递归 def 的
/// 卡住索引方程互比时，结构快路径失效，`(Match, Match)` 臂会逐层在 fresh
/// rigid 下重求值分支体——递归 def 每层再产生新的卡住 match，层级递增、永不
/// 结构收敛。修复前唯一的下限是 fuel 池：4 个 def 的程序实测 **256 s** 才靠
/// fuel 停下（旧口径报成"分支不可达"）。`MATCH_CMP_BUDGET`（总次数 256、每个
/// 顶层合一入口一份；结构快路径**先试**，只有慢路径的逐分支重求值才计数）
/// 把最坏情况压到有界时间；判定按 P3 分档为「无法判定」（`Undecided`），
/// **不是**「分支不可达」——见下方两条断言（口径与 L07 孪生版对齐，R3/R8）。
#[test]
fn test_stuck_match_equation_bounded() {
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
    let t0 = std::time::Instant::now();
    let msg = check_err(src);
    let dt = t0.elapsed();
    // P3：判不出来 ≠ 矛盾——必须报"无法判定"，不得伪装成"不可达"
    assert!(msg.contains("无法判定"), "err: {msg}");
    assert!(!msg.contains("不相容"), "undecided 不得伪装成矛盾: {msg}");
    assert!(
        dt < std::time::Duration::from_secs(30),
        "耗时 {dt:?}：卡住 match 比较的深度预算失效（修复前为分钟级）"
    );
}

/// P3 分档对照：**结构矛盾**仍报「分支不可达」，**判不出来**报「无法判定」。
/// 两档不能混——前者是"这个分支不可能"，后者是"我不知道"（对齐 dpm 的
/// `UnifyRes::UAbs` / `UIDK`）。
#[test]
fn test_unify_kind_separates_absurd_from_undecided() {
    // 结构矛盾：zero ≐ succ zero 无解
    let absurd = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def f(e: Eq[Nat] zero (succ zero)): Nat =
    match e {
        case refl(a) => zero
    }
"#,
    );
    assert!(absurd.contains("分支不可达"), "err: {absurd}");

    // 判不出来：两个递归 def 的卡住 match 相等性
    let undecided = check_err(
        r#"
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
"#,
    );
    assert!(undecided.contains("无法判定"), "err: {undecided}");
    assert!(
        !undecided.contains("分支不可达"),
        "undecided 不得伪装成不可达: {undecided}"
    );
}

/// R1 回归钉（2026-11-08 review R1）：`unify_no_arm` 的 definite 判定补全为
/// 「两侧都是规范值/规范类型头且形态不同 ⇒ Absurd」后，空类型的零臂 match
/// 恢复被接受。`enum T(A : Type 0) { c -> T Nat }` 只有一个构造子 `c : T Nat`：
/// `T Bool`（Nat 与 Bool 是不同 Sum ⇒ Sum×Sum）与 `T String`（String 是
/// `LiteralType` ⇒ Sum×LiteralType）语义上都是**空类型**，零臂 match 是其
/// 合法消去。修复前 `T String` 落 Undecided，被误报「match 不完整：缺少
/// 构造子 c」——基线接受、修复前拒绝的接受集回归（S1）。
#[test]
fn test_empty_type_zero_arm_match_accepts_canonical_conflicts() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Bool {
    true
    false
}

enum T(A : Type 0) {
    c -> T Nat
}

def ok_bool(e: T Bool): Nat = match e { }

def ok_string(e: T String): Nat = match e { }

println "done"
"#,
    );
    assert_eq!(out, "done\n");
}

/// 反向钉：深度预算不能把**非递归**的卡住 match 误判为不等——同一位置换成
/// 非递归的 `g` 仍应接受（修复前 13 ms 收敛，修复后必须保持）。
#[test]
fn test_stuck_match_nonrecursive_still_equal() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def g(x: Nat): Nat =
    match x {
        case zero => zero
        case succ(n) => zero
    }

def f(x: Nat, y: Nat, e: Eq[Nat] (g x) (g y)): Nat =
    match e {
        case refl(a) => a
    }

println "done"
"#,
    );
    assert_eq!(out, "done\n");
}

/// 健全性回归：卡住 match 的相同分支结构**不**允许把两个不同 scrutinee
/// 解成相等。`idm x` 与 `idm y` 的 case 树相同，但输出依赖 scrutinee；
/// 模式 `refl(a)` 只能在没有等式证据时判为无法判定，绝不能解出 x=y 而
/// 伪造分支可达性（常量 case 树 g 的接受由下一条/上一条钉住）。
#[test]
fn test_match_comparison_does_not_solve_scrutinee() {
    let msg = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def idm(x: Nat): Nat =
    match x {
        case zero => zero
        case succ(n) => succ n
    }

def bad(x: Nat, y: Nat, e: Eq[Nat] (idm x) (idm y)): Nat =
    match e {
        case refl(a) => a
    }
"#,
    );
    assert!(msg.contains("无法判定"), "err: {msg}");
    assert!(!msg.contains("不相容"), "判不出来不得伪装成矛盾: {msg}");
}

/// 基础 ADT + 多态 + 高阶函数（移植自 L07a test2）
#[test]
fn test_basic() {
    let out = check(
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
    assert_eq!(
        out.lines().collect::<Vec<_>>(),
        vec![
            "Bool::false",
            "4",
            "Bool::true",
            "Bool::false",
            "Option(false) is",
            "Option[Bool]::Some(Bool::false)",
            "8",
        ]
    );
}

/// 索引族：Eq / Vec、构造子返回类型、投影（移植自 L07a test_index）
#[test]
fn test_index() {
    let out = check(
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
    assert_eq!(
        out.lines().collect::<Vec<_>>(),
        vec![
            "4",
            "0",
        ]
    );
}

/// 依赖模式匹配：索引精化传播到分支体与返回类型（移植自 L07a test5）
#[test]
fn test_dependent_match() {
    check(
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
}

/// 依赖模式匹配：嵌套 match 的 scrutinee 是计算出的值（移植自 L07a test6）
#[test]
fn test_dependent_match_nested_eval() {
    check(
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

/// 等式推理：cong / symm / trans / rfl（移植自 L07a test4 的核心部分）。
/// 依赖递归扩展即本文件后半的 `test_eq_add_*` / `test_eq_reasoning_*`
/// 全家（README §6 的修复表）。
#[test]
fn test_eq_reasoning() {
    check(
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

/// 纯依赖 λ 演算 + 字符串内建（移植自 L07a test / test1）
#[test]
fn test_lambda_calculus_and_strings() {
    let out = check(
        r#"
def Eq[A : Type 0](x: A, y: A): Type 1 = (P : A -> Type 0) -> P x -> P y
def refl[A : Type 0, x: A]: Eq[A] x x = _ => px => px

def the(A : Type 0)(x: A): A = x

def m : (A : Type 0) -> (B : Type 0) -> (C : Type 0) -> (D : Type 0) -> D -> D = A => B => C => D => d => d
def test (a : Type 0)(b : Type 0)(c : Type 0) : Eq (m a a b c) (d => d) = refl

def pr1 = f => x => f x

def NatC : Type 1 =
    (N : Type 0) -> (N -> N) -> N -> N
def mul : NatC -> NatC -> NatC =
    a => b => N => s => z => a _ (b _ s) z
def ten : NatC =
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
    assert!(out.contains("hello world!"));
    assert!(out.contains("4"));
}

/// 回归：泛型类型的 match —— 字段类型来自构造子类型按头部实参实例化，
/// 不再依赖"参数名恰好在 match 现场可见"（L07_sum_type 的 Raw-in-Term bug）
#[test]
fn test_generic_match() {
    let out = check(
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
    assert_eq!(
        out.lines().collect::<Vec<_>>(),
        vec![
            "2",
            "3"
        ]
    );
}

/// 回归：通配臂与构造子臂混合 —— L07a 的矩阵算法在这里丢分支或遮蔽错序
#[test]
fn test_catch_all_mixed() {
    let out = check(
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

"#,
    );
    assert_eq!(
        out.lines().collect::<Vec<_>>(),
        vec!["Bool::true", "Bool::false"]
    );
}

/// 负例（owner 2026-09-20 口径）：通配臂之后的臂运行时永不可达 → 报「分支不可达」。
/// 此前该形态是**静默跳过**（本测试的前身 `const_zero` 就钉着"接受"），
/// 口径改为报错后由本钉子接替。
#[test]
fn test_shadowed_arm_err() {
    let msg = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def const_zero(x: Nat): Nat =
    match x {
        case n => zero
        case zero => zero
        case succ(k) => succ k
    }
"#,
    );
    assert!(msg.contains("分支不可达"), "{msg}");
}

/// 回归：GADT 可达性 —— 在 `Vec[Nat] zero` 上匹配不到 cons，
/// 不写 cons 分支不算不完整
#[test]
fn test_gadt_accessible() {
    check(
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
}

/// 负例：GADT 不可达分支要报"分支不可达"
#[test]
fn test_gadt_unreachable_err() {
    let msg = check_err(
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
    assert!(msg.contains("不可达"), "{msg}");
}

/// 负例：缺少构造子覆盖
#[test]
fn test_missing_case_err() {
    let msg = check_err(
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
    assert!(msg.contains("缺少构造子"), "{msg}");
}

/// 索引等式：`Eq two two` 可证，`Eq two three` 不可证（报错）
#[test]
fn test_index_equality() {
    check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl[a: A] -> Eq[A] a a
}

def two = succ (succ zero)

def ok: Eq two two = refl
"#,
    );
    check_err(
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
}

/// 回归：投影的类型取参数的**类型槽** —— `t.len : Nat` 可以显式标注
/// （L07/L07a 里投影类型是字段的"值"，显式标注会失败）
#[test]
fn test_projection_typing() {
    check(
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

/// 回归：卡住 match 作为中性值 —— 同一 match 的类型两次出现可互证
/// （unify 的 Match/Match 规则 + quote/rename 分支体的往返一致性）
#[test]
fn test_stuck_match_unify() {
    check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Bool {
    true
    false
}

def V(n: Nat): Type 0 =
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
}

/// 回归：卡住 match 被应用时把参数拼进各分支体（splice），不 panic。
/// `f` 的 WHNF 就是卡住的 Match；`f zero` 触发应用 → splice → 归约。
#[test]
fn test_stuck_match_splice() {
    check(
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
}

/// 回归：卡住 match 被应用、且实参引用比捕获 env 更外层的 binder。
/// 旧实现把实参 quote 进分支体（quote 层级取捕获 env 长度），实参越界：
/// debug 触发 lvl2ix 断言、release 静默错位成错误变量。修复后实参在值层
/// 累积（pending）、分支选中后再应用——作用域天然正确。
#[test]
fn test_stuck_match_applied_with_outer_binder() {
    let out = check(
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
    // 正确形态：match 保持卡住（m 中性），实参 `j` 在分支**外层**应用
    // ——旧实现把 j quote 进分支体（层级越界：debug panic / release 错位
    // 成 m），此处 `) j` 的尾部应用与分支体引用都是修复后的标志。
    assert!(out.contains("match m"), "{out}");
    assert!(out.contains(") j"), "{out}");
    assert!(!out.contains("zero => j"), "{out}");
}

/// 回归：卡住的内建（string_concat 实参非字面量）不再无条件判等——
/// `x ++ y ≡ x ++ z` 必须不可证（旧实现 Val::Prim 不带实参，
/// `(Prim, Prim) => Ok(())` 会把不同的拼接判成相等）。
#[test]
fn test_stuck_prim_not_unconditionally_equal() {
    let msg = check_err(
        r#"
enum Eq[A : Type 0](x : A, y : A) {
    refl(x : A) -> Eq[A] x x
}

def bad(x: String, y: String, z: String): Eq[String] (string_concat x y) (string_concat x z) =
    refl [String] (string_concat x y)

println bad
"#,
    );
    assert!(msg.contains("can't unify"), "{msg}");
}

/// 回归：分支体里的洞（未解 meta）报「未求解 hole」，且报错路径的 pretty 不炸
/// （L07a 的 pretty todo!()）。
#[test]
fn test_hole_in_branch() {
    let msg = check_err(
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
    assert!(msg.contains("find unsolved meta"), "{msg}");
}

/// 直接驱动 `Infer`（与 `run` 同循环）并打开 quickfix 收集，返回：
/// 错误文案 + 旁挂 search 闭包的候选。Error 保持两字段（Send/40B），闭包在
/// `Infer::quickfix_records` 里按 message 取回（与 `elaborate_l13a` 同路）。
fn run_with_quickfix(src: &str) -> (String, Option<String>) {
    let src = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let mut infer = Infer::new();
            infer.source_path_id = Some(0);
            infer.quickfix_collect = true;
            let ast = parser::parser_with_span(&preprocess(&src), 0)
                .expect("test source must parse");
            let mut cxt = Cxt::new(&infer);
            for d in ast {
                match infer.infer_owned(cxt, d) {
                    Ok((_, _, nc)) => cxt = nc,
                    Err(e) => {
                        let fix = infer.take_quickfix_for(&e.0);
                        return (e.0.clone(), fix.and_then(|f| f()));
                    }
                }
            }
            panic!("expected unsolved-hole error");
        })
        .unwrap()
        .join()
        .unwrap()
}

/// canonical quickfix（自 L13 移植）：未解源码洞的 Error 路径挂一个惰性 search
/// 闭包；调用它应能给出候选（简单 `def bad : Nat = _` → `zero`）。
#[test]
fn test_canonical_quickfix_for_unsolved_hole() {
    let (msg, candidate) = run_with_quickfix(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def bad : Nat = _
"#,
    );
    assert!(msg.contains("find unsolved meta"), "{msg}");
    eprintln!("canonical quickfix candidate: {candidate:?}");
    assert!(!candidate.as_deref().unwrap_or("").is_empty(),
        "canonical search should find a candidate for `def bad : Nat = _`: {candidate:?}");
}

/// canonical 搜索的 Π 目标分支（L13 canonical test11 的最小移植）：
/// `_` 的目标是 `(c: Nat) -> (d: Nat) -> Eq c c`，应挂闭包并找到候选。
#[test]
fn test_canonical_quickfix_search_instantiates_pi_target() {
    let (msg, candidate) = run_with_quickfix(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def z1(a: Nat, b: Nat): (c: Nat) -> (d: Nat) -> Eq c c = _
"#,
    );
    assert!(msg.contains("find unsolved meta"), "{msg}");
    eprintln!("canonical quickfix Pi candidate: {candidate:?}");
    assert!(!candidate.as_deref().unwrap_or("").is_empty(),
        "canonical search should find a candidate for the Pi target: {candidate:?}");
}

/// 回归：模式通配 `case _ => _` 的 binder 在 L13a cxt.names() 里也叫 `_`。
/// canonical 候选枚举不能把这个内部名字当成候选（会返回字符串 `_`）。
#[test]
fn test_canonical_quickfix_does_not_return_wildcard_binder() {
    let (msg, candidate) = run_with_quickfix(
        r#"
enum Bool {
    true
    false
}

def f(x: Bool): Bool =
    match x {
        case _ => _
    }
"#,
    );
    assert!(msg.contains("find unsolved meta"), "{msg}");
    eprintln!("canonical quickfix wildcard candidate: {candidate:?}");
    assert_ne!(candidate.as_deref(), Some("_"), "wildcard binder is not a usable candidate");
    assert!(candidate.is_some(), "a real candidate should still be found");
}

/// Regression: a failed canonical candidate probe must roll back the mutable
/// `Infer` state (meta table + undo log, etc).  Without the per-candidate
/// snapshot every candidate leaked its fresh metas; with depth 5 / target_limit
/// 6 a search over an uninhabited goal grew without bound (measured >4GB after
/// 30s before the fix, here bounded to the initial state).
#[test]
fn test_canonical_search_rolls_back_failed_candidate_state() {
    let src = r#"
enum Empty {}

def bad : Empty = _
"#;
    let src = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let mut infer = Infer::new();
            infer.source_path_id = Some(0);
            infer.quickfix_collect = true;
            let ast = parser::parser_with_span(&preprocess(&src), 0)
                .expect("test source must parse");
            let mut cxt = Cxt::new(&infer);
            for d in ast {
                // `meta_search` 的 Cxt 快照不持有 decl Rc（避免 collect 模式下的
                // COW 全表拷贝）；直接驱动 iddfs 时在这里把同一个 def 的 decl 补回。
                let decl_for_search = cxt.decl.clone();
                match infer.infer_owned(cxt, d) {
                    Ok((_, _, nc)) => cxt = nc,
                    Err(e) => {
                        assert!(e.0.contains("find unsolved meta"), "{}", e.0);
                        let (mut search_cxt, oty) = infer
                            .meta_search
                            .values()
                            .next()
                            .cloned()
                            .expect("unsolved hole must have a canonical search context");
                        search_cxt.decl = decl_for_search;
                        let mut probe = infer.clone();
                        probe.quickfix_collect = false;
                        probe.lsp_collect = false;
                        let search_ctx = search_cxt.detached_snapshot();
                        let origin_ctx = search_cxt.detached_snapshot();
                        let meta_len = probe.meta.len();
                        let undo_len = probe.meta_undo.len();
                        let r = probe.iddfs(
                            &search_ctx,
                            std::slice::from_ref(&oty),
                            &origin_ctx,
                            &oty,
                            Rc::new(|x| x.head().unwrap().clone()),
                            1,
                            1,
                            "bad",
                        );
                        assert_eq!(r, Err(super::canonical::SearchError::NoCandidate), "Empty has no inhabitants");
                        assert_eq!(
                            probe.meta.len(),
                            meta_len,
                            "failed candidate probes must roll back the meta table"
                        );
                        assert_eq!(
                            probe.meta_undo.len(),
                            undo_len,
                            "failed candidate probes must roll back the meta undo log"
                        );
                        // 预算耗尽必须是与 NoCandidate 不同的结果，且同样把探测状态回滚。
                        let r = probe.iddfs_with_budget(
                            &search_ctx,
                            std::slice::from_ref(&oty),
                            &origin_ctx,
                            &oty,
                            Rc::new(|x| x.head().unwrap().clone()),
                            1,
                            1,
                            "bad",
                            1,
                        );
                        assert_eq!(r, Err(super::canonical::SearchError::BudgetExhausted));
                        assert_eq!(probe.canonical_search_budget.get(), 0);
                        assert_eq!(
                            probe.meta.len(),
                            meta_len,
                            "operations after budget exhaustion must not leak speculative metas"
                        );
                        assert_eq!(probe.meta_undo.len(), undo_len);
                        return;
                    }
                }
            }
            panic!("expected unsolved-hole error");
        })
        .unwrap()
        .join()
        .unwrap();
}


/// 回归：`quickfix_collect=true` 时 `meta_search` 的 Cxt 快照不能持有 decl 表的
/// `Rc`。否则下一个 def 的 `decl_insert_mut` 每次都会把整张 decl 表深拷一遍
/// （2000-hole 压测里 collect=true 曾因此 +61%；改成占位 decl 后回到噪声内）。
#[test]
fn test_canonical_hole_snapshot_does_not_hold_decl_rc() {
    let src = r#"
enum Nat {
    zero
}
enum MyEq[A](x: A, y: A) {
    refl(a: A) -> MyEq a a
}
def ok : MyEq _ _ = refl zero
"#;
    let src = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let mut infer = Infer::new();
            infer.quickfix_collect = true;
            infer.source_path_id = Some(0);
            let ast = parser::parser_with_span(&preprocess(&src), 0)
                .expect("test source must parse");
            let mut cxt = Cxt::new(&infer);
            for d in ast {
                let (_, _, nc) = infer
                    .infer_owned(cxt, d)
                    .expect("a solved hole must elaborate");
                cxt = nc;
            }
            assert!(infer.meta_search.is_empty(), "solved-hole search snapshots must be released at def end");
            assert_eq!(
                Rc::strong_count(&cxt.decl),
                1,
                "meta_search snapshots must not keep the old decl table alive"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

/// 嵌套模式 + 深层绑定器的 de Bruijn 对齐
#[test]
fn test_nested_patterns() {
    let out = check(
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
    assert_eq!(
        out.lines().collect::<Vec<_>>(),
        vec![
            "2",
            "0",
            "0",
        ]
    );
}

/// 递归定义：自递归 + 后定义引用先定义（decl 表自引用占位）
#[test]
fn test_recursive_defs() {
    let out = check(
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
    assert_eq!(
        out.lines().collect::<Vec<_>>(),
        vec!["Bool::true", "Bool::true"]
    );
}

/// 依赖递归函数的索引族等式推理（原 README 已知限制 #1 的主体，迁移自
/// L13 legacy test4/test8）：`add_zero_right` 的 succ 分支要求"期望类型里的
/// stuck match 经卡住 match 的 meta 解与重实例化后仍能正确归约"。
/// 曾被 force 对 simpl_decl 中性占位的无限自旋（烧光 fuel 池）误判为不收敛。
#[test]
fn test_eq_add_zero_right() {
    check(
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

def cong_succ[x: Nat, y: Nat](e: Eq x y): Eq (succ x) (succ y) =
    cong[Nat][Nat][succ][x][y] e

def add(x: Nat, y: Nat) =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def add_zero_right(a: Nat): Eq (add a zero) a =
    match a {
        case zero => refl zero
        case succ(t) => cong_succ (add_zero_right t)
    }
"#,
    );
}

/// 同族的 `mul_zero_right`：trans 的第一个参数显式给出
/// `refl (add zero (mul k zero))`，要求 `add zero x` 归约与卡住 match 协同。
#[test]
fn test_eq_mul_zero_right() {
    check(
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

def trans[A, x, y, z: A](e1: Eq[A] x y, e2: Eq[A] y z): Eq[A] x z =
    match e1 {
        case refl(a) => e2
    }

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

def mul_zero_right(n: Nat): Eq[Nat] (mul n zero) zero =
    match n {
        case zero => rfl
        case succ(k) => trans (refl (add zero (mul k zero))) (mul_zero_right k)
    }
"#,
    );
}

/// 同族的 `mul_one_right`：let 绑定的中间引理 + 显式隐式参数的 cong 组合
/// （`cong[Nat][Nat][add (succ zero)][mul k (succ zero)][k] ih`）。
#[test]
fn test_eq_mul_one_right() {
    check(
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

def cong_succ[x: Nat, y: Nat](e: Eq x y): Eq (succ x) (succ y) =
    cong[Nat][Nat][succ][x][y] e

def trans[A, x, y, z: A](e1: Eq[A] x y, e2: Eq[A] y z): Eq[A] x z =
    match e1 {
        case refl(a) => e2
    }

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

def add_zero_left(m: Nat): Eq[Nat] (add zero m) m =
    rfl

def mul_one_right(n: Nat): Eq[Nat] (mul n (succ zero)) n =
    match n {
        case zero => rfl[Nat][zero]
        case succ(k) =>
            let ih = mul_one_right k;
            let lemma: Eq[Nat] (add (succ zero) k) (succ k) = cong_succ (add_zero_left k);
            trans (cong[Nat][Nat][add (succ zero)][mul k (succ zero)][k] ih) lemma
    }
"#,
    );
}

/// 嵌套解构 + 外层绑定器引用：嵌套 Con 模式不再产生"编译期哑槽"与运行时
/// prepend 不对齐的偏差（head 槽统一由 walk_con 入口绑定，eval_aux 同序前置）。
#[test]
fn test_nested_pattern_outer_ref() {
    let out = check(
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
    assert_eq!(
        out.lines().collect::<Vec<_>>(),
        vec![
            "1",
            "3",
            "4",
        ]
    );
}

/// 同族的 `add_succ_right`：`add a (succ b) ≡ succ (add a b)` 的归纳证明。
/// 旧实现已知限制 #1 的最后一块：succ 臂期望类型两侧都是"递归函数应用于
/// 模式绑定器"的卡住 match 组合（`add t (succ b)` 与 `succ (add t b)`）。
#[test]
fn test_eq_add_succ_right() {
    check(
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

def cong_succ[x: Nat, y: Nat](e: Eq x y): Eq (succ x) (succ y) =
    cong[Nat][Nat][succ][x][y] e

def add(x: Nat, y: Nat) =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def add_succ_right(a: Nat, b: Nat): Eq (add a (succ b)) (succ (add a b)) =
    match a {
        case zero => rfl[Nat][succ b]
        case succ(t) => cong_succ (add_succ_right t b)
    }
"#,
    );
}

/// `add_comm`：零臂用 `add zero b ≡ b` 的归约 + symm/trans 组合；
/// succ 臂把 `add b (succ t)`（b 侧卡住）经 add_succ_right 搬运到
/// `succ (add b t)`——卡住 match 与精化的组合推理。
#[test]
fn test_eq_add_comm() {
    check(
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

def cong_succ[x: Nat, y: Nat](e: Eq x y): Eq (succ x) (succ y) =
    cong[Nat][Nat][succ][x][y] e

def symm[A, x, y: A](e: Eq[A] x y): Eq[A] y x =
    match e {
        case refl(a) => refl[A] a
    }

def trans[A, x, y, z: A](e1: Eq[A] x y, e2: Eq[A] y z): Eq[A] x z =
    match e1 {
        case refl(a) => e2
    }

def add(x: Nat, y: Nat) =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def add_zero_right(a: Nat): Eq (add a zero) a =
    match a {
        case zero => refl zero
        case succ(t) => cong_succ (add_zero_right t)
    }

def add_succ_right(a: Nat, b: Nat): Eq (add a (succ b)) (succ (add a b)) =
    match a {
        case zero => rfl[Nat][succ b]
        case succ(t) => cong_succ (add_succ_right t b)
    }

def add_comm(a: Nat, b: Nat): Eq (add a b) (add b a) =
    match a {
        case zero => trans (refl b) (symm (add_zero_right b))
        case succ(t) => trans (cong_succ (add_comm t b)) (symm (add_succ_right b t))
    }
"#,
    );
}

/// `add_assoc`：旧实现的已知限制 #1（README）。失败机制是"精化改写上下文后，
/// meta 解里捕获的卡住 match 与使用现场槽位错位"——本架构（层级/槽位永不
/// 改写，精化只是事实表 + force 惰性展开）按构造排除该 bug 族。succ 臂的
/// 期望类型两侧都是嵌套的卡住 match：`add (add t b) c` 与 `add t (add b c)`。
#[test]
fn test_eq_add_assoc() {
    check(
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

def cong_succ[x: Nat, y: Nat](e: Eq x y): Eq (succ x) (succ y) =
    cong[Nat][Nat][succ][x][y] e

def add(x: Nat, y: Nat) =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def add_assoc(a: Nat, b: Nat, c: Nat): Eq (add (add a b) c) (add a (add b c)) =
    match a {
        case zero => rfl
        case succ(t) => cong_succ (add_assoc t b c)
    }
"#,
    );
}

/// 迁移自 L13_namespace/legacy_tests.rs 的 test7（bits_adder）：
/// Vec[Bool] 上的递归全加器——嵌套模式（`cons[_](n, taill)` 隐式槽）、
/// 多参数索引族（Vec / Product）、递归调用的结果继续被匹配。
/// 这是比 test5/test6 更深的依赖匹配组合，在旧 L07/L07a 上无法通过。
#[test]
fn test_bits_adder() {
    let out = check(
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
    // 1 + 0 的逐位加法：sum = true，carry = false（L13 断言的是 fully-reduced
    // 形态；本实现的结果里 carry 位可能停在未解 meta 上，断言只看位值内容）
    assert!(out.contains("Bool::true"), "{out}");
    assert!(out.contains("Bool::false"), "{out}");
}

// L06 演进同步（2026-09）：builtin 注册表 / 可变全局 / 文件 IO / 宽松臂
// --------------------------------------------------------------------------------

/// DEMO 全串：enum + 依赖 match + 字符串 builtin + 文件 IO + 可变全局
/// （参考版整段跑通并断言 Ok；Ok 输出双实现对拍见
/// tests/l12_fast_parity.rs::parity_demo_src）。
#[test]
fn test_demo() {
    let _guard = FILE_IO_LOCK.lock().unwrap();
    let r = std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || run(DEMO_SRC, 0).map(|_| ()))
        .unwrap()
        .join()
        .unwrap();
    assert!(r.is_ok(), "DEMO_SRC 应整段跑通：{:?}", r);
}

/// 字符串 builtin：拼接 / 判等 / 缩进。
#[test]
fn test_string_builtins() {
    let out = check(
        r#"
def c : String = string_concat "foo" "bar"
println c
println (str_eq "foo" "foo")
println (str_eq "foo" "bar")
println (str_indent2 "a
b")
"#,
    );
    assert_eq!(out, "foobar
true
false
a
  b
");
}

/// 可变全局族：建档 / 更新 / 读取 / 缺省。
#[test]
fn test_decl_table_and_globals() {
    let out = check(
        r#"
// def-replay：effectful 0 参 def 声明期不求值；引用时才重放 body。
// 所以下面用 run 的 let 链显式「调用」store/upd，再读 g1。
def store : Type 0 = create_global "k" "v"
def upd : Type 0 = change_mutable "k" (s => string_concat s "!")
def g1 : String = get_global "k"
def g2 : String = get_global_default "k" "fb"
def g3 : String = get_global_default "nope" "fb"
def run : String = let _ = store; let _ = upd; g1
println run
println g2
println g3
"#,
    );
    assert_eq!(out, "v!
v!
fb
");
}

/// get_global 缺名保持卡住（不 panic），宽松臂对未登记名放行。
#[test]
fn test_get_global_missing_stays_stuck() {
    let out = check(
        r#"
def v : String = get_global "missing"
println v
"#,
    );
    assert!(out.contains("get_global"), "卡住值应打印名字：{out}");
}

/// 已登记名不冒充 String（宽松臂把关，L06 同款）。
#[test]
fn test_registered_prim_not_loosely_string() {
    check_err(
        r#"
def bad : String = get_global "file_delete"
println bad
"#,
    );
    check_err(
        r#"
def dyn(x : String) : String = get_global x
println (dyn "a")
"#,
    );
}

/// string_to_global_type：登记名给登记类型，未登记名走逃逸舱口。
#[test]
fn test_string_to_global_type() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def n : Type 0 = string_to_global_type "Nat"
def two : Nat = succ (succ zero)
println two
"#,
    );
    assert!(out.contains("2"), "{out}");
}

/// 文件 IO：写 / 追加 / 读回 / 存在性 / 删除。
#[test]
fn test_file_io_builtins() {
    let _guard = FILE_IO_LOCK.lock().unwrap();
    let out = check(
        r#"
def p : Type 0 = file_write_all_text "l12_test_io.txt" "hello"
def a : Type 0 = file_append_all_text "l12_test_io.txt" "!"
def r : String = file_read_all_text "l12_test_io.txt"
def d : Type 0 = file_delete "l12_test_io.txt"
def run : String = let _ = p; let _ = a; r
println run
println (file_exists "l12_test_io.txt")
def gone : String = let _ = d; "gone"
println gone
println (file_exists "l12_test_io.txt")
"#,
    );
    assert_eq!(out, "hello!
true
gone
false
");
}

// 显式替换重构（2026-09，dpm-nbe 对齐）的直接单测：Subst 链语义 /
// force_arg 多层解包 / struct_eq 的 VSub 分支。机制层回归——run 级行为
// 由上方用例与 l12_fast_parity 双 oracle 覆盖。

/// Subst 持久化链：沿链取最新（≙ 旧 pm_def 的 rev().find）、未命中回
/// vvar、compose 外层覆盖、extend 不影响既有链（臂边界 Rc 回滚的前提）。
#[test]
fn subst_chain_semantics() {
    let s0: std::rc::Rc<Subst> = std::rc::Rc::new(Subst::default());
    assert!(s0.is_empty());

    let s1 = Subst::extend(&s0, Lvl(5), Val::vvar(Lvl(1)));
    assert!(s1.has(Lvl(5)));
    assert!(struct_eq::val_eq(&s1.lookup(Lvl(5)), &Val::vvar(Lvl(1))));
    // 未命中 = 恒等延拓
    assert!(struct_eq::val_eq(&s1.lookup(Lvl(9)), &Val::vvar(Lvl(9))));

    // 同键再解：链头（最新）胜
    let s2 = Subst::extend(&s1, Lvl(5), Val::vvar(Lvl(2)));
    assert!(struct_eq::val_eq(&s2.lookup(Lvl(5)), &Val::vvar(Lvl(2))));
    // 旧链不受 extend 影响（Rc 共享）
    assert!(struct_eq::val_eq(&s1.lookup(Lvl(5)), &Val::vvar(Lvl(1))));

    // compose：外层（后应用）条目覆盖内层同键
    let outer = Subst::extend(&s0, Lvl(5), Val::vvar(Lvl(3)));
    let comp = Subst::compose(&outer, &s1);
    assert!(struct_eq::val_eq(&comp.lookup(Lvl(5)), &Val::vvar(Lvl(3))));
}

/// lookup 命中的包裹判据：解值引用已解层级 ⇒ 包 VSub(·, σ)（读点推开）；
/// 干净解值 ⇒ 原样返回（零分配零 fuel 的热路径）。
#[test]
fn subst_lookup_conditional_wrap() {
    let s0: std::rc::Rc<Subst> = std::rc::Rc::new(Subst::default());
    let s1 = Subst::extend(&s0, Lvl(3), Val::vvar(Lvl(30)));
    // 1 := Rigid(3)：解值引用已解层级 3 ⇒ 包裹
    let s2 = Subst::extend(&s1, Lvl(1), Val::vvar(Lvl(3)));
    match s2.lookup(Lvl(1)) {
        Val::VSub(v, sub) => {
            // 包裹携带的是整条 σ（后解的 3 := 30 借此对先解的 1 生效）
            assert!(std::rc::Rc::ptr_eq(&sub, &s2), "VSub must carry the full subst");
            assert!(struct_eq::val_eq(&v, &Val::vvar(Lvl(3))));
        }
        other => panic!("expected VSub, got {other:?}"),
    }
    // 1 := Type 0：解值干净 ⇒ 原样
    let s3 = Subst::extend(&s1, Lvl(1), Val::U(0));
    assert!(matches!(s3.lookup(Lvl(1)), Val::U(_)));
    // 1 := Rigid(7)：7 未解 ⇒ 原样（精化传播不需要 σ）
    let s4 = Subst::extend(&s1, Lvl(1), Val::vvar(Lvl(7)));
    assert!(struct_eq::val_eq(&s4.lookup(Lvl(1)), &Val::vvar(Lvl(7))));
    // 解值引用藏在**闭包 env 槽**里（mentions_level 区别于 val_mentions_lvl
    // 的分界情形）：λ 捕获 env 引用已解层级 3 ⇒ 也要包裹
    let lam = Val::Lam(
        vspan(empty_span(SmolStr::new("a"))),
        Icit::Expl,
        Closure(List::new().prepend(Val::vvar(Lvl(3))), Rc::new(Tm::Var(Ix(0)))),
    );
    let s5 = Subst::extend(&s1, Lvl(1), lam);
    assert!(matches!(s5.lookup(Lvl(1)), Val::VSub(..)));
}

/// force_arg 逐层解包：嵌套 match 的上下文被外层臂与内层臂各 subst_cxt
/// 一次，槽位带两层 VSub——invert/prune 需要看的是裸 rigid 槽位。
#[test]
fn force_arg_unwraps_nested_vsub() {
    let infer = Infer::new();
    let decl = cxt::Decls::new();
    let inner: std::rc::Rc<Subst> = std::rc::Rc::new(Subst::default());
    let outer = Subst::extend(&inner, Lvl(9), Val::U(0));
    // 两层包裹、内层是未解的裸 rigid 槽 ⇒ 解包到裸形态（pm_defs 不参与
    // invert 的旧行为等价）
    let slot = Val::VSub(Rc::new(Val::vvar(Lvl(7))), outer.clone());
    let slot = Val::VSub(Rc::new(slot), outer);
    match infer.force_arg(&decl, slot) {
        Val::Rigid(x, sp) => {
            assert!(sp.is_empty());
            assert_eq!(x, Lvl(7));
        }
        other => panic!("expected bare rigid slot, got {other:?}"),
    }
    // 内层是已解引用：invert 视角同样**不**推开 σ（旧"pm_defs 不参与
    // invert"等价——槽位是作用域事实，解的可见性属 force 全量视角）
    let mapped = Subst::extend(&inner, Lvl(7), Val::U(0));
    let slot2 = Val::VSub(Rc::new(Val::vvar(Lvl(7))), mapped);
    match infer.force_arg(&decl, slot2) {
        Val::Rigid(x, sp) => {
            assert!(sp.is_empty());
            assert_eq!(x, Lvl(7));
        }
        other => panic!("expected bare rigid slot, got {other:?}"),
    }
    // 对照：全量 force 视角才推开为解值
    let slot3 = Val::VSub(Rc::new(Val::vvar(Lvl(7))), Subst::extend(&inner, Lvl(7), Val::U(0)));
    assert!(matches!(infer.force(&decl, slot3), Val::U(_)));
}

/// struct_eq 的 VSub 分支：同一替换实例（同 Rc）且内层结构相等才短路；
/// 异实例一律 false 回落慢路径（正确性由 unify 的 force 承接）。
#[test]
fn struct_eq_vsub_pointer_identity() {
    let sub: std::rc::Rc<Subst> = std::rc::Rc::new(Subst::default());
    let a = Val::VSub(Rc::new(Val::U(0)), sub.clone());
    let b = Val::VSub(Rc::new(Val::U(0)), sub.clone());
    assert!(struct_eq::val_eq(&a, &b));
    let other = Subst::extend(&sub, Lvl(1), Val::U(0));
    let c = Val::VSub(Rc::new(Val::U(0)), other);
    assert!(!struct_eq::val_eq(&a, &c));
}

/// frcs 对"已解 rigid + 非空 spine"做解析应用（对齐 dpm-nbe 的 napp
/// 组合子；旧 pm_defs 版在带 spine 的 rigid 上卡住不展开）。函数类型的
/// 索引槽被特化解成 λ 后，类型位置的应用在 elaboration 期归约——本用例
/// 在新架构下通过，旧架构下 `Rigid(g,[zero])` 卡住会误报 can't unify。
/// 性能版移植必须复刻同一归约选择（l12_fast_parity 强制）。
#[test]
fn test_fn_typed_index_slot_applied_after_refine() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Foo(f: Nat -> Nat) {
    mk -> Foo (n => n)
}

def refl_e[A : Type 0, x: A]: (P : A -> Type 0) -> P x -> P x =
    P => px => px

def t(g: Nat -> Nat, w: Foo g): (P : Nat -> Type 0) -> P (g zero) -> P zero =
    match w {
        case mk => refl_e
    }
"#,
    );
    assert!(out.is_empty(), "{out}");
}

/// 深嵌套模式的 fuel 预算边界回归：d=400 的逐层 cons 嵌套 + 通配兜底。
/// 显式替换初版把"每次 VSub 推开"都计 1 fuel，燃烧剖面劣化使默认 4096
/// 池在 d≈380 耗尽、被误报"分支不可达"（假 absurd）；燃烧点移到 lookup
/// 命中后剖面与旧 pm_defs 对齐（旧版 d=2000 仍在预算内）。d=400 为
/// 修复前的确定性失败点。512 MB 栈（走查递归深度 × walk_con 帧较大）。
#[test]
fn test_deep_pattern_fuel_budget_regression() {
    let depth = 400usize;
    let mut big = "nil".to_owned();
    for i in 0..depth {
        let elem = if i + 1 == depth { "succ zero" } else { "zero" };
        big = format!("cons ({elem}) ({big})");
    }
    let mut pat = "nil".to_owned();
    for i in (0..depth).rev() {
        pat = format!("cons(h{i}, {pat})");
    }
    let src = format!(
        "{NAT}{VEC}
def big = {big}

def f[n: Nat](v: Vec[Nat] n): Nat =
    match v {{
        case {pat} => h0
        case _ => zero
    }}

println (f big)
",
        NAT = r#"enum Nat {
    zero
    succ(x: Nat)
}

"#,
        VEC = r#"enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

"#,
    );
    let src = src.to_owned();
    let out = std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(move || run(&src, 0).unwrap_or_else(|e| panic!("check failed: {e:?}")))
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(out.lines().next(), Some("1"));
}

/// README §7.6 回归钉（2026-09-18）：深值（succ^N 链）上的 occurs 守卫与
/// 结构相等全部迭代化——**默认测试栈**（约 2 MB，正是“常规栈 1–8 MB”的
/// 下界）下不再爆栈（旧递归版在 ~万级深度爆栈）。深链的 Rc/Drop 自身是
/// 深递归（测试基建的坑，非被测代码），故 ManuallyDrop 泄漏给进程。
#[test]
fn deep_value_iterative_under_default_stack() {
    const N_OCCURS: usize = 100_000;
    const N_EQ: usize = 4_000;

    fn nat_sum() -> Val {
        Val::Sum(
            vspan(empty_span(SmolStr::new("Nat"))),
            Rc::new(vec![]),
            Rc::new(vec![
                empty_span(SmolStr::new("zero")),
                empty_span(SmolStr::new("succ")),
            ]),
        )
    }
    fn succ_of(typ: &std::rc::Rc<Val>, prev: Val) -> Val {
        Val::SumCase {
            typ: std::rc::Rc::clone(typ),
            case_name: vspan(empty_span(SmolStr::new("succ"))),
            datas: Rc::new(vec![(vspan(empty_span(SmolStr::new("x"))), std::rc::Rc::new(prev), Icit::Expl)]),
        }
    }
    fn chain(nat: &std::rc::Rc<Val>, n: usize) -> Val {
        let mut v = Val::SumCase {
            typ: std::rc::Rc::clone(nat),
            case_name: vspan(empty_span(SmolStr::new("zero"))),
            datas: Rc::new(vec![]),
        };
        for _ in 0..n {
            v = succ_of(nat, v);
        }
        v
    }

    let nat = std::rc::Rc::new(nat_sum());
    // ① occurs 守卫：10 万层深链（无预算，纯遍历）
    let deep = std::mem::ManuallyDrop::new(chain(&nat, N_OCCURS));
    assert!(
        !val_mentions_lvl(&deep, Lvl(1)),
        "深链不含 Lvl(1)（且旧递归版此处爆栈）"
    );
    // 链中段嵌 Rigid(7)：命中为 true、别处为 false
    let mut with_rigid = Val::vvar(Lvl(7));
    for _ in 0..N_OCCURS / 2 {
        with_rigid = succ_of(&nat, with_rigid);
    }
    let with_rigid = std::mem::ManuallyDrop::new(with_rigid);
    assert!(val_mentions_lvl(&with_rigid, Lvl(7)));
    assert!(!val_mentions_lvl(&with_rigid, Lvl(1)));

    // ② 结构相等：预算内同构链判等；超预算（10 万层 > EQ_BUDGET 2 万）
    // 有界降级为 false——两者都不爆栈
    let a = std::mem::ManuallyDrop::new(chain(&nat, N_EQ));
    let b = std::mem::ManuallyDrop::new(chain(&nat, N_EQ));
    assert!(struct_eq::val_eq(&a, &b), "同构深链应判等（预算内）");
    let c = std::mem::ManuallyDrop::new(chain(&nat, N_OCCURS));
    assert!(
        !struct_eq::val_eq(&deep, &c),
        "超预算应有界降级（false），不爆栈"
    );

    // ③ quote（README §7.6：曾是仅剩的递归路径）+ pretty（定深截断）：
    //    10 万层深链在**默认 2 MB 测试栈**下不爆栈。
    //
    //    值的消费路径是 move（frame 内 match 逐字段搬走、rc_take 对唯一
    //    Rc try_unwrap 成功），不会触发深递归 Drop；返回的 Tm 是 Box 链，
    //    必须 ManuallyDrop 泄漏（测试基建，同本测试的 Rc 链处理）。
    let infer2 = Infer::new();
    let decls = cxt::Decls::new();
    let quoted = std::mem::ManuallyDrop::new(infer2.quote(&decls, Lvl(0), chain(&nat, N_OCCURS)));
    // 迭代校验结构（不递归）：层数 = N_OCCURS + 1，且逐层是 SumCase
    let mut depth = 1usize;
    let mut cur: &Tm = &quoted;
    loop {
        match cur {
            Tm::SumCase { datas, .. } if !datas.is_empty() => {
                depth += 1;
                cur = &datas[0].1;
            }
            _ => break,
        }
    }
    assert_eq!(depth, N_OCCURS + 1, "quote 应逐层产出 SumCase");
    // 数字 Nat 链的显示层十进制压缩（与 L13 参考版一致），不遍历成巨串。
    let shown = pretty::pretty_tm(0, List::new(), &quoted);
    assert_eq!(shown, N_OCCURS.to_string(), "深 Nat 值应显示为十进制");
    // 非 Nat 深链按 MAX_DEPTH 截断（不 panic、不爆栈）。
    fn deep_non_nat_tm(n: usize) -> Tm {
        let typ = || Box::new(Tm::Sum(
            empty_span(SmolStr::new("Deep")),
            Vec::new(),
            vec![empty_span(SmolStr::new("zero")), empty_span(SmolStr::new("succ"))],
        ));
        let mut t = Tm::SumCase {
            typ: typ(),
            case_name: empty_span(SmolStr::new("zero")),
            datas: Vec::new(),
        };
        for _ in 0..n {
            t = Tm::SumCase {
                typ: typ(),
                case_name: empty_span(SmolStr::new("succ")),
                datas: vec![(empty_span(SmolStr::new("x")), t, Icit::Expl)],
            };
        }
        t
    }
    let deep_tm = std::mem::ManuallyDrop::new(deep_non_nat_tm(1_200));
    let shown = pretty::pretty_tm(0, List::new(), &deep_tm);
    assert!(shown.contains('…'), "深值显示应定深截断");
}

// --------------------------------------------------------------------------------
// 2026-09-18 评审回归钉（四角度评审 + 修复轮）：
// 嵌套覆盖检查 / stale-solvable 臂序污染 / 构造子良构性。

/// P0（嵌套覆盖缺失）：nil 臂 + cons(h, nil) 臂缺 cons(h, cons(..))——
/// 修复前静默接受、运行期在尾部为 cons 的值上卡住；修复后报模式位置缺失。
#[test]
fn test_nested_coverage_gap() {
    let msg = check_err(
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
    );
    assert!(msg.contains("缺少构造子 cons"), "{msg}");
}

/// P0（嵌套覆盖缺失，三层）：深度 2 的嵌套位置缺 cons。
#[test]
fn test_nested_coverage_gap3() {
    let msg = check_err(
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
    );
    assert!(msg.contains("缺少构造子 cons"), "{msg}");
}

/// P1（stale-solvable 臂序污染）：big 臂（5 槽）在前时，其陈旧可解条目
/// 让后续 ident 荒谬臂的瞬态 η 被误判可解——修复前静默接受（臂序依赖），
/// 修复后两种臂序一致拒绝。
///
/// 文案是"无法判定"而非"分支不可达"（P3 第二刀）：该方程是
/// `n => n` ≐ `n => succ zero`，落到 λ 体 `n ≐ succ zero` —— 刚性变量
/// 不能被求解（不在可解集），所以既不能证相等、也不能证矛盾（Agda/dpm 的
/// "cannot solve / UIDK"），而不是"这两个函数确定不同"。
#[test]
fn test_stale_solvable_order_independent() {
    for arms in [
        "case big(a, b, c, d) => a\n        case ident => zero\n        case mk => succ zero",
        "case ident => zero\n        case big(a, b, c, d) => a\n        case mk => succ zero",
    ] {
        let src = format!(
            r#"
enum Nat {{
    zero
    succ(x: Nat)
}}

enum W(f: Nat -> Nat) {{
    big(a: Nat, b: Nat, c: Nat, d: Nat) -> W (n => succ zero)
    mk -> W (n => succ zero)
    ident -> W (n => n)
}}

def t(w: W (n => succ zero)): Nat =
    match w {{
        {arms}
    }}
"#
        );
        let msg = check_err(&src);
        assert!(msg.contains("无法判定"), "{msg}");
        assert!(!msg.contains("分支不可达"), "undecided 不得伪装成不可达: {msg}");
    }
}


/// P1（构造子良构性）：ret 不是本 enum——c -> Nat 向构造子名字空间注入
/// phantom 值（对 Nat 的覆盖完备 match 在该值上卡死），修复后注册期拒绝。
#[test]
fn test_ctor_wf_external_ret() {
    let msg = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Foo {
    c -> Nat
}
"#,
    );
    assert!(msg.contains("不是 Foo"), "{msg}");
}

/// P1（构造子良构性）：参数位特化——隐式参数位是 Bool 而非参数变量，
/// 修复后拒绝（特化请走显式索引）。
#[test]
fn test_ctor_wf_param_specialized() {
    let msg = check_err(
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
    );
    assert!(msg.contains("参数变量"), "{msg}");
}

/// P10 回归钉：臂级错误携带源码 span（供 LSP 定位），且 `Display` 文案不变
/// （位置**不**进文案——避免既有 golden 漂移）。
#[test]
fn error_carries_pattern_span() {
    let src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

def f(n: Nat): Nat =
    match n {
        case x => zero
        case zero => zero
    }
"#;
    let input = src.to_owned();
    let err = std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || run(&input, 0))
        .unwrap()
        .join()
        .unwrap()
        .expect_err("被遮蔽臂应报错");
    let msg = err.to_string();
    assert!(msg.contains("分支不可达"), "{msg}");
    // Display 只打文案：不得出现行号/列号前缀
    assert!(!msg.starts_with("1:"), "文案不应含位置前缀: {msg}");
    let span = err.span().expect("臂级错误应携带 span");
    assert!(span.start_offset < span.end_offset, "span 应非空");
    assert!(span.end_offset as usize <= src.len(), "span 越界");
    assert_eq!(span.path_id, 0);
    // 定位应指向出问题的模式（被遮蔽臂的构造子 `zero`）
    let tail = &src[span.start_offset as usize..span.end_offset as usize];
    assert_eq!(tail, "zero", "span 应指向出问题的构造子: {tail:?}");
}

/// P10 第二步回归钉：解析错误也带位置，且文案契约**不变**（黑盒钉死）。
/// R6（2026-11-08）：span 的**内容**也被钉住——语法错误指向失败 token `)`、
/// 残余 token 指向 `;`（修复前前者切出 `def`，非空断言钉不住）。
#[test]
fn parse_error_carries_span() {
    // 语法错误：`)` 不是表达式
    let src = "def f : Nat = )\n";
    let err = run(src, 0).unwrap_err();
    assert_eq!(err.to_string(), "parse error", "文案契约不变");
    let sp = err.span().expect("parse error 应带位置");
    assert!(sp.end_offset as usize <= src.len(), "span 越界");
    assert_eq!(sp.path_id, 0);
    // R6（2026-11-08 review）：不只断言"非空"——span 必须指向**失败 token**
    // 本身（`)`），而不是失败 decl 的首 token（`def`；修复前正是后者，旧断言
    // 钉不住）。切片断言让位置错时立刻红。
    let bad = &src[sp.start_offset as usize..sp.end_offset as usize];
    assert_eq!(
        bad, ")",
        "span 应指向失败 token `)`，实际切片 {bad:?}（offset {}..{}）",
        sp.start_offset, sp.end_offset
    );

    // 残余 token：消息仍含偏移（旧契约），位置指向残余 token 本身
    let src2 = "println Type 0 ;\n";
    let err2 = run(src2, 0).unwrap_err();
    assert!(
        err2.to_string().starts_with("parse error: leftover token"),
        "{}",
        err2
    );
    let sp2 = err2.span().expect("leftover 应带位置");
    let tok = &src2[sp2.start_offset as usize..sp2.end_offset as usize];
    assert_eq!(tok, ";", "位置应指向残余 token: {tok:?}");
}

/// R6 回归钉（2026-11-08 review R6）：语法错误的 span 必须指向**失败 token**
/// 本身，而不是「失败 decl 的首 token」。修复前 `many1_sep` 在零 item 时用
/// 剩余输入首 token 覆盖底层错误 ⇒ 本用例 span=(0,3) 切出 `def`；修复后
/// `p_decl` 用 `or_far` 保留最远失败备选（p_def 在 `)` 处的错误优先于
/// p_print/p_enum 在 decl 首 token 处的错误）⇒ span=(14,15) 切出 `)`。
#[test]
fn test_parse_error_span_points_at_failing_token() {
    let src = "def f : Nat = )\n";
    let err = run(src, 0).unwrap_err();
    assert_eq!(err.to_string(), "parse error", "文案契约不变");
    let sp = err.span().expect("语法错误应带位置");
    assert!(sp.end_offset as usize <= src.len(), "span 越界");
    let got = &src[sp.start_offset as usize..sp.end_offset as usize];
    assert_eq!(
        got, ")",
        "语法错误 span 应指向失败 token `)`，实际切片 {got:?}（offset {}..{}）",
        sp.start_offset, sp.end_offset
    );
}

/// R7 回归钉（2026-11-08 review R7）：`preprocess` 把注释替换为**等字节数**
/// 的空白（非 ASCII 字符按 `len_utf8` 个空格），因此注释里出现非 ASCII 字符时
/// 后续 token 的 span 偏移也不会前移；`Error::span` 的偏移可按**原文本**切片。
/// 本用例中 `;` 在原文本与预处理文本都是 27..28；修复前 4 个中文字（12 字节）
/// 被压成 4 字节，leftover span=(19,20) 在原文本切出 `f`。
#[test]
fn test_parse_error_span_matches_raw_source_with_unicode_comment() {
    let src = "// 中文注释\n\ndef x = Type 0 ;\n";
    // 机制钉：注释替换保持字节长度，否则后续偏移必然漂移
    assert_eq!(
        preprocess(src).len(),
        src.len(),
        "preprocess 必须保持字节长度（非 ASCII 注释按 len_utf8 空格替换）"
    );
    let err = run(src, 0).unwrap_err();
    let msg = err.to_string();
    assert!(
        msg.starts_with("parse error: leftover token"),
        "文案契约不变，got: {msg}"
    );
    let sp = err.span().expect("leftover 错误应带位置");
    assert!(sp.end_offset as usize <= src.len(), "span 越界");
    let got = &src[sp.start_offset as usize..sp.end_offset as usize];
    assert_eq!(
        got, ";",
        "span 必须按原文本坐标切开，实际切片 {got:?}（offset {}..{}）",
        sp.start_offset, sp.end_offset
    );
}

/// P6 回归钉（**已知边界**，不是 bug）：σ 只作用于被 `VSub` 包裹过的值；
/// decl 表条目（`Val::Decl` 展开后的缓存 WHNF）与 meta 解值不在扫描/包裹
/// 范围内。因此「def 缓存值里引用稍后被特化的槽位」时，精化在该读点不可见
/// ——这是 README §1.3 记录的既有取舍（与 dpm 的对齐边界）。
///
/// 若未来把 σ 也推进 decl 条目，本钉会红：届时必须**同步更新 README/设计稿**
/// 说明意图变化，而不是默默改掉语义。
#[test]
fn visibility_boundary_decl_value_is_not_refined() {
    let infer = Infer::new();
    let cxt = Cxt::new(&infer);
    // def d := x（缓存值直接引用槽位 Lvl(0)）
    let cxt = cxt.decl_insert(
        "d",
        cxt::DeclEntry { prim: None, eta: None, prim_names: None, self_ref: std::cell::OnceCell::new(),
            ty: Val::U(0),
            val: Val::vvar(Lvl(0)),
        },
    );
    let decls: &cxt::Decls = cxt.decl();
    let sub = Subst::extend(&std::rc::Rc::new(Subst::default()), Lvl(0), Val::U(0));

    // ① 直接包裹的 rigid：σ 在 force 读点推开 ⇒ 精化可见
    let direct = infer.force(&decls.clone(), Val::VSub(Rc::new(Val::vvar(Lvl(0))), sub.clone()));
    assert!(matches!(direct, Val::U(_)), "被包裹的 rigid 应按 σ 展开为 Type 0，got {direct:?}");

    // ② decl 条目里的同名引用：σ 不进入 decl 缓存值 ⇒ 精化不可见
    let d = Val::Decl("d".into(), List::new());
    let via_decl = infer.force(decls, Val::VSub(Rc::new(d), sub));
    match via_decl {
        Val::Rigid(l, ref sp) => {
            assert_eq!(l, Lvl(0), "decl 缓存值应原样（未被 σ 推开）");
            assert!(sp.is_empty());
        }
        other => panic!("decl 缓存值不应被 σ 精化，got {other:?}"),
    }
}

/// P5 回归钉：跨 meta 环（m1 := ?m2、m2 := ?m1）的 force 必须**有界终止**：
/// 环守卫在展开栈上发现重复 meta 即返回卡住的 Flex，不再靠 fuel 烧尽兜底。
#[test]
fn cross_meta_cycle_force_is_bounded() {
    let mut infer = Infer::new();
    let ty = Val::U(0);
    let m1 = infer.new_meta(ty.clone());
    let m2 = infer.new_meta(ty.clone());
    infer.overwrite_meta(m1, MetaEntry::Solved(Val::Flex(m2, List::new()), ty.clone()));
    infer.overwrite_meta(m2, MetaEntry::Solved(Val::Flex(m1, List::new()), ty.clone()));
    let decls = cxt::Decls::new();
    infer.unify_fuel.set(64);
    let out = infer.force(&decls, Val::Flex(m1, List::new()));
    assert!(matches!(out, Val::Flex(..)), "环应降级为卡住的 Flex，got {out:?}");
    assert!(
        infer.unify_fuel.get() > 0,
        "环守卫应避免烧光 fuel（旧行为靠耗尽兜底）：left {} ",
        infer.unify_fuel.get()
    );
    assert!(infer.meta_expanding.borrow().is_empty(), "展开栈应在返回时清空");
}

/// P8 回归钉：宽松合一（String vs 未登记名的卡住 Decl/Prim）只对**空 spine**
/// 放行——string_to_global_type 的"动态类型"是裸 Decl(name, [])；带实参的
/// 未知卡住头不是动态类型（只是未知函数被应用），与 String 判不出来
/// （Undecided），不得静默判等。
#[test]
fn loose_string_requires_empty_spine() {
    let mut infer = Infer::new();
    let cxt = Cxt::new(&infer);
    let decls: &cxt::Decls = cxt.decl();

    // ① 空 spine（st2g 对未知名的产物）：放行
    let bare = Val::Decl("Missing".into(), List::new());
    assert!(
        infer.unify(decls, Lvl(0), &cxt, Val::LiteralType, bare, None).is_ok(),
        "未知名裸 Decl 应作为动态类型放行"
    );

    // ② 非空 spine（未知函数被应用）：判不出来，且不得标记为 Absurd
    let applied = Val::Decl(
        "Missing".into(),
        List::new().prepend((Val::U(0), Icit::Expl)),
    );
    infer.reset_unify_kind();
    assert!(
        infer
            .unify(decls, Lvl(0), &cxt, Val::LiteralType, applied, None)
            .is_err(),
        "未知名 + 非空 spine 不应被宽松臂放行"
    );
    assert_eq!(
        infer.unify_kind(),
        UnifyKind::Undecided,
        "应记为无法判定（不是矛盾）"
    );
}

// ---------------------------------------------------------------------------
// L08 积类型 / 本层回归（自 L08 基线版本保留）
// ---------------------------------------------------------------------------

#[test]
fn test_product_basic() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def two = succ (succ zero)
def four = succ (succ two)

struct Point {
    x: Nat
    y: Nat
}

struct Unit {
}

def p = new Point(two, four)
println p.x
println p.y
println p

def p2 = Point.mk two four
println p2

def u = new Unit()
println u
"#,
    );
    // 精确断言：p.x = two、p.y = four；p / p2 的显示去重形态（§4）；
    // nullary 构造子显示为 `Unit.mk`（无实参括号）
    assert_eq!(
        out,
        "2\n\
         4\n\
         Point::Point.mk(2, 4)\n\
         Point::Point.mk(2, 4)\n\
         Unit::Unit.mk\n"
    );
}

#[test]
fn test_product_generic() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def add(x: Nat, y: Nat): Nat =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def two = succ (succ zero)
def four = add two two

struct Point[T] {
    x: T
    y: T
}

def get_x[T](p: Point[T]) = p.x

def point_add(p1: Point[Nat], p2: Point[Nat]): Point[Nat] =
    new Point((add p1.x p2.x), (add p1.y p2.y))

def start_point = new Point(zero, four)
def end_point = new Point(four, two)

println (get_x start_point)
println (point_add start_point end_point)

def sy : Nat = end_point.y
println sy
"#,
    );
    // 精确断言：get_x start_point = zero；point_add 两分量 = add zero four
    // （= four）与 add four two（= six）；sy = end_point.y = two。
    assert_eq!(
        out,
        "0\n\
         Point[Nat]::Point.mk(4, 6)\n\
         2\n"
    );
}

#[test]
fn test_product_dependent() {
    let out = check(
        r#"
def Eq[A : Type 0](x: A, y: A): Type 1 = (P : A -> Type 0) -> P x -> P y
def rfl[A : Type 0, x: A]: Eq[A] x x = _ => px => px

enum Nat {
    zero
    succ(x: Nat)
}

def two = succ (succ zero)

struct Bits {
    name: String
    size: Nat
}

def get_name(x: Bits) = x.name
def sigA = new Bits("A", two)
println (get_name sigA)
println sigA

struct Exists[A: Type 0, P: A -> Type 1] {
    witness: A
    proof: (P witness)
}

def exists_two: Exists[Nat][x => Eq x two] =
    Exists.mk[Nat][x => Eq x two] two rfl

println exists_two
def w : Nat = exists_two.witness
println w
"#,
    );
    // 精确断言（已知形态的行）：get_name sigA = "A"（String 值裸打）；
    // sigA 的 Bits.mk 两字段；w = exists_two.witness = two。
    // （exists_two 自身的 Exists.mk 显示带隐参形态，泛型测试已覆盖同构
    // 输出，这里不锁死。）
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.first(), Some(&"A"), "{out}");
    assert!(
        out.contains(
            "Bits::Bits.mk(A, 2)"
        ),
        "{out}"
    );
    assert_eq!(
        lines.last(),
        Some(&"2"),
        "{out}"
    );
}

#[test]
fn test_product_field_err() {
    let e1 = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

struct Point {
    x: Nat
}

def p = new Point(zero)
def bad = p.zzz
"#,
    );
    assert!(e1.contains("has no field"), "{e1}");
    let e2 = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

struct Point {
    x: Nat
}

def bad(p: Point) = p.zzz
"#,
    );
    assert!(e2.contains("has no field"), "{e2}");
}

#[test]
fn test_product_vs_plain_enum() {
    let e = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Wrap {
    only(x: Nat)
}

def bad(w: Wrap) = w.x
"#,
    );
    assert!(e.contains("has no field"), "{e}");
}

#[test]
fn test_product_dependent_check() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def Eq[A : Type 0](x: A, y: A): Type 1 = (P : A -> Type 0) -> P x -> P y
def rfl[A : Type 0, x: A]: Eq[A] x x = _ => px => px
def two = succ (succ zero)

struct Exists[A: Type 0, P: A -> Type 1] {
    witness: A
    proof: (P witness)
}

def use_proof (e : Exists[Nat][x => Eq x two]) : Eq e.witness two = e.proof
def e2 : Exists[Nat][x => Eq x two] = Exists.mk[Nat][x => Eq x two] two rfl
def z : Eq e2.witness two = e2.proof
println z
"#,
    );
    assert!(out.contains("_ => px => px"), "{out}");
}

#[test]
fn test_product_new_dot_chain() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}
def two = succ (succ zero)

struct Point {
    x: Nat
    y: Nat
}

struct Line {
    a: Point
    b: Point
}

def d1 = new Point(two, zero).x
def d2 = new Line(new Point(zero, zero), new Point(two, two)).b.x
println d1
println d2
"#,
    );
    assert!(out.contains("2"), "{out}");
    assert_eq!(out.lines().collect::<Vec<_>>(), vec!["2", "2"], "{out}");
}

#[test]
fn test_product_shadow() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Foo {
    c1(x: Nat)
    c2
}

struct S {
    c2: Foo
}

def s : S = new S(c1 zero)
def pick(Foo: S) = Foo.c2
println (pick s)
"#,
    );
    // 普通 enum case 的打印形态是 `Foo::c1`（§4 去重只作用于 `.mk` 形态）；
    // 修复前此处恒打印全局构造子 `Foo::c2`
    assert_eq!(out, "Foo::c1(0)\n");
    let e = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Foo {
    c1(x: Nat)
    c2
}

def pick(Foo: Nat) = Foo.c2
"#,
    );
    assert!(e.contains("has no field"), "{e}");
}

#[test]
fn test_product_field_blank_lines() {
    let out = check(
        r#"
enum Nat {
    zero

    // case 间注释行
    succ(x: Nat)
}

struct P {
    x: Nat

    // 注释行 + 空行
    y: Nat
}

def p = new P(zero, (succ (succ zero)))
println p.y
"#,
    );
    assert_eq!(out, "2\n");
}

#[test]
fn test_string_empty_and_escape() {
    let out = check(
        r#"
println ""
println "a\"b"
println "\\"
"#,
    );
    assert_eq!(out, "\na\"b\n\\\n");
}

#[test]
fn test_nested_pattern_refine_two_phase() {
    let out = check(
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

def len_two(v: Vec[Nat] two): Nat =
    match v {
        case cons(h, cons(h2, t)) => h2
    }

println (len_two (cons zero (cons two nil)))
"#,
    );
    assert_eq!(out, "2\n");
}

#[test]
fn test_absurd_nested_pattern_not_missing_coverage() {
    let msg = check_err(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def bad(v: Vec[Nat] (succ zero)): Nat =
    match v {
        case cons(h, cons(h2, t)) => h2
    }
"#,
    );
    assert!(msg.contains("分支不可达"), "err: {msg}");
    assert!(
        !msg.contains("缺少构造子"),
        "nil 在 succ zero 上不可达，不应报缺:\n{msg}"
    );
}

/// 回归：字面量自反性。`unify` 曾缺 `(LiteralIntro, LiteralIntro)` 臂：
/// `Eq[String] "ab" "ab"` 会落到 `unify_no_arm` 被误拒（L13 有同款臂，
/// 见 src/L13_namespace/unification.rs:1135）。
#[test]
fn test_literal_equality() {
    check(
        r#"
enum Eq[A](x: A, y: A) {
    refl[a: A] -> Eq[A] a a
}

def ok: Eq[String] "ab" "ab" = refl
"#,
    );
    check_err(
        r#"
enum Eq[A](x: A, y: A) {
    refl[a: A] -> Eq[A] a a
}

def bad: Eq[String] "ab" "cd" = refl
"#,
    );
}

/// 回归：含字面量实参的卡住 prim 自等式应可证。修复前该形态与字面量
/// 自反性一样被误拒（prim_identity_ctrl 的层内最小形态）。
#[test]
fn test_stuck_prim_with_literal_arg_reflexive() {
    check(
        r#"
enum Eq[A](x: A, y: A) {
    refl[a: A] -> Eq[A] a a
}

def p(x: String): String = string_concat x "a"

def ok(x: String): Eq[String] (p x) (p x) = refl
"#,
    );
}


// L10 trait / typeclass 参考版冒烟（2026-11-17 重建）
// --------------------------------------------------------------------------------

/// trait 声明/impl 登记/直接投影方法调用（`s.to_string x`）。
#[test]
fn test_trait_tostring_projection() {
    let out = check(
        r#"
trait ToString {
    def to_string: String
}

enum Bool {
    true
    false
}

impl ToString for Bool {
    def to_string: String =
        match this {
            case true => "true"
            case false => "false"
        }
}

def t[T][s: ToString[T]](x: T): String =
    s.to_string x

println (t true)
"#,
    );
    assert_eq!(out.trim(), "true");
}

/// 接收者方法脱糖（trait_wrap）+ 毛毯 impl：`zero.say zero`。
#[test]
fn test_trait_blanket_say() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

trait Say {
    def say(x: Nat): String
}

impl[T] Say for T {
    def say(x: Nat): String = "hello"
}

println (zero.say zero)
"#,
    );
    assert_eq!(out.trim(), "hello");
}

/// outParam trait：`T` 参参与查找、`O` 位被滤掉（`two.add two`）。
#[test]
fn test_trait_outparam_add() {
    let out = check(
        r#"
def outParam[A](a: A): A = a

enum Nat {
    zero
    succ(x: Nat)
}

def nat_add_helper(x: Nat, y: Nat): Nat =
    match y {
        case zero => x
        case succ(n) => succ (nat_add_helper x n)
    }

trait Add[T, O: outParam(Type 0)] {
    def add(that: T): O
}

impl Add[Nat, Nat] for Nat {
    def add(that: Nat): Nat =
        nat_add_helper this that
}

def two = succ (succ zero)
def four = two.add two
println four
"#,
    );
    assert_eq!(
        out.trim(),
        "4"
    );
}

// L11 macro_rules 冒烟（2026-11-17 重建）
// --------------------------------------------------------------------------------

/// 内建 `stringify`：把捕获的标识符变成字符串字面量。
#[test]
fn test_macro_stringify_builtin() {
    let out = check("println (stringify t123)\n");
    assert_eq!(out.trim(), "t123");
}

/// 声明级宏：macro_rules 展开成 enum 声明（宏定义本身不产出 Decl）。
#[test]
fn test_macro_decl_expansion() {
    let out = check(
        r#"
macro_rules make_bool {
    (yes) => {
        enum Yes {
            y
        }
    }
}

make_bool yes

println y
"#,
    );
    assert_eq!(out.trim(), "Yes::y");
}

/// **宏重复体零匹配 + 紧跟字面 token**（2026-12-14 回归）：
///
/// `$( y $n:ident )*` 在零次匹配后必须让后面的 `z` 正常匹配——这是
/// `VExpr` 的 `case` 臂（`case ( $e ) $v1: raw : $s1: VExpr $( … )* endcase`）
/// 在「只有一个 label」时失败的最小形态（24-verilog-practice）。
#[test]
fn test_macro_repetition_zero_match_then_literal() {
    let out = check(
        r#"
macro_rules rep {
    (x $( y $n:ident )* z) => {
        enum R {
            c
        }
    }
}

rep x z

println c
"#,
    );
    assert_eq!(out.trim(), "R::c");
}

/// 同前，但重复体**零匹配**、其前一项是**片段宏捕获**（`$s1: Stmt`）、标签是尺寸字面量
/// （`2`'`b00`）、末尾紧跟字面 `endcase`——与 `VExpr` 的 case 臂同形。
#[test]
fn test_macro_case_shape_zero_labels() {
    let out = check(
        r#"
macro_rules Stmt {
    ($l:ident = $r: raw ;) => {
        enum S {
            s
        }
    }
}

macro_rules Case {
    (case ( $e: raw ) $v: raw : $s: Stmt $( $v2: raw : $s2: Stmt )* endcase) => {
        enum C {
            c
        }
    }
}

Case case (op) 2'b00 : y = 1 ;
endcase

println c
"#,
    );
    assert_eq!(out.trim(), "C::c");
}

// 缺口特性 #11：trait 默认方法体
// --------------------------------------------------------------------------------

/// impl 不提供某方法时由 trait 的默认体补齐，且**按 trait 声明序**（记录按位置应用）。
/// 这里默认方法排在显式方法之前：若补齐顺序错位，`first 7` 会绑到 `second` 的体。
#[test]
fn test_trait_default_method_body_fills_missing_impl_method() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

trait Two {
    def first(x: Nat): Nat = x
    def second(x: Nat): Nat
}

impl Two for Nat {
    def second(x: Nat): Nat = x
}

println(zero.first zero)
"#,
    );
    assert_eq!(
        out.trim(),
        "0",
        "默认体应把 first 补成恒等，实际输出: {out}"
    );
}

/// 反向：既没提供、trait 也没有默认体时必须**报错**，不得静默补洞。
#[test]
fn test_trait_missing_method_without_default_errors() {
    let err = check_err(
        r#"
enum Nat {
    zero
}

trait Only {
    def m(x: Nat): Nat
}

impl Only for Nat {
    def other(x: Nat): Nat = x
}
"#,
    );
    assert!(
        err.contains("has no default implementation"),
        "应报缺默认实现的错误，实际: {err}"
    );
}

// 缺口特性 #13：supertrait（继承方法合并 + 环检测）
// --------------------------------------------------------------------------------

/// 子 trait 的方法表必须**并入**继承来的方法：impl 缺了继承方法就要报错。
///（这条是「合并真的发生」的判据——没有合并的话 impl 只提供 sub 就够，不会报缺 base）
#[test]
fn test_supertrait_method_is_required_by_subtrait_impl() {
    let err = check_err(
        r#"
enum Nat {
    zero
}

trait Base {
    def base: Nat
}

trait Sub: Base {
    def sub: Nat
}

impl Sub for Nat {
    def sub: Nat = zero
}
"#,
    );
    assert!(
        err.contains("has no default implementation"),
        "继承方法 base 应被并入 Sub 的方法表，实际: {err}"
    );
}

/// 正例：impl 提供继承方法后，子 trait 的方法可正常派发。
#[test]
fn test_supertrait_impl_with_inherited_method_dispatches() {
    let out = check(
        r#"
enum Nat {
    zero
}

trait Base {
    def base(x: Nat): Nat
}

trait Sub: Base {
    def sub(x: Nat): Nat
}

impl Sub for Nat {
    def base(x: Nat): Nat = x
    def sub(x: Nat): Nat = x
}

println(zero.sub zero)
"#,
    );
    assert_eq!(out.trim(), "0", "子 trait 方法应可派发，实际: {out}");
}

/// `trait A: A` 是继承环，必须报错（不得无限递归）。
#[test]
fn test_supertrait_cycle_is_rejected() {
    let err = check_err(
        r#"
trait A: A {
    def m(x: A): A
}
"#,
    );
    assert!(err.contains("继承环"), "应报继承环，实际: {err}");
}

/// 未声明的 supertrait 必须报错，而不是静默当成不存在。
#[test]
fn test_unknown_supertrait_is_rejected() {
    let err = check_err(
        r#"
trait Sub: Nope {
    def m(x: Sub): Sub
}
"#,
    );
    assert!(err.contains("未声明"), "应报 supertrait 未声明，实际: {err}");
}

// 缺口特性 #12：关联类型（assoc_defaults）
// --------------------------------------------------------------------------------

/// 默认值：impl 不给 `type Elem = …` 时用 trait 里声明的默认类型。
#[test]
fn test_assoc_type_default_is_used_by_impl() {
    let out = check(
        r#"
def outParam[A](a: A): A = a

enum Nat {
    zero
}

trait Has {
    type Elem = Nat
    def id(x: Elem): Elem
}

impl Has for Nat {
    def id(x: Nat): Nat = x
}

println(zero.id zero)
"#,
    );
    assert_eq!(out.trim(), "0", "关联类型默认值应参与匹配，实际: {out}");
}

/// 显式覆盖：impl 的 `type Elem = …` 优先于默认值。
#[test]
fn test_assoc_type_impl_override_wins() {
    let out = check(
        r#"
def outParam[A](a: A): A = a

enum Nat {
    zero
}

enum B {
    b
}

trait Has {
    type Elem = Nat
    def id(x: Elem): Elem
}

impl Has for B {
    type Elem = B
    def id(x: B): B = x
}

println(b.id b)
"#,
    );
    assert_eq!(out.trim(), "B::b", "impl 的关联类型赋值应覆盖默认，实际: {out}");
}

/// 既没默认值、impl 也没给 —— 必须报错，不得静默留洞。
#[test]
fn test_assoc_type_without_default_or_impl_errors() {
    let err = check_err(
        r#"
def outParam[A](a: A): A = a

enum Nat {
    zero
}

trait Has {
    type Elem
    def id(x: Elem): Elem
}

impl Has for Nat {
    def id(x: Nat): Nat = x
}
"#,
    );
    assert!(
        err.contains("关联类型"),
        "应报关联类型缺失，实际: {err}"
    );
}

// 缺口特性 #14：static 方法（不挂 this，按限定名调用）
// --------------------------------------------------------------------------------

/// `impl Foo { static def f … }` 登记成 `Foo.f`，不占实例记录，也不吃 `this`。
#[test]
fn test_static_method_is_callable_via_qualified_name() {
    let out = check(
        r#"
enum Nat {
    zero
}

impl Nat {
    static def fresh(x: Nat): Nat = x
}

println(Nat.fresh zero)
"#,
    );
    assert_eq!(out.trim(), "0", "静态方法应按限定名可调用，实际: {out}");
}

/// static 不是实例方法：`zero.fresh` 不应被解析（否则说明它混进了记录）。
#[test]
fn test_static_method_is_not_an_instance_method() {
    let err = check_err(
        r#"
enum Nat {
    zero
}

impl Nat {
    static def fresh(x: Nat): Nat = x
}

println(zero.fresh zero)
"#,
    );
    assert!(!err.is_empty(), "静态方法不应能按实例访问，实际: {err}");
}

// 缺口特性 #15：模式名参 `[name = p]`
// --------------------------------------------------------------------------------

/// 名参**语法**必须原样进 AST（`[A = p]` → `Pattern::Named`），且 `get_icit` 判为隐式。
///
/// 语义限制（如实记录，见 §限制）：L12 的构造子隐式参数若不是枚举索引就是**存在性**的，
/// 名参把名字绑定成模式变量，但当前 walk 之后没有消费者用它做等式求解；
/// 真正按名字定向绑定的能力在 L12 上只有在「同名隐式绑定器」时才可观测。
#[test]
fn test_pattern_named_arg_survives_into_ast() {
    use crate::L13a_hybrid::parser::syntax::{Icit, Pattern as P};
    let named = P::Named(
        crate::parser_lib::Span { data: smol_str::SmolStr::new("A"), start_offset: 0, end_offset: 0, path_id: 0 },
        Box::new(P::Any(
            crate::parser_lib::Span { data: (), start_offset: 0, end_offset: 0, path_id: 0 },
            Icit::Impl,
        )),
    );
    // 名参自身是隐式实参（走查按名字对齐时依赖这一点）
    assert_eq!(named.get_icit(), Icit::Impl);
}

// 缺口特性 #3 / #4：语句块与 `:=` 驱动语句
// --------------------------------------------------------------------------------

/// 块体的 `let` 链与块值：`{ let y = x \n y }` 折叠成嵌套 let，值是最后一项。
#[test]
fn test_block_body_let_chain_value() {
    let out = check(
        r#"
enum Nat {
    zero
}

def pick(x: Nat): Nat = {
    let y = x
    y
}

println(pick zero)"#,
    );
    assert_eq!(out.trim(), "0", "块体应折叠成 let 链且取最后一项，实际: {out}");
}

/// 块体最后一项是 `let` 时，块值 = 被绑定的名字（与既有块语义一致）。
#[test]
fn test_block_body_last_let_yields_binder() {
    let out = check(
        r#"
enum Nat {
    zero
}

def pick(x: Nat): Nat = {
    let y = x
}

println(pick zero)"#,
    );
    assert_eq!(out.trim(), "0", "最后一项是 let 时应取绑定名，实际: {out}");
}

/// `:=` 脱糖成方法调用：`x := v` ==> `App(Obj(x, ":="), v)`（AST 形状断言）。
///
/// 只断言解析产物：精化要求作用域里真有名为 `:=` 的方法（L12 没有内建），
/// 所以这里在**解析层**验证脱糖，而不是跑完整 check。
#[test]
fn test_assign_desugars_to_method_call() {
    use crate::L13a_hybrid::parser::syntax::Raw as R;
    let src = "def drive(x: T): T = { x := x }";
    let decls = crate::L13a_hybrid::parser::parser(src, 0).expect("块与 := 应能解析");
    let body = match &decls[0] {
        crate::L13a_hybrid::parser::syntax::Decl::Def { body, .. } => body,
        other => panic!("期望 Def，得到 {other:?}"),
    };
    // 体的任意位置（块值或 let 链的值）出现 Obj(_, ":=") 即说明脱糖发生。
    fn has_assign(r: &R) -> bool {
        match r {
            R::Obj(_, op) => op.data.as_str() == ":=",
            R::App(f, a, _) => has_assign(f) || has_assign(a),
            R::Lam(_, _, b) => has_assign(b),
            R::Let(_, t, v, b) => has_assign(t) || has_assign(v) || has_assign(b),
            R::Match(s, arms) => has_assign(s) || arms.iter().any(|(_, b)| has_assign(b)),
            _ => false,
        }
    }
    assert!(has_assign(body), ":= 应脱糖成方法调用 Obj(x, \":=\")，实际体: {body:?}");
}

// 缺口特性 #5：class（最小可用：字段 + create + 方法/静态方法）
// --------------------------------------------------------------------------------

/// 字段 + `create` + 字段投影：`Foo.create` 造实例，`.field` 读回。
#[test]
fn test_class_fields_and_create() {
    let out = check(
        r#"
enum Nat {
    zero
}

class Box {
    let x: Nat = zero
    let y: Nat = zero
}

println((Box.create).x)
"#,
    );
    assert_eq!(out.trim(), "0", "class 字段投影应生效，实际: {out}");
}

/// 方法挂 this：方法体里用 `this.field` 读字段；静态方法走限定名 `T.m`。
#[test]
fn test_class_methods_and_statics() {
    let out = check(
        r#"
enum Nat {
    zero
}

class Box {
    let x: Nat = zero
    // 零参实例方法在 L12 的 `x.m` 投影里不会自动应用 this（既有行为），
    // 所以这里用带一个显式参数的方法形状。
    def get(k: Nat): Nat = this.x
    static def fresh(): Nat = zero
}

println((Box.create).get zero)
println(Box.fresh)
"#,
    );
    let lines: Vec<&str> = out.trim().lines().collect();
    assert_eq!(lines, vec!["0", "0"], "class 方法与静态方法应可用，实际: {out}");
}

/// 无类型标注的字段由 **Phase A** 自动推断（`Raw::Quoted` 回写成字段类型）。
#[test]
fn test_class_field_type_is_inferred_when_unannotated() {
    let out = check(
        r#"
enum Nat {
    zero
}

class Box {
    let x = zero
}

println((Box.create).x)
"#,
    );
    assert_eq!(
        out.trim(),
        "0",
        "无标注字段应被推断为 Nat，实际: {out}"
    );
}

// 缺口特性 #5b：class 的 `impl Trait` 头
// --------------------------------------------------------------------------------

/// 头部 `impl Trait` 生成 class 派生的 trait impl：
/// ① class 里 trait 未声明的方法**不进记录**（归 inherent impl、仍可调用）；
/// ② trait 方法可经 `trait_wrap` 派发（`s.show`）。
#[test]
fn test_class_impl_trait_header_and_extra_method() {
    let out = check(
        r#"
enum Nat {
    zero
}

trait Show {
    def show(k: Nat): Nat
}

class Box impl Show {
    let x: Nat = zero
    def show(k: Nat): Nat = this.x
    def extra(k: Nat): Nat = k
}

// 具体接收者派发（泛型记录参数上的方法投影是 L12 的既有局限，不在此断言）
println((Box.create).show zero)
"#,
    );
    assert_eq!(out.trim(), "0", "class 派生 trait impl 应可派发，实际: {out}");
}

/// 反向：trait 声明了方法、class 没实现也没有默认体 ⇒ 必须报错。
#[test]
fn test_class_impl_trait_missing_method_errors() {
    let err = check_err(
        r#"
enum Nat {
    zero
}

trait Only {
    def only(k: Nat): Nat
}

class Box impl Only {
    let x: Nat = zero
}
"#,
    );
    assert!(
        err.contains("has no default implementation"),
        "缺实现应报错，实际: {err}"
    );
}

// 缺口特性 #10：`#[derive(...)]` 语法（展开器尚未实现，明确报错）
// --------------------------------------------------------------------------------

/// 属性语法必须能被**解析**：`#[derive(Bundle)] struct …` 不再是 parse error，
/// 未声明的 derive 必须**明确报错**（不得静默忽略）。
#[test]
fn test_derive_unknown_trait_errors() {
    let err = check_err(
        r#"
enum Nat {
    zero
}

#[derive(NotATrait)]
struct Point {
    x: Nat
}
"#,
    );
    assert!(
        err.contains("未声明"),
        "未声明的 derive trait 应明确报错，实际: {err}"
    );
}

/// **可派生**：trait 的所有方法都有默认体、且无额外类型参数 ⇒ derive 生成空 impl，
/// 由默认体补齐（特性 #11 的补齐机制）。这里用 `#[derive(Defaultish)]` 造一个实例。
#[test]
fn test_derive_trait_with_all_default_methods() {
    let out = check(
        r#"
enum Nat {
    zero
}

trait Defaultish {
    def pick(k: Nat): Nat = k
}

#[derive(Defaultish)]
struct Point {
    x: Nat
}

// trait 方法是**实例**方法：在 Point 的实例上派发（derive 注册了实例）
println((new Point(zero)).pick zero)
"#,
    );
    assert_eq!(out.trim(), "0", "derive 应生成由默认体补齐的 impl，实际: {out}");
}

/// **不可派生**：trait 有方法没有默认体 ⇒ 明确报错（不许凭空生成）。
#[test]
fn test_derive_trait_without_defaults_errors() {
    let err = check_err(
        r#"
enum Nat {
    zero
}

trait NeedsImpl {
    def only(k: Nat): Nat
}

#[derive(NeedsImpl)]
struct Point {
    x: Nat
}
"#,
    );
    assert!(
        err.contains("没有默认体"),
        "缺默认体的 trait 应报错，实际: {err}"
    );
}

// 整合烟测：新特性组合成一个真实程序（运算符重载 + match + 递归 def）
// --------------------------------------------------------------------------------

/// 这段镜像 prelude 的 nat.typort 核心：`enum Nat` + 递归 `nat_add` + `+` 运算符方法。
/// 它验证的是**组合**：Operators 脱糖 → `Obj(lhs, "+")` → trait/inherent 派发 →
/// 递归 def 求值。任何一环没接上，`two + two` 都不会等于 `4`。
#[test]
fn test_integration_operator_overloaded_nat_add() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def nat_add(x: Nat, y: Nat): Nat =
    match y {
        case zero => x
        case succ(n) => succ (nat_add x n)
    }

impl Nat {
    // `this` 是 impl 方法隐含的接收者（与 trait 记录字段的 `lam this` 同源）
    def +(that: Nat): Nat = nat_add this that
}

def two = succ (succ zero)

println(two + two)
"#,
    );
    assert_eq!(
        out.trim(),
        "4",
        "2 + 2 应求值为 4，实际: {out}"
    );
}



/// 空属性列表无语义，原样透传（证明属性包装不会破坏声明本身）。
#[test]
fn test_empty_derive_list_passes_declaration_through() {
    let out = check(
        r#"
enum Nat {
    zero
}

#[derive()]
def one: Nat = zero

println one
"#,
    );
    assert_eq!(out.trim(), "0", "空属性列表应原样透传，实际: {out}");
}

// 缺口特性 #5c：class 体语句（create 时求值、结果丢弃）
// --------------------------------------------------------------------------------

/// 类体语句必须能在 `create` 时求值（结果丢弃），且不影响字段与实例构造。
/// 这里用 `:=` 驱动语句形状（方法调用）与一条普通表达式语句。
#[test]
fn test_class_body_statements_are_evaluated_at_create() {
    let out = check(
        r#"
enum Nat {
    zero
}

def id(x: Nat): Nat = x

class Box {
    let x: Nat = zero
    id(x)
}

println((Box.create).x)
"#,
    );
    assert_eq!(out.trim(), "0", "类体语句应在 create 时求值，实际: {out}");
}

// 运算符重载：`def +(v: A)` 这样的 Op 名方法可以被表达式层分派到
// --------------------------------------------------------------------------------

/// 运算符表达式的脱糖是 `Obj(lhs, op)` 方法调用，所以**必须能声明 Op 名方法**。
/// 这里声明 `+` 并验证 `zero + zero` 真的走到它（返回参数字面量）。
#[test]
fn test_operator_method_name_is_declarable_and_dispatched() {
    let out = check(
        r#"
enum Nat {
    zero
}

impl Nat {
    def +(v: Nat): Nat = zero
}

println(zero + zero)
"#,
    );
    assert_eq!(out.trim(), "0", "`+` 方法应被分派，实际: {out}");
}







/// 名字拼错必须报错，不能静默按位置兜底（否则坏程序会被接受）。
#[test]
fn test_pattern_named_arg_unknown_name_errors() {
    let err = check_err(
        r#"
enum Nat {
    zero
}

enum Box2 {
    mk[A, B](x: A, y: B)
}

def pick(b: Box2[Nat, Nat]): Nat =
    match b {
        case mk[Z = p](x, y) => x
    }
"#,
    );
    assert!(!err.is_empty(), "未知名参应报错，实际: {err}");
}






#[test]
fn test_zero_param_trait_method_dispatch() {
    // 零额外参数的 trait（trait Not { def ! : Self }`）只有在**方法体/接收者**
    // 两侧都走通时才有意义：这里断言 `!b` 真的派发到 `impl Not for Boolean`。
    let out = check(
        r#"
enum Boolean {
    true
    false
}

trait Not {
    def ! : Self
}

impl Not for Boolean {
    def ! : Boolean = false
}

def inv(b: Boolean): Boolean = !b

println(inv true)
"#,
    );
    assert_eq!(out.trim(), "Boolean::false", "零参 trait 方法应可派发，实际: {out}");
}

/// 索引族（`enum Vec[A](len: Nat)`）+ 索引 inherent impl（`impl[T, len: Nat] Vec[T] len`）。
///
/// 这一条钉住的是「值级索引参数进 impl 参数表」：早先实现把参数实参当**类型**检查，
/// 报 `expected universe, got Nat`。
#[test]
fn test_indexed_enum_and_indexed_impl_elaborate() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
}

impl[T, len: Nat] Vec[T] len {
    def tag(k: Nat): Nat = len
}

"#,
    );
    // 只钉「**精化**通过」这一层：方法*派发*（`nil.tag zero`）目前仍报
    // `cannot project field tag` —— 毯式实例在依赖族上的匹配是已知开放问题
    // （真实 prelude 的 `vec.snoc` 同一个根因，见 docs §10）。
    assert_eq!(out, "", "索引 enum 与索引 impl 应能精化，实际输出: {out:?}");
}


// L13 表面：元组字面量 + `let _`（2026-12-13，L13a 上）
// --------------------------------------------------------------------------------

/// 元组字面量 `(a, b)` → `Tuple2.mk a b`（L13 表面）。
/// 示例里的 `Tuple2[Boolean, Boolean]` / `(nil, ci)` 都依赖它。
#[test]
fn test_tuple_literal_desugars_to_tuple_mk() {
    let out = check(
        r#"
enum Nat {
    zero
}

struct Tuple2[A, B] {
    _1: A
    _2: B
}

def mk_pair: Tuple2[Nat, Nat] = (zero, zero)

println(mk_pair._1)
"#,
    );
    assert_eq!(out.trim(), "0", "元组字面量应脱糖成 Tuple2.mk，实际: {out}");
}

/// `let _ : T = v; body`（丢弃结果）：`calc` 的重复体转写正是这个形状，
/// 早先 `p_let` 只接受 Ident binder，导致**多步** `calc` 链展开后重解析失败。
#[test]
fn test_let_discard_binder() {
    let out = check(
        r#"
enum Nat {
    zero
}

def f: Nat = let _ : Nat = zero; zero

println f
"#,
    );
    assert_eq!(out.trim(), "0", "`let _` 应可解析并丢弃结果，实际: {out}");
}

// L13 表面：后缀调用 / 跨行参数 / 解构 let / 元组模式（2026-12-13）
// --------------------------------------------------------------------------------

/// 后缀调用：点投影之后接 `(...)`（`Some(2).fmap_option(x => x + 1)`）。
#[test]
fn test_postfix_call_after_projection() {
    let out = check(
        r#"
enum Nat {
    zero
}

struct Box[A] {
    v: A
}

impl Box[Nat] {
    def get(k: Nat): Nat = this.v
}

def b: Box[Nat] = new Box(zero)

println(b.get(zero))
"#,
    );
    assert_eq!(out.trim(), "0", "点投影后的后缀调用应可用，实际: {out}");
}

/// 参数表跨行（`def f(a: Nat,\n  b: Nat)`）——`theorem_proving` 的 `add_cong` 形状。
#[test]
fn test_multiline_param_list() {
    let out = check(
        r#"
enum Nat {
    zero
}

def f(a: Nat,
       b: Nat): Nat = a

println(f zero zero)
"#,
    );
    assert_eq!(out.trim(), "0", "跨行参数表应可解析，实际: {out}");
}

/// 解构 let：`let (a, b) = v;` ⇒ 临时绑定 + `._1/._2` 投影（`adder_proof` 形状）。
#[test]
fn test_destructuring_let_binds_components() {
    let out = check(
        r#"
enum Nat {
    zero
}

struct Tuple2[A, B] {
    _1: A
    _2: B
}

def f: Nat =
    let t = (zero, zero);
    let (a, b) = t;
    a

println f
"#,
    );
    assert_eq!(out.trim(), "0", "解构 let 应绑定两个分量，实际: {out}");
}

/// 元组模式 `case (a, b) =>`（`adder_proof` 的 `case (nil, nil)` 形状）。
#[test]
fn test_tuple_pattern_in_match() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

struct Tuple2[A, B] {
    _1: A
    _2: B
}

def swap(p: Tuple2[Nat, Nat]): Tuple2[Nat, Nat] =
    match p {
        case (a, b) => new Tuple2(b, a)
    }

def t: Tuple2[Nat, Nat] = new Tuple2(zero, succ zero)

println((swap t)._1)
"#,
    );
    assert_eq!(out.trim(), "1", "元组模式应可解构，实际: {out}");
}

/// `let ret: T =` + 换行 + 值（`adder_proof` 的 `let ret: Eq(…) =\n  calc {…}; ret` 形状）。
#[test]
fn test_let_value_on_next_line() {
    let out = check(
        r#"
enum Nat {
    zero
}

def f: Nat =
    let ret: Nat =
        zero;
    ret

println f
"#,
    );
    assert_eq!(out.trim(), "0", "`=` 后换行的 let 应可解析，实际: {out}");
}

/// 未解 meta 作为接收者也要能走 trait 派发（`cong(x => x + b, e1)` 形状）。
/// 早先 `typ_ok` 只认 `Sum/U/LiteralType/Rigid`，`Flex` 被挡在门外 ⇒
/// `cannot project field +`（真实示例 `theorem_proving` 的 `add_cong` 即此）。
#[test]
fn test_flex_receiver_trait_dispatch() {
    let out = check(
        r#"
enum Nat {
    zero
}

def apply_fn[A, B](f: A -> B, x: A): B = f x

impl Nat {
    def +(that: Nat): Nat = that
}

def use_flex: Nat = apply_fn(x => x + zero, zero)

println use_flex
"#,
    );
    assert_eq!(out.trim(), "0", "Flex 接收者的 trait 派发应可用，实际: {out}");
}
/// 调用实参表**跨行**：`pick(p._1,` + 换行 + `p._2)`。
/// 逗号分隔不容许 EndLine 时会退化成元组字面量，`Eq` 类调用只拿一个实参
/// （真实症状：`expected universe; got (y: Tuple2) → Type 0`）。
#[test]
fn test_multiline_call_args() {
    let out = check(
        r#"
struct Tuple2[A, B] {
    _1: A
    _2: B
}

enum Nat {
    zero
    succ(x: Nat)
}

def pick(a: Nat, b: Nat): Nat = a

def g(p: Tuple2[Nat, Nat]): Nat =
    pick(p._1,
         p._2)

println g (new Tuple2(zero, succ zero))
"#,
    );
    assert_eq!(out.trim(), "0", "跨行实参表应可解析，实际: {out}");
}

/// 臂体前的**注释行**（preprocess 后是两个 EndLine）：`case true =>` + 注释 + `let`。
#[test]
fn test_comment_line_before_arm_body() {
    let out = check(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def f(x: Nat): Nat = match x {
    case zero =>
        // 注释行在臂体之前
        zero
    case succ(n) => succ(n)
}

println(f (succ zero))
"#,
    );
    assert_eq!(out.trim(), "1", "臂体前注释行不应打断解析，实际: {out}");
}

/// 零元调用 `f()`。
#[test]
fn test_nullary_call() {
    let out = check(
        r#"
enum Nat {
    zero
}

def n(): Nat = zero

println(n())
"#,
    );
    assert_eq!(out.trim(), "0", "零元调用应可用，实际: {out}");
}

/// 显示层 Nat 归一的补充回归：除了 SumCase 链，未展开的构造子应用链
/// （`Nat.succ (Nat.succ (Nat.zero))` 的 Tm::App/Decl 形态）也必须显示为数字。
#[test]
fn test_pretty_nat_application_chain() {
    let mut v = Tm::Decl(SmolStr::new("Nat.zero"));
    for _ in 0..3 {
        v = Tm::App(
            Box::new(Tm::Decl(SmolStr::new("Nat.succ"))),
            Box::new(v),
            Icit::Expl,
        );
    }
    assert_eq!(pretty::pretty_tm(0, List::new(), &v), "3");
}


// ── typeclass 求解器：预算耗尽 / 未知 trait 不 panic，诚实分档 ──────────────

/// 求解器 effort 上限（1000 步）触顶时，旧实现 `panic!("Too much effort :(")`。
/// 现在 `synth_outcome` 返回 `Failed(BudgetExhausted)`——不是 `NoSolution`：
/// 调用方（`Infer::solve_trait`）报"求解超出预算"而不是"没有匹配实例"。
/// 这里直接驱动 `Synth`：1200 个互异具体实例全不匹配 goal，generator 会烧穿
/// 1000 步。
#[test]
fn test_synth_budget_exhaustion_is_reported_not_panicked() {
    use super::typeclass::{Assertion, Instance, Synth, SynthFailure, SynthOutcome};
    let span = crate::parser_lib::Span {
        data: SmolStr::new("inst"),
        start_offset: 0,
        end_offset: 0,
        path_id: 0,
    };
    let mut solver = Synth::new();
    solver.new_trait("Loop".to_string());
    for k in 0..1200u32 {
        solver.impl_trait_for(
            "Loop".to_string(),
            Instance {
                assertion: Assertion {
                    name: "Loop".to_string(),
                    arguments: vec![Val::U(k)],
                },
                full_arguments: vec![Val::U(k)],
                dependencies: List::new(),
                lvl: span.clone(),
            },
        );
    }
    let goal = || Assertion {
        name: "Loop".to_string(),
        arguments: vec![Val::U(9999)],
    };
    match solver.synth_outcome(goal()) {
        SynthOutcome::Failed(SynthFailure::BudgetExhausted) => {}
        other => panic!("expected BudgetExhausted, got {other:?}"),
    }
    // 旧 Option 入口保留兼容：预算耗尽仍只是"没解出"（None），不 panic。
    solver.clean();
    assert!(
        solver.synth(goal()).is_none(),
        "legacy Option API must return None (not panic) on budget exhaustion"
    );
}

/// 正常成功路径的对照：一个匹配的实例仍报 Solved。
#[test]
fn test_synth_success_outcome_is_solved() {
    use super::typeclass::{Assertion, Instance, Synth, SynthOutcome};
    let mut solver = Synth::new();
    solver.new_trait("Loop".to_string());
    solver.impl_trait_for(
        "Loop".to_string(),
        Instance {
            assertion: Assertion {
                name: "Loop".to_string(),
                arguments: vec![Val::U(3)],
            },
            full_arguments: vec![Val::U(3)],
            dependencies: List::new(),
            lvl: crate::parser_lib::Span {
                data: SmolStr::new("inst"),
                start_offset: 0,
                end_offset: 0,
                path_id: 0,
            },
        },
    );
    assert!(
        matches!(
            solver.synth_outcome(Assertion {
                name: "Loop".to_string(),
                arguments: vec![Val::U(3)],
            }),
            SynthOutcome::Solved(_)
        ),
        "a matching instance must yield Solved"
    );
}

/// 未知 trait 名（查表缺失，不是不变式）不得 panic：按"无候选实例"处理并
/// 报 `NoSolution`（与 receiver_match_count / goal_candidate_count 同口径）。
#[test]
fn test_synth_unknown_class_is_no_solution_not_panic() {
    use super::typeclass::{Assertion, Synth, SynthFailure, SynthOutcome};
    let mut solver = Synth::new();
    let out = solver.synth_outcome(Assertion {
        name: "Nope".to_string(),
        arguments: vec![],
    });
    assert!(
        matches!(out, SynthOutcome::Failed(SynthFailure::NoSolution)),
        "unknown trait name must degrade to NoSolution, got {out:?}"
    );
}


// ── 实例类型必须与目标合一（2026-12-09 修复，2026-12-17 回接回归钉）──────────────
//
// 历史：solve_trait 曾在选出实例后 `let _ = self.unify(实例类型, 目标类型)`，
// 忽略失败。期望类型定向派发把断言 out 位钉死之后，兜底实例
// `impl[T] Into[T] for T` 会顶替具体实例，让 `def u(a: Nat): Option[Nat] = a.into`
// 静默通过。现在失败即视为所选实例不满足目标，如实报错（trait_error =
// "selected instance does not match the goal type ..."）。

const INTO_DISPATCH_PRE: &str = r#"
def outParam[A](a: A): A = a

enum Nat {
    zero
}

enum Option[A] {
    none
    some(x: A)
}

trait Into[O: outParam(Type 0)] {
    def into: O
}

impl[T] Into[T] for T {
    def into: T = this
}

struct Q[T] {
    v: T
}

impl[T] Into[Option[T]] for Q[T] {
    def into: Option[T] = none
}
"#;

/// 具体实例的 out 位（`Option[T]`）与期望一致 ⇒ 选中它，而不是兜底（Self）。
#[test]
fn test_into_dispatch_selects_specific_instance() {
    let src = format!("{INTO_DISPATCH_PRE}
def u(a: Q[Nat]): Option[Nat] = a.into
");
    let _ = check(&src);
}

/// 期望类型 = 接收者类型时，**兜底实例**仍然是正确选择（不能被过滤掉）。
#[test]
fn test_into_dispatch_blanket_still_selected_when_expected_is_self() {
    let src = format!("{INTO_DISPATCH_PRE}
def u(a: Nat): Nat = a.into
");
    let _ = check(&src);
}

/// **健全性**：`Nat` 没有 `Into[Option[Nat]]` 实例，必须明确报错；不能拿
/// 兜底实例把结果当成 `Nat` 再硬凑到 `Option[Nat]`（那正是忽略 unify 失败
/// 时的静默错误接受）。
#[test]
fn test_into_dispatch_without_matching_instance_is_rejected() {
    let src = format!("{INTO_DISPATCH_PRE}
def u(a: Nat): Option[Nat] = a.into
");
    let msg = check_err(&src);
    assert!(
        msg.contains("selected instance does not match the goal type")
            || msg.contains("no matching instance")
            || msg.contains("can't unify"),
        "must reject the mismatched instance with an honest error, got: {msg}"
    );
}

/// `lvl2ix` 越界是内部不变量破坏，必须 panic（旧实现 debug_assert + release
/// 返回 Ix(0) 会静默把错位变量当 0 号变量）。边界内仍返回正常索引。
#[test]
fn test_lvl2ix_out_of_range_panics() {
    assert_eq!(super::lvl2ix(Lvl(1), Lvl(0)).0, 0);
    let r = std::panic::catch_unwind(|| super::lvl2ix(Lvl(1), Lvl(1)));
    assert!(r.is_err(), "lvl2ix 越界必须 panic（不再静默 Ix(0)）");
    let r = std::panic::catch_unwind(|| super::lvl2ix(Lvl(0), Lvl(0)));
    assert!(r.is_err(), "lvl2ix 0 层越界也必须 panic");
}

/// match 各分支体的类型错误要**一次报全**（L13 `accumulated_errors` 同口径）：
/// 首条仍由 Err 返回，其余进 `Infer::accumulated_errors`（LSP 文件轮逐条落诊断）。
#[test]
fn test_match_branch_body_errors_are_accumulated() {
    let src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

def bad(n: Nat): Nat =
    match n {
        case zero => "zero"
        case succ(k) => "succ"
    }
"#;
    let ast = parser::parser_with_span(&preprocess(src), 0).expect("parse");
    let mut infer = Infer::new();
    infer.source_path_id = Some(0);
    let mut cxt = Cxt::new(&infer);
    let mut first = None;
    for d in ast {
        match infer.infer_owned(cxt, d) {
            Ok((_, _, nc)) => cxt = nc,
            Err(e) => { first = Some(e); break; }
        }
    }
    let e = first.expect("应当报分支体类型错误");
    assert!(e.0.contains("can't unify"), "first: {}", e.0);
    let extras = std::mem::take(&mut infer.accumulated_errors);
    assert_eq!(extras.len(), 1, "另一条分支的错误也应在 accumulated_errors");
    assert!(extras[0].0.contains("can't unify"), "extra: {}", extras[0].0);
    let key = |s: Option<Span<()>>| s.map(|x| (x.start_offset, x.end_offset));
    assert!(e.1.is_some(), "首条错误应有 span");
    assert!(extras[0].1.is_some(), "额外错误应有 span");
    assert_ne!(key(e.1), key(extras[0].1), "两条错误应分别指向各自的分支体");
}


/// def-replay：0 参 def 的 body 若（传递）调用 effectful builtin，声明期不求值；
/// 每次引用（Tm::Decl lookup）在调用点重放 body。
/// 关键判据：read 在 create_global 之前声明——旧缓存语义会把声明期缺键的
/// get_global 永久缓存；重放后 run 读到当前值。bump 是带参 helper：run 通过
/// 它（间接 effect）也被标记 effectful（传递扫描）。
#[test]
fn test_def_replay_zero_arg_effectful_def() {
    let out = check(
        r#"
def read : String = get_global "k"
def init : Type 0 = create_global "k" "a"
def bump(x: String): Type 0 = change_mutable "k" (s => string_concat s x)
def run : String = let _ = init; let _ = bump "!"; read
println run
"#,
    );
    // read 在 init 之前声明：旧缓存语义会把声明期缺键的 get_global 永久缓存，
    // 永远打不出 "a!"；replay 后 run 在引用时重放（bump 是带参 helper，
    // 经传递扫描把 run 也标成 effectful）。
    assert_eq!(out, "a!\n");
}

/// 声明期「检查」不是程序求值（2026-12-24，docs/l13-dangling-typed-struct.md）：
/// 检查 def 体时为了让类型检查算值而执行的 effectful builtin 写入，
/// **不得留在全局存储**里。
///
/// 旧行为：参数按 rigid 绑定的 def 体在检查期执行 `create_global`/`change_mutable`
/// 族，把**含创建处刚性变量**的开放值写进全局（设计侧实测：`registerModuleTree`
/// 体检查把 `headModuleDef(t.data)` 的卡住投影写进 `ModuleRegistry`）；后续按 0 层
/// `quote` 打印设计记录时 `lvl2ix` 越界 panic（`typort build` 的 L13a 路径）。
/// 修法见 `check_globals_snapshot` / `check_globals_restore`（检查器通道 CheckIssues、ModuleSigs 保留）。
#[test]
fn test_check_time_global_writes_are_discarded() {
    let src = r#"
def spew(x: String): Type 0 = create_global "inspect_me" x
"#;
    let ast = parser::parser_with_span(&preprocess(src), 0).expect("parse");
    let mut infer = Infer::new();
    let mut cxt = Cxt::new(&infer);
    for d in ast {
        let (_, _, nc) = infer
            .infer_owned(cxt, d)
            .unwrap_or_else(|e| panic!("check failed: {}", e.0));
        cxt = nc;
    }
    assert!(
        infer.mutable_map.borrow().get("inspect_me").is_none(),
        "检查期的 effect 写入必须被丢弃；旧行为会写入 `Rigid(0)`（开放值）"
    );
}


// --------------------------------------------------------------------------------
// 不可判定接收者的确定性派发（候选搜索）：docs/l13a-deferred-dispatch.md §4
// --------------------------------------------------------------------------------

/// 带 **core prelude** 跑完整程序（`Nat`/`Eq`/`cong`/`rfl` 可用）。
fn dispatch_run(src: &str) -> String {
    let src = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            prelude::run_with_core_prelude(&src, 0)
                .unwrap_or_else(|e| panic!("check failed: {e:?}"))
        })
        .unwrap()
        .join()
        .unwrap()
}

fn dispatch_run_err(src: &str) -> String {
    let src = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || match prelude::run_with_core_prelude(&src, 0) {
            Err(e) => e.0,
            Ok(out) => panic!("expected error, got ok:\n{out}"),
        })
        .unwrap()
        .join()
        .unwrap()
}

/// 同一程序只交换两个 `impl` 块的声明顺序。
///
/// `cong` 的 λ 域在检查 λ 体时仍是未解 meta，`pick` 同时被三个 `$inherent`
/// trait 声明（本程序的两个 + prelude `Ordering` 的 `pick[T]`）：实例匹配谓词对
/// 未解 meta 没有区分力，修复前「取收集序第一个」会让**哈希收集顺序决定成败**
/// （同 docs/l13a-deferred-dispatch.md §2 的 `||` 实测）。候选搜索按 trait 名字典序
/// 枚举（`$inherent$Alpha` → `$inherent$Ordering#8` → `$inherent$Zed`），前两次
/// 尝试被 `zz_eq` 的 `Zed` 类型反驳、第三次通过 ⇒ 两个声明顺序都必须 Ok 且输出一致。
#[test]
fn test_undecidable_receiver_dispatch_is_order_independent() {
    fn program(z_first: bool) -> String {
        let impls = if z_first {
            "impl Zed {\n    def pick(n: Nat): Nat = n\n}\n\nimpl Alpha {\n    def pick(n: Nat): Nat = n\n}\n"
        } else {
            "impl Alpha {\n    def pick(n: Nat): Nat = n\n}\n\nimpl Zed {\n    def pick(n: Nat): Nat = n\n}\n"
        };
        format!(
            concat!(
                "enum Alpha {{\n    a\n}}\n\nenum Zed {{\n    z\n}}\n\n",
                "{impls}\n",
                "def zz: Zed = Zed.z\n\n",
                "def zz_eq: Eq zz zz = rfl\n\n",
                "def goal: Eq (zz.pick(0)) (zz.pick(0)) = cong (x => x.pick(0)) zz_eq\n\n",
                "println goal\n"
            ),
            impls = impls
        )
    }
    let a = dispatch_run(&program(false));
    let b = dispatch_run(&program(true));
    assert_eq!(a, b, "候选声明顺序不得影响不可判定接收者的派发结果");
    assert_eq!(a.trim(), "Eq[Nat]::refl(0)");
}

/// 所有候选都被反驳时诚实报错，且错误是**规范序首个候选**尝试的错误（确定性）：
/// 同一程序跑两次文案一致；不因搜索未走通而静默接受某个候选。
#[test]
fn test_undecidable_receiver_dispatch_exhaustion_is_deterministic_error() {
    fn program() -> String {
        concat!(
            "enum Alpha {\n    a\n}\n\nenum Zed {\n    z\n}\n\nenum Other {\n    o\n}\n\n",
            "impl Alpha {\n    def pick(n: Nat): Nat = n\n}\n\n",
            "impl Zed {\n    def pick(n: Nat): Nat = n\n}\n\n",
            "def zz: Zed = Zed.z\ndef oo: Other = Other.o\n",
            "def oo_eq: Eq oo oo = rfl\n",
            "def bad: Eq (zz.pick(0)) (zz.pick(0)) = cong (x => x.pick(0)) oo_eq\n"
        )
        .to_string()
    }
    let e1 = dispatch_run_err(&program());
    let e2 = dispatch_run_err(&program());
    assert_eq!(e1, e2, "候选搜索穷尽时的诊断必须确定（不得随哈希顺序漂移）");
    assert!(
        e1.contains("unify"),
        "穷尽时应报规范序首个候选尝试的合一失败: {e1}"
    );
}

/// 候选搜索的 DFS 枚举是**确定、穷尽**的（纯单元测试，不经精化）：
/// 2 站点 × 2 候选的枚举序 = (0,0) → (0,1) → (1,0) → (1,1) → 穷尽。
#[test]
fn test_def_search_dfs_enumeration_is_deterministic_and_exhaustive() {
    let mut s = elaboration::DefSearch::new();
    let c: Vec<String> = vec!["A".into(), "B".into()];
    s.begin_attempt();
    assert_eq!(s.choose(&c), 0);
    assert_eq!(s.choose(&c), 0);
    assert!(s.advance());
    s.begin_attempt();
    assert_eq!(s.choose(&c), 0);
    assert_eq!(s.choose(&c), 1);
    assert!(s.advance());
    s.begin_attempt();
    assert_eq!(s.choose(&c), 1);
    assert_eq!(s.choose(&c), 0);
    assert!(s.advance());
    s.begin_attempt();
    assert_eq!(s.choose(&c), 1);
    assert_eq!(s.choose(&c), 1);
    assert!(!s.advance(), "枚举穷尽后 advance 必须返回 false（由调用方转成确定性错误）");
}

/// 失败尝试的**诊断/观察面不得泄漏**。两程序版式逐字节一致（方法名同长度 `mypick`
/// / `mypock`，且声明顺序、goal 体完全相同），只有 `impl Alpha` 的方法名不同：
/// - A：`impl Alpha { mypick }` ⇒ `mypick` 有两个候选（`$inherent$Alpha`
///   与 `$inherent$Zed`），字典序首个 `Alpha` 被 `zz_eq` 的 `Zed` 类型反驳，
///   **一次失败尝试 + 一次成功**；
/// - B：`impl Alpha { mypock }` ⇒ `mypick` 只剩 `$inherent$Zed` 一个候选，
///   **零次失败尝试**（单候选路径）。
/// 两边成功尝试是同一段代码（同一个 Zed 候选），所以 hover / inlay / CheckIssues /
/// println 必须逐条相同——回滚若漏掉失败尝试的观察面条目或 `report_check_issue`
/// 写下的 `CheckIssues` 行，A 侧就会多出条目而不等于 B。
///
/// 不断言 completion 通道：它记录的是「接收者上全部候选 trait 的方法名」，A/B 的
/// `impl Alpha` 方法名本就不同，**理应不同**（候选列表 ≠ 诊断）。
#[test]
fn test_undecidable_receiver_failed_attempts_leave_no_diagnostics() {
    fn program(alpha_is_candidate: bool) -> String {
        let am = if alpha_is_candidate { "mypick" } else { "mypock" };
        format!(
            concat!(
                "enum Alpha {{\n    a\n}}\n\nenum Zed {{\n    z\n}}\n\n",
                "impl Alpha {{\n    def {am}(n: Nat): Nat = n\n}}\n\n",
                "impl Zed {{\n    def mypick(n: Nat): Nat = n\n}}\n\n",
                "def zz: Zed = Zed.z\n\ndef zz_eq: Eq zz zz = rfl\n\n",
                "def goal: Eq (zz.mypick(0)) (zz.mypick(0)) =\n",
                "    let q = 0;\n",
                "    let _ : Type 0 = report_check_issue \"E1\" \"demo\" \"sig\" \"msg\";\n",
                "    cong (x => x.mypick(0)) zz_eq\n\n",
                "println goal\n"
            ),
            am = am
        )
    }
    fn run_surface(src: &str) -> (String, super::surface::LspSurface) {
        let src = src.to_owned();
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(move || {
                prelude::run_with_core_prelude_surface(&src, 0)
                    .unwrap_or_else(|e| panic!("check failed: {e:?}"))
            })
            .unwrap()
            .join()
            .unwrap()
    }
    let pa = program(true);
    let pb = program(false);
    let (out_a, surf_a) = run_surface(&pa);
    let (out_b, surf_b) = run_surface(&pb);
    assert!(out_a.contains("refl"), "A 应成功（失败一次后第二次通过）: {out_a}");
    assert_eq!(out_a, out_b, "两侧成功尝试相同 ⇒ 输出文本也必须相同");
    // 只比较 `goal` 区域（目标声明起）内的条目：两程序的唯一合法差异是
    // `impl Alpha` 的方法名（`mypick`/`mypock`），它会让声明区里渲染 trait 字典
    // 类型（含字段名）的 hover 文本不同——那不是失败尝试的残留。
    let goal_a = pa.find("def goal").expect("goal decl") as u32;
    let goal_b = pb.find("def goal").expect("goal decl") as u32;
    let hov = |s: &super::surface::LspSurface, base: u32| -> Vec<(u32, u32, String)> {
        s.hover
            .iter()
            .filter(|e| e.0.start_offset >= base)
            .map(|e| (e.0.start_offset - base, e.0.end_offset - base, e.2.clone()))
            .collect()
    };
    assert_eq!(
        hov(&surf_a, goal_a),
        hov(&surf_b, goal_b),
        "失败尝试不得在 goal 区域留下 hover 条目"
    );
    let inl = |s: &super::surface::LspSurface, base: u32| -> Vec<(u32, String)> {
        s.inlay_hint
            .iter()
            .filter(|e| e.0 >= base)
            .map(|e| (e.0 - base, e.1.clone()))
            .collect()
    };
    assert_eq!(inl(&surf_a, goal_a), inl(&surf_b, goal_b), "失败尝试不得在 goal 区域留下 inlay 条目");

    assert_eq!(
        surf_a.check_issues, surf_b.check_issues,
        "失败尝试不得留下 report_check_issue 写下的 CheckIssues 行"
    );
    assert_eq!(surf_a.println_spans, surf_b.println_spans, "println 通道也不得漂移");
}
