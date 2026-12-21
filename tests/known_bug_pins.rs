// 已知 bug 行为钉子（pin tests）。
//
// 本文件钉的是 2026-09-30（HEAD 09c78e9 基线）**实测**到的当前行为，不是文档
// 转述；每条钉子注释里写明实测结果与翻转条件。选题对应：
//
//   钉 1  parser Bug 1（docs/l13-known-bugs-2026-08.md Bug 1 /
//         docs/test-catalog.md G12-11）——已于 2026-09-29 修复（p_raw 宏展开
//         尾换行处理），catalog 里"先加钉锁现状、修复后翻转"的锚点缺口由此
//         补上：正向钉"宏 body `}` 后的末条声明不丢"。test(parser): 系列提交。
//   钉 2  GADT tuple 穷尽检查（docs/l13-gadt-exhaustive-bug-report.md）。
//   钉 3  typeclass 实例 Nat 参数位宽冻结的 HDL004 兜底
//         （docs/l13-typeclass-instance-nat-param-bug.md 复现 B，
//         docs/test-catalog.md G15-2）。
//   钉 4  eq-unify 复杂依赖匹配失败（docs/l13-eq-unify-failure.md）。
//
// 钉子语义（对齐 docs/test-catalog.md G12-10 的先例）：锁住实测现状，防止
// "顺手修掉/无声漂移"；行为变化时先翻转断言、再改行为。

use std::sync::Mutex;

use elaboration_zoo_lsp::client::ClientLike;
use elaboration_zoo_lsp::{Backend, Engine};
use lsp_types::{Diagnostic, DiagnosticSeverity, MessageType, Url};

#[derive(Default)]
struct CapturingClient {
    diagnostics: Mutex<Vec<(Url, Vec<Diagnostic>, Option<i32>)>>,
}

impl ClientLike for CapturingClient {
    fn publish_diagnostics(&self, uri: Url, diagnostics: Vec<Diagnostic>, version: Option<i32>) {
        self.diagnostics.lock().unwrap().push((uri, diagnostics, version));
    }
    fn show_message(&self, _typ: MessageType, _message: String) {}
    fn log_message(&self, _typ: MessageType, _message: String) {}
}

/// 走真实 LSP 路径（Backend::process_file → 完整 prelude → elaborate），
/// 返回 (println INFORMATION 文本, 警告文本, 错误文本)。
fn analyze(src: &str, tag: &str) -> (Vec<String>, Vec<String>, Vec<String>) {
    let client = CapturingClient::default();
    let b = Backend::new(client);
    b.load_prelude();
    let uri = Url::parse(&format!("file:///{}.typort", tag)).unwrap();
    b.process_file(&uri, src, Some(1));
    let (mut infos, mut warns, mut errs) = (Vec::new(), Vec::new(), Vec::new());
    for (_, ds, _) in b.client.diagnostics.lock().unwrap().iter() {
        for d in ds {
            match d.severity {
                Some(DiagnosticSeverity::INFORMATION) => infos.push(d.message.clone()),
                Some(DiagnosticSeverity::WARNING) => warns.push(d.message.clone()),
                Some(DiagnosticSeverity::ERROR) | None => errs.push(d.message.clone()),
                _ => warns.push(format!("sev{:?}: {}", d.severity, d.message)),
            }
        }
    }
    (infos, warns, errs)
}

/// 走 Engine::L13a 的真实 LSP 路径（HDL004 pin 翻转用）：`Backend::new` 的
/// Reference 引擎在本环境会 stack overflow（0xc00000fd），跑不了；且这
/// 次 Nat 参数冻结修复只在 L13a 引擎里，Reference 仍是旧行为。返回
/// (println INFORMATION 文本, WARNING 文本, ERROR 文本)。
fn analyze_l13a(src: &str, tag: &str) -> (Vec<String>, Vec<String>, Vec<String>) {
    let client = CapturingClient::default();
    let b = Backend::new_with_engine(client, Engine::L13a);
    b.load_prelude();
    let uri = Url::parse(&format!("file:///{}_l13a.typort", tag)).unwrap();
    b.process_file(&uri, src, Some(1));
    let (mut infos, mut warns, mut errs) = (Vec::new(), Vec::new(), Vec::new());
    for (u, ds, _) in b.client.diagnostics.lock().unwrap().iter() {
        if u != &uri {
            continue;
        }
        for d in ds {
            match d.severity {
                Some(DiagnosticSeverity::INFORMATION) => infos.push(d.message.clone()),
                Some(DiagnosticSeverity::WARNING) => warns.push(d.message.clone()),
                Some(DiagnosticSeverity::ERROR) | None => errs.push(d.message.clone()),
                _ => warns.push(format!("sev{:?}: {}", d.severity, d.message)),
            }
        }
    }
    (infos, warns, errs)
}

// ============================================================
// 钉 1 —— parser Bug 1 翻转（宏 body `}` 后的末条声明不丢）
// ============================================================
//
// docs/l13-known-bugs-2026-08.md Bug 1（test-catalog G12-11）：宏匹配器以
// `}` 字面量结尾（calc / when / switch / module）时吃掉身后的 EndLine，
// 文件**最后一条**声明被静默丢弃（只留 Expect(EndLine)，LSP 表现为
// "最后一行不工作"；典型案例 examples/theorem_proving.typort 末尾的
// println(subst_eg_calc)，当时靠补一条 println 绕过）。
//
// 实测（2026-09-30，commit 09c78e9 基线）：Bug 已随 2026-09-29 的 p_raw
// 尾换行修复关闭（known-bugs 文末追记）——下面三种 `}` 结尾宏 body 后、
// 作为文件末条声明的 println **全部存活**（INFORMATION 出现）且零错误
// （修复前这里是 Expect(EndLine) 解析错误 + println 被丢）。
//
// 翻转条件：无——这是正向回归钉。若哪条宏 body 的末条声明重新被丢/
// 报 Expect(EndLine)，本钉会红，说明 Bug 1 症状回归。
//
// 注：calc 形态即 Bug 1 文档的原始复现形状（theorem_proving.typort 的
// `def ... = calc { ... }` 后紧跟末条 println）；examples/theorem_proving.typort
// 末尾保留的"补偿 println"是文件级回归验证，本钉是套件级锚点。

const CALC_BODY_LAST_DECL: &str = r#"
def half_add_calc(a: Nat, b: Nat): Eq (a + b) (b + a) =
    calc {
        a + b = b + a by add_comm(a, b)
    }
println("calc-last-survives")
"#;

#[test]
fn bug1_pin_calc_body_trailing_decl_survives() {
    let (infos, warns, errs) = analyze(CALC_BODY_LAST_DECL, "bug1_calc");
    assert!(
        errs.is_empty(),
        "Bug 1 回归？calc body 后的末条声明应零错误存活（修复前是 Expect(EndLine) + 声明被丢），errs: {:?}",
        errs
    );
    assert!(
        infos.iter().any(|m| m.trim() == "calc-last-survives"),
        "Bug 1 回归？calc body 的末条 println 被静默丢弃，infos: {:?}",
        infos
    );
    assert!(warns.is_empty(), "unexpected warnings: {:?}", warns);
}

// switch 形态：module 内 switch body 以 `}` 结尾，module 自身的 `}` 之后
// 紧跟末条 println。
#[test]
fn bug1_pin_switch_body_trailing_decl_survives() {
    let (infos, warns, errs) = analyze(
        r#"
module switchMod
    input sel = UInt[4]
    input a = UInt[4]
    output result = UInt[4]
{
    switch sel {
        is 0 { result := a }
        default { result := 0 }
    }
}
println("switch-last-survives")
"#,
        "bug1_switch",
    );
    assert!(
        errs.is_empty(),
        "Bug 1 回归？switch body 后的末条声明应零错误存活，errs: {:?}",
        errs
    );
    assert!(
        infos.iter().any(|m| m.trim() == "switch-last-survives"),
        "Bug 1 回归？switch/module body 后的末条 println 被静默丢弃，infos: {:?}",
        infos
    );
    assert!(warns.is_empty(), "unexpected warnings: {:?}", warns);
}

// when 形态：module（花括号体，examples/hdl/08-control-flow.typort 的
// whenExample 原样形状）内 when/otherwise body 以 `}` 结尾，末条 println
// 紧跟 module `}` 之后。
#[test]
fn bug1_pin_when_body_trailing_decl_survives() {
    let (infos, warns, errs) = analyze(
        r#"
module whenExample {
    input a = UInt[8]
    input b = UInt[8]
    input sel = Bool
    output out = UInt[8]
    when sel {
        out := a
    } otherwise {
        out := b
    }
}
println("when-last-survives")
"#,
        "bug1_when",
    );
    assert!(
        errs.is_empty(),
        "Bug 1 回归？when body 后的末条声明应零错误存活，errs: {:?}",
        errs
    );
    assert!(
        infos.iter().any(|m| m.trim() == "when-last-survives"),
        "Bug 1 回归？when/module body 后的末条 println 被静默丢弃，infos: {:?}",
        infos
    );
    assert!(warns.is_empty(), "unexpected warnings: {:?}", warns);
}

// ============================================================
// 钉 2 —— GADT tuple match 穷尽检查（docs/l13-gadt-exhaustive-bug-report.md）
// ============================================================
//
// 文档 bug：`match (l, x)`（l: Nat, x: Vec[Boolean] l）两臂 (zero,nil)/
// (succ,cons) 已被 GADT 约束证明完备，旧实现仍报 non-exhaustive
// （"match 不完整：缺少构造子 Tuple2.mk" 等——2026-11-24 前的写法是
// 第一个 head 的索引约束不传播到第二个 head，`filter_accessible_constrs`
// 看到的仍是未约束的 Vec[Boolean] l）。
//
// 实测（2026-09-30，commit 09c78e9 基线，LSP Backend 路径）：
//   1. 文档最小复现**已不复现**——零错误零警告，两臂求值正确
//      （test(nil) = true、test(cons(true, nil)) = false；
//      src/L13_namespace/legacy_tests.rs::test_pm_vec_bool_exhaustive 在
//      run_with_prelude 路径同样通过）。
//   2. 对照组证明检查器仍然活跃且 GADT 过滤生效：只留 (zero, nil) 一臂的
//      真·不完整 match 报 "match 不完整：模式位置 Tuple2.mk#1 缺少构造子
//      succ"——**只**缺 succ 侧（(zero, cons) 因 x: Vec[Boolean] zero 不可能
//      是 cons 而被正确过滤，不再像旧 bug 那样把不可达组合报成缺口）。
//
// 翻转条件：若文档 bug 复发（完备 match 重新报 non-exhaustive），测试 1 转红。
// 注意 println 的输出形态是 2026-09-30 的 pretty 形态（枚举限定名
// Boolean::true/false）；pretty 显示格式漂移时按显示锚点流程翻转文案，
// 不算 bug 回归。

#[test]
fn gadt_pin_tuple_match_doc_repro_is_exhaustive() {
    let (infos, warns, errs) = analyze(
        r#"
def test[l: Nat](x: Vec[Boolean] l): Boolean = match (l, x) {
    case (zero, nil) => true
    case (succ(m), cons(_, _)) => false
}
println(test(nil))
println(test(cons(true, nil)))
"#,
        "gadt_doc_repro",
    );
    assert!(
        errs.is_empty(),
        "GADT tuple 穷尽 bug 复发？文档最小复现 (zero,nil)/(succ,cons) 完备 match 被报错误，errs: {:?}",
        errs
    );
    assert!(warns.is_empty(), "unexpected warnings: {:?}", warns);
    assert_eq!(
        infos,
        vec!["Boolean::true".to_string(), "Boolean::false".to_string()],
        "两臂求值结果漂移（true 臂=zero/nil，false 臂=succ/cons），infos: {:?}",
        infos
    );
}

#[test]
fn gadt_pin_exhaustiveness_checker_still_active_control() {
    let (infos, _warns, errs) = analyze(
        r#"
def bad[l: Nat](x: Vec[Boolean] l): Boolean = match (l, x) {
    case (zero, nil) => true
}
println("never")
"#,
        "gadt_control",
    );
    assert!(
        errs.iter().any(|e| e.contains("match 不完整")),
        "穷尽检查器失效漂移？（zero, nil) 单臂 match 应报 match 不完整，errs: {:?}",
        errs
    );
    assert!(
        errs.iter().any(|e| e.contains("Tuple2.mk#1 缺少构造子 succ")),
        "缺口形态漂移？应只报第一 head 缺 succ（(zero, cons) 由 GADT 约束过滤、不得误报），errs: {:?}",
        errs
    );
    assert!(
        !infos.is_empty(),
        "解析恢复后 println 应存活（末条声明不丢，见钉 1），infos: {:?}",
        infos
    );
}

// ============================================================
// 钉 3 —— typeclass 实例 Nat 参数位宽冻结：已翻转（L13a 修复）
//          （docs/l13-typeclass-instance-nat-param-bug.md 复现 B / test-catalog G15-2）
// ============================================================
//
// 文档 bug：`impl[w: Nat] Foo[UInt[w]] for UInt[w]` 形状的实例（prelude 里
// 即 `impl[w: Nat] RegNext[UInt[w]] for UInt[w]`）在参数化 module 里被使用
// 时，实例的 Nat 参数 w 到达消费点仍是冻结的 elaboration 变量，width_range
// 数出 0/1 → **静默**生成无位宽（1 位）硬件。原有兜底 = HDL004 显式警告
// （hdl-check.typort ruleWidthGround + Rust native nat_is_ground）。
//
// 实测（2026-09-30，09c78e9 基线，LSP Backend 路径）：
//  - 参数化 module + regNext 且模块内存在至少一个 ground 位宽信号时，
//    HDL004 对 regNext 产物 d（以及同为非 ground 的端口 a/y）出现，
//    文案含 "width is not a ground number"。
//  - 门控（hdl-check.typort ruleWidthGround 注释）：**全模块无任何 ground
//    位宽**的纯参数化 module（文档 B1 原样）保持静默——该形态被当作
//    Phase-A 一次性树丢弃；因此本钉在 B1 形状上加一个 ground 位宽信号
//    把门打开。
//  - 对照：固定宽度 module + regNext 零警告（位宽正确路径不受扰）。
//
// 翻转条件：复现 B 根治（meta 解支持消费点参数化）后，此钉按任务口径
// 翻转为 "无 HDL004 且 reg 位宽正确"；端口类非 ground 宽度若届时仍按
// 门控规则报告，以实测为准缩小断言范围。
//
// 翻转记录（2026-12-21，docs/l13a-nat-param-freeze-verify.md）：
//  - L13a 的 Nat 参数冻结修复落地（trait meta 的 Solved 存创建处 open val +
//    (Lvl→spine 下标) 模板，出现点 AppPruning 的 spine 一次性 level 替换）。
//    原 source 追加 `println(moduleTreeVL(p4.create[8].tree))` 后，Engine::L13a
//    Backend 实测：errs 空；Verilog 为 `input wire [7:0] a,` /
//    `output wire [7:0] y` / `reg [7:0] d;` / `assign y = d;`（位宽不再退化）。
//  - HDL004 仍在：同一 source 的 `let fix = UInt[8]`（原为开旧 gate 而加）在
//    符号宽度树（Phase A）里也算 ground → gate 打开，对 a/y/d 三条都报 HDL004。
//    这是 gate 启发式对符号宽度树的残留误报：create[8] 出来的位宽已正确，
//    不再是「位宽真的冻结」。修 HDL004 判定另案，不在本 fix 声称范围。
//    按原注释「以实测为准缩小断言范围」：本钉不再断言 "无 HDL004"，改钉
//    reg/端口位宽正确 + errs 空。
//  - `Backend::new` 的默认 Reference 引擎在本环境对原 source stack overflow
//    （exit 0xc00000fd），且不含本修复；故翻转后的钉改走 Engine::L13a
//    （analyze_l13a 本地 helper，未改其它钉的 analyze）。
//  - 基线 L13a（d97c0df6）上原 source：`panic: lvl2ix: Lvl(0) out of range at Lvl(0)`。
//    函数名 `..._warns` 保留旧 pin 名以便追溯（断言已翻转）。

#[test]
fn hdl004_pin_frozen_width_in_param_module_warns() {
    let (infos, _warns, errs) = analyze_l13a(
        r#"
module p4[w: Nat]
    input a = UInt[w]
    output y = UInt[w]
{
    let fix = UInt[8]
    let d = regNext(a)
    y := d
}
println(moduleTreeVL(p4.create[8].tree))
"#,
        "hdl004_pin",
    );
    assert!(
        errs.is_empty(),
        "参数化 module + regNext 应能通过 elaboration（报错即另一形态的回归），errs: {:?}",
        errs
    );
    let tree = infos.join("\n");
    assert!(
        tree.contains("input wire [7:0] a,"),
        "p4.create[8] input port width must be 8: {tree}"
    );
    assert!(
        tree.contains("output wire [7:0] y"),
        "p4.create[8] output port width must be 8: {tree}"
    );
    assert!(
        tree.contains("reg [7:0] d;"),
        "p4.create[8] regNext register width must be 8 (not the frozen 1 bit): {tree}"
    );
    assert!(
        !tree.contains("  reg d;"),
        "regNext width was frozen to 1 bit again: {tree}"
    );
}

#[test]
fn hdl004_pin_fixed_width_control_stays_clean() {
    let (infos, warns, errs) = analyze(
        r#"
module fixedReg
    input a = UInt[8]
    output y = UInt[8]
{
    let d = regNext(a)
    y := d
}
"#,
        "hdl004_fixed_control",
    );
    assert!(errs.is_empty(), "errs: {:?}", errs);
    assert!(
        !warns.iter().any(|w| w.contains("HDL004")),
        "固定宽度 module 不应报 HDL004（位宽冻结是参数化实例特有），warns: {:?}",
        warns
    );
}

// ============================================================
// 钉 4 —— 复杂依赖匹配下 Eq 类型合一失败（docs/l13-eq-unify-failure.md）
// ============================================================
//
// 文档 bug：test_user_provided 场景（递归函数 g + 等式引理链 are/ale/aa +
// 乘法分配引理 dm + 目标定理 t）在 t 的 succ(m) 分支合一失败，错误为
// can't unify 且 expected/find 打印完全一致（expected 经 pattern_match 的
// ret_type quote+eval 循环已固化 Rigid，find 是带未解 meta 的新推导；
// 叠加 (Decl,_) 展开 quote+eval 不收敛与 lvl2ix 下溢）。
//
// 实测（2026-09-30，09c78e9 基线）：**已不复现**——
//  - src/L13_namespace/legacy_tests.rs::test_user_provided（run_with_prelude
//    路径）通过；
//  - 本钉用 LSP Backend 路径复跑同一场景：零错误，println("ok") 存活。
//    判断为被后续 elaborator 正确性修复顺带修掉（2026-09-29 7bade7e
//    "宇宙溢出/别名漏算 + occurs check" 一轮前后），文档三处根因链
//    （v_app(Decl) 不内联 / (Decl,_) 展开循环 / meta 状态不一致）至少
//    在该路径上不再成立。
//
// 因此按任务口径**不加 #[ignore]**，直接钉正向断言。翻转条件：若
// can't unify（expected/find 同文）重新出现，把本测试改回文档口径的
// #[ignore] 锚（"known bug：修复后去掉 #[ignore] 并断言编译通过"）。

#[test]
fn eq_unify_pin_doc_scenario_compiles_clean() {
    let (infos, warns, errs) = analyze(
        r#"
def g(n: Nat): Tuple2[Nat, Nat] =
    match n {
        case zero => (0, 0)
        case succ(m) => (double(g(m)._1), g(m)._2)
    }
def are(a: Nat, b: Nat, c: Nat, h: Eq a b): Eq (a + c) (b + c) =
    match c {
        case zero => h
        case succ(k) => cong_succ(are(a, b, k, h))
    }
def ale(a: Nat, b: Nat, c: Nat, h: Eq a b): Eq (c + a) (c + b) =
    let h1 = add_comm(c, a);
    let h2 = are(a, b, c, h);
    let h3 = symm(add_comm(c, b));
    trans(h1, trans(h2, h3))
def aa(a: Nat, b: Nat): Eq ((a + b) + (a + b)) ((a + a) + (b + b)) =
    let s1 = symm(add_assoc(a + b, a, b));
    let s2 = are((a + b) + a, a + (b + a), b, add_assoc(a, b, a));
    let s3 = are(a + (b + a), a + (a + b), b, ale(b + a, a + b, a, add_comm(b, a)));
    let s4 = are(a + (a + b), (a + a) + b, b, symm(add_assoc(a, a, b)));
    let s5 = add_assoc(a + a, b, b);
    trans(s1, trans(s2, trans(s3, trans(s4, s5))))
def dm(x: Nat, z: Nat): Eq(double(x)*z, double(x*z)) =
    match z {
        case zero => rfl
        case succ(n) =>
            let ih = dm(x, n);
            let h1 = ale(double(x)*n, double(x*n), double(x), ih);
            let h2 = symm(aa(x, x*n));
            trans(rfl, trans(h1, h2))
    }
def t(n: Nat): Eq(double(g(n)._1) * g(n)._2, double(g(n)._1 * g(n)._2)) =
    match n {
        case zero => rfl
        case succ(m) =>
            let ret: Eq(double(g(succ(m))._1) * g(succ(m))._2, double(g(succ(m))._1 * g(succ(m))._2)) =
                dm(g(succ(m))._1, g(succ(m))._2);
            ret
    }
println("ok")
"#,
        "eq_unify_doc_repro",
    );
    assert!(
        errs.is_empty(),
        "eq-unify bug 复发？文档场景（递归函数+等式引理+乘法分配，t 的 succ(m) 分支）\
         重新报 can't unify——按文件头注释把本测试翻回 #[ignore] 锚。errs: {:?}",
        errs
    );
    assert!(warns.is_empty(), "unexpected warnings: {:?}", warns);
    assert!(
        infos.iter().any(|m| m.trim() == "ok"),
        "末条 println(\"ok\") 应存活且求值，infos: {:?}",
        infos
    );
}
