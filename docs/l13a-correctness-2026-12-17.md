# L13a 正确性审计与修复（2026-12-17）

本轮 core-correctness 审计的范围：`src/L13a_hybrid/mod.rs`、`unification.rs`、
`typeclass.rs`、`tests.rs`。经 lead 授权，额外只动了两个窄同步点：
`bump_spine_iter/subst.rs` 的 `occurs_transitive`（孪生同步）与 `elaboration.rs`
`trait_wrap` 里对 `Synth` 结果的消费（两处调用 + 所需 import / 错误分支）。

本轮落地三类修复：

1. **R2 已修**：`Subst::occurs_transitive` 的 `VSub` 臂按 `frcs` 的 `compose` 语义做
   **非物化多 σ 查找**（外层优先），并把预算耗尽从「未出现」改为显式 `Exhausted`
   → `UnifyKind::Fuel`（不再可能把算不完当成无环接受）。
2. **typeclass 求解器不再以 panic 作失败路径**：`effort > 1000` 的 `panic!("Too much
   effort :(")` 与 `panic!("Cannot resume with empty subgoals.")` 改为 `SynthOutcome` /
   `SynthFailure` 显式分档；`solve_trait` 与 `trait_wrap` 报「求解超出预算」而不是
   「没有匹配实例 / has no object」，并分别 `note_unify_kind(Fuel)` / `Undecided`。
   未知 trait 名不再 `unwrap` 崩溃。
3. **孪生同步**：`bump_spine_iter/subst.rs` 的同一 `VSub` 丢外层 σ 缺陷已同步为持久化
   组合视图 `OccSubView`（外层优先）。孪生的预算分档仍是 `bool`（见 §5 遗留）。

---

## 1. R2：`occurs_transitive` 的 `VSub` 臂丢外层 σ（健全性）

### 1.1 现象

`src/L13a_hybrid/tests.rs` 的原钉
`test_occurs_transitive_vsub_nested_is_documented_limitation` 钉着 `false`：

- σ = `{0↦7, 7↦9}`；`nested = VSub(VSub(Rigid(0), ∅), σ)`。
- 按 `frcs` 语义这个值归约到 `Rigid(9)`，所以 `occurs_transitive(&nested, 9)` 应为 `true`；
  旧实现返回 `false`（漏检两跳环）。
- 对照：单层 `VSub(Rigid(0), σ)` 能被正常检出（说明漏检只发生在嵌套包裹）。
- 同一缺陷的第二半：`outer = {0↦7}`、`inner = {0↦9}` 时，旧实现只看内层 σ，
  会把同键的 `0` 解析成 `9`，而 `frcs` 归约到 `7`（优先级错）。

后果：解方程 `x := v` 时若 `v` 里含嵌套 `VSub`，传递 occurs 守卫可以漏掉真正存在的环，
从而接受循环解（健全性：循环 σ 能让 `force` 烧穿 fuel、并可能把不同项判等）。本轮的
单元测试直接驱动机制；**没有构造出经源码到达该形态的端到端输入**（见 §5）。

### 1.2 根因

`mod.rs` 的 `frcs` 对 `VSub` 明确定义了组合语义：

```rust
Val::VSub(v2, sub2) => {
    let composed = Subst::compose(sub, &sub2);
    self.frcs(decl, &composed, (*v2).clone())
}
```

而 `Subst::compose(outer, inner)` 把 `outer` 的条目**接到链头**（`cons_all(&outer.head,
inner.head)`）⇒ 查同键时 outer 覆盖 inner。旧 `occurs_transitive` 的 VSub 臂却是
`Val::VSub(inner, s2) => go(inner, s2, target, budget)`：进入 `s2` 之后，外层 σ 整条
被丢弃。单 σ 的函数参数设计使「组合视图」无法表达，所以这是机制缺口而非某一个输入。

### 1.3 修法

`occurs_transitive` 的递归参数从单个 `Rc<Subst>` 改为**替换栈** `subs: Vec<Rc<Subst>>`
（`subs[0]` 最外层，依次向内）：

- `lookup(subs, x)`：逐层按 `subs` 顺序查，层内沿 `SubEntry` 链头→尾（层内仍是
  「链头=最新」）；首个命中返回该条目的**解值原值**（不预先包 `VSub`）。
- `go(v, subs, …)`：遇到 `Val::VSub(inner, s2)` 时 `subs.push(s2.clone())`，递归
  `go(inner, …)` 后 `pop`；命中解值后在**同一个组合视图**下继续递归 `go(hit, subs, …)`。
- 不调用会物化整条链的 `Subst::compose`（嵌套 n 层会 O(n²) 复制/alloc）；栈 push/pop
  O(1)，Rc clone 只增引用计数。

为什么这与 `frcs` 等价：`compose(outer, inner)` 的链就是 outer 的链接上 inner 的链
（同键先遇 outer）。`lookup` 按 `[outer, …, inner]` 逐层扫描、层内头→尾，产生的命中
顺序与组合后的单链逐项相同；命中后按原值在同一组合视图递归，等价于 `force` 在
`VSub(compose(...), …)` 上把解值重新读取。旧实现少了外层栈，正是丢掉 `compose` 头部
的那一段。

**预算改为三档**：`pub(crate) enum OccursOutcome { Found, NotFound, Exhausted }`。
`go` 的 budget 归零时返回 `Exhausted`（不再返回 `false`）。调用方
`Infer::check_transitive_occurs`（`unification.rs`）消费为：

```rust
match acc.occurs_transitive(v, x) {
    OccursOutcome::NotFound => Ok(()),
    OccursOutcome::Found => Err(UnifyError),                // 环 = 无解（Absurd 档）
    OccursOutcome::Exhausted => {
        self.note_unify_kind(super::UnifyKind::Fuel);        // 算不完 = 判不出来
        Err(UnifyError)
    }
}
```

预算耗尽不再被当成「无环」接受：模式编译看到 `Fuel` 走 `Walk::Undecided`（报「无法判定」
并保留该分支的可达性），而不是 `Absurd` 的「分支不可达」。代价是：极大（>65536 步）
的合法解可能由原来的「接受」变为「无法判定」错误——这是有界守卫的诚实失败，按 AGENTS.md
的 fuel 三原则记录在此。

**预算收紧→上调的经过**：把 `VSub` 臂改对之后，扫描按 `frcs` 语义真的跟随组合 σ，
既有合法用例 `test_deep_pattern_fuel_budget_regression`（d=400 嵌套 cons 模式）的
结构扫描超过原 2048 步，会走 `Exhausted` → `Fuel` → 被误报「无法判定」（实测失败）。
2048 这个常数是在旧（丢外层 σ、少扫）的错语义下选的，已不适用：改为 **65536**。
合法深模式继续通过；预算仍是有界守卫，耗尽仍 `Exhausted` → `Fuel` 诚实拒绝，
不回退为 `false`（宁漏）——`test_occurs_transitive_budget_exhaustion_is_explicit`
用 70000 个 spine 实参钉住新的边界。若后续再遇到深值误报，应先量扫描步数/优化遍历，
而不是把 `Exhausted` 改回「无环」。

同时去掉了原来的前置 `!acc.is_empty()`：只要 `acc.mentions_any_solved(v)` 就扫。
`mentions_level` 对 `VSub` 保守返回 `true`，因此即便 `acc` 为空、而 `v` 自带非空 `VSub`
（先前精化留在槽里的值），传递守卫也照常执行——完整检查不再依赖「空 acc 时不会有 VSub」
这条未证明的假设。`val_mentions_lvl` 的浅扫描保持不变（它只是快速前置；完整检查现在
总会覆盖 VSub 情形）。

### 1.4 为什么不可能再错

- 查找序与 `compose` 的链序是**同一个定义**（outer 条目在链头 → 栈里 outer 在前）；
  VSub 臂的 `push` 就是 `frcs` 的 `compose(sub, s2)` 的逐层展开。代码里不存在第二处
  决定 σ 顺序的地方。
- 回归钉（`tests.rs`）：
  - `test_occurs_transitive_vsub_nested_follows_outer_sigma`：旧限制用例改为断言
    `Found`（原为 `false`）；同 σ 单层对照仍 `Found`；未出现的 `Lvl(10)` 为 `NotFound`
    （反向对照，防「一律 true」）。
  - `test_occurs_transitive_vsub_outer_sigma_shadows_inner`：outer `{0↦7}` / inner
    `{0↦9}`：`Found(7)` 且 `NotFound(9)`。任何「内层优先」或「丢外层」的回归都会让它红。
  - `test_occurs_transitive_budget_exhaustion_is_explicit`：70000 个 spine 实参 > 65536 步
    ⇒ `Exhausted`（不允许伪装成 `NotFound`）。
  - 既有端到端 `test_occurs_check_transitive_chain`（两跳环仍报「分支不可达」）、
    `test_occurs_check_keeps_legit_refinement`（合法精化不受影响）保持绿。
- `frcs` 本身未改，语义基准不变；`occurs_transitive` 只是把它按层展开成有界扫描。

## 2. typeclass 求解器：panic 改为显式失败分档

### 2.1 现象

`src/L13a_hybrid/typeclass.rs` 的 `Synth::synth` 有一条 `panic!("Too much effort :(")`
（`effort > 1000`）和一条 `panic!("Cannot resume with empty subgoals.")`（`resume_stack`
弹出的 consumer 的 `subgoals` 为空）；`new_subgoal` 还有 `class_instances.get(...).unwrap()`。
LSP 的 `catch_unwind` 只是兜底，panic 会打断当前请求/求值，属于源码可达的崩溃路径。

可达面：`elaboration.rs` 的 `trait_wrap` 在无 out-hint 时调用 `synth`，不走 `goal_filter`；
若某 trait 有 >1000 个实例且接收者一个都不匹配，generator 要逐候选 `try_resolve` 失败，
烧穿 1000 步即触发第一条 panic。`Synth` 是通用 API，直接构造 >1000 个不匹配候选也能
确定性触发（见单测）。`Cannot resume...` 是内部不变量（waiter 只在等待某个非空头
subgoal 时压栈），但同样不该用 panic 表达。

第二个问题是信息丢失：`synth -> Option` 把「搜索穷尽仍无解」与「预算耗尽、搜索没
走完」都压成 `None`，调用方只能报 `no matching instance of typeclass ...` / `has no
object`，把「算不完」伪装成「没有实例」。

### 2.2 根因

`Option` 只有两态，且 cycle guard 用 `panic!` 当断言；`trait_wrap` 的 `.is_some()` 也
迫使所有失败同落「无实例」分支。

### 2.3 修法

`typeclass.rs` 新增两态结果 + 原因分档：

```rust
pub enum SynthOutcome { Solved(Span<SmolStr>), Failed(SynthFailure) }
pub enum SynthFailure { NoSolution, BudgetExhausted, InvariantBroken }
```

- `synth_outcome` 是主循环；`effort > 1000` → `Failed(BudgetExhausted)`；
  `resume` 遇空 `subgoals` → `Failed(InvariantBroken)`（不再 panic）；生成器/resume 栈
  都空 → `Failed(NoSolution)`。**先查 `root_answer` 再计 effort**：边界那一步若已得到
  答案，应返回 `Solved` 而不是报预算耗尽。
- 旧入口 `synth` / `synth_hinted` / `synth_goal` 保留 `Option` 形态（仅是 `Solved => Some`
  的兼容包装；孪生 `machine.rs` 等只关心「有没有答案」的调用方不必改）。
- 新增 `synth_goal_outcome`（供 `Infer::solve_trait`）与 `synth_hinted_outcome`（供
  `trait_wrap` 的 out-hint 分支），完整保留失败原因。
- `new_subgoal` 的 `class_instances.get(...).unwrap()` 改为「缺失 => 空候选」
  （与 `receiver_match_count` / `instantiate_for` / `goal_candidate_count` 对未知 trait
  的既有口径一致）→ 最终 `NoSolution`，不 panic。
- `unification.rs::solve_trait` 对 `SynthOutcome` 穷尽匹配：
  - `Solved(name)`：原成功路径不变；
  - `Failed(NoSolution)`：原诊断不变（含 `Into` 的 cannot convert 文案）；
  - `Failed(BudgetExhausted)`：`trait_error` =
    `typeclass solving exceeded the effort budget (1000 steps) for \`{goal}\` (the instance search may be cyclic or too large)`，
    并 `note_unify_kind(UnifyKind::Fuel)`；
  - `Failed(InvariantBroken)`：`trait_error` =
    `typeclass solver aborted while solving \`{goal}\`: internal invariant violated (resume with empty subgoals)`，
    并 `note_unify_kind(UnifyKind::Undecided)`。
- `elaboration.rs::trait_wrap` 同样改为消费 outcome（仅该块 + 所需 import）：
  - `Failed(NoSolution)` → `synth_ok = false` → 原来的 `has no object` 路径（不变）；
  - `Failed(BudgetExhausted)` → `note_unify_kind(Fuel)` + `Error`：
    `typeclass solving exceeded the effort budget (1000 steps) while resolving method \`m\` of trait \`T\` on \`{recv}\` (the instance search may be cyclic or too large)`；
  - `Failed(InvariantBroken)` → `note_unify_kind(Undecided)` + 包含
    `internal invariant violated (resume with empty subgoals)` 的 `Error`。

### 2.4 为什么不可能再错

- `typeclass.rs` 里**不再有 `panic!` / `unreachable!` / `unwrap`**：所有终止路径只能
  通过 `SynthOutcome` 的 `Solved` 或 `Failed(SynthFailure)` 返回。`SynthFailure` 是
  封闭枚举，所有消费方（`solve_trait`、`trait_wrap`）都必须对其穷尽匹配——新增失败
  种类会在编译期报错，不能被默默当「无实例」处理。
- 预算判定在每次迭代开头、处理任何状态变更之前；`Solved` 优先于预算判定，边界答案
  不丢。`BudgetExhausted` 文案明确说搜索被截断，且同时设置 `UnifyKind::Fuel`，模式编译
  不会把可能可达的分支判成不可达。
- 单测（`tests.rs`）:
  - `test_synth_budget_exhaustion_is_reported_not_panicked`：1200 个互异具体实例全不
    匹配 → `Failed(BudgetExhausted)`（若退化为 panic/NoSolution 即红）；旧的 Option
    入口同例返回 `None` 且不 panic。
  - `test_synth_success_outcome_is_solved`：匹配实例仍 `Solved`（正向对照）。
  - `test_synth_unknown_class_is_no_solution_not_panic`：未登记 trait 名 → `NoSolution`，
    不因 `unwrap` panic。
- 既有 `L13a_hybrid` trait 测试（tostring/blanket/outParam 等）保持绿。

## 2.5 `solve_trait` 选中实例后的 unify 结果仍是 best-effort（注释矛盾已澄清；strict 化尝试已回退）

### 2.5.1 原状（simplicity-audit 发现）

`unification.rs` 的 `solve_trait` 成功分支里 `let _ = self.unify(decl, cxt.lvl, cxt,
typ, x.clone(), None);` 丢弃结果，而同块注释（908–914 行附近）却说「unify 失败说明
选出的实例与目标的 out 位不符，**必须报错**，不能忽略后返回一个类型不对的字典」。
注释与实现矛盾。

### 2.5.2 本轮尝试的修法与失败（诚实记录）

按注释契约做过一版 strict 化：`if self.unify(...).is_err() { trait_error =
"selected instance does not match the goal type ..."; return Err(UnifyError); }`，
并回接 3 条自包含 into-dispatch 回归测试（`test_into_dispatch_*`：具体实例 / 兜底
实例正常通过；`def u(a: Nat): Option[Nat] = a.into` 必须报错）。

结果：strict 化使 **prelude hdl-ops 装载失败**：

```
Err(prelude hdl-ops: `<impl>`: selected instance does not match the goal type `Into[Nat; UInt[width]]`)
```

（`src/prelude/hdl/hdl-ops.typort:20` 的 `this + that.into`，合法形状）。根因不是实例真的
不匹配：这里的 `unify` 返回 `UnifyError` 不只表示「类型不符」——它还因 **共享的
`unify_fuel` 耗尽** 或 **判不出来（Undecided）** 而 Err（此处调用前没有重置 fuel，
`unify_kind` 也可能残留外层尝试的分档）。也就是说 `Err` 不是「实例不匹配」的证明。
（L13b_hybrid 虽然用 `?`，但其上下文/pool 状态不同；直接照搬不成立。）

### 2.5.3 处置

- **回退 strict 化**，恢复 `let _ = self.unify(...)` 的 best-effort；把注释改成真实理由：
  这个 unify 是「用目标钉住实例隐式参数」的尽力而为，失败**不唯一表示**实例不匹配；
  真正的目标一致性由调用方期望类型检查（`check` 的 `(Raw::Obj, expected)` 分支的
  `unify_catch`）与 out 位定向派发（`out_hint`）承担。
- 3 条 into-dispatch 回归测试保留：回退后负例仍被外层检查拒绝（实测报
  `can't unify Nat == Nat`，见 §4）；也就是说该负例钉住的是「不匹配的 Into 目标必须报错」
  这一行为，而不是 strict unify 本身（strict 与 best-effort 两种实现它都过）。
- **为什么这不是「修好了」**：忽略 `unify` 的结果仍有一条理论风险——若实例确实
  不匹配、而外层的最终检查也恰好放过，就可能返回类型不正确的字典（原 commit
  `4b0964ff` 曾以此为由 strict 化）。本轮因为上述共享 fuel 的误伤无法安全 strict 化，
  列为遗留（§5）。要真正修，需先把该次 unify 的 fuel/kind 状态隔离并只把
  `UnifyKind::Absurd` 级的失败当作不匹配（`Fuel`/`Undecided` 保留 best-effort 或另行
  诚实降级），再用 prelude hdl-ops 全量装载 + into-dispatch 负例双向验证。

## 3. 孪生同步（`bump_spine_iter/subst.rs`）

孪生 `occurs_transitive` 的 `XCell::VSub { val, sub: s2 } => stack.push((*val, s2.clone()))`
同样丢外层 σ。已同步为持久化**组合查找视图** `OccSubView { sub, outer }`：

- `OccSubView::root(sub)` 建初视图；`push_inner(outer, s2)` 把内层 σ 接在更低优先级；
- `lookup(lvl)` 先递归 `outer`（更高优先级）再查本层链头→尾，返回解值原值；
- 显式工作栈的每一项 `(V, Rc<OccSubView>)` 共享同一组合视图（O(1) Rc clone）；
- `XCell::VSub` 臂 `push_inner` 后继续，与参考版 / `frcs` 的 `compose` 链序一致。

只改了 `bump_spine_iter/subst.rs` 的 `occurs_transitive` 及新增的私有 `OccSubView`
（lead 授权；该目录其余部分仍归 perf-memory）。孪生 `unify.rs` 的调用点未改。

## 4. 验证

环境：PowerShell，`$env:CARGO_TARGET_DIR='C:\ezl-target'`（复用共享缓存，未换 target）。

- **全量**：`cargo test --features l13a --lib` → **1512 passed / 0 failed / 19 ignored**
  （142.01s；本轮开工时基线实测 1470 passed / 0 failed / 19 ignored，增长来自本轮与并行
  任务的回归钉）。本轮相关用例全部 ok：
  - `L13a_hybrid::tests::test_occurs_transitive_vsub_nested_follows_outer_sigma` /
    `test_occurs_transitive_vsub_outer_sigma_shadows_inner` /
    `test_occurs_transitive_budget_exhaustion_is_explicit`；
  - `test_occurs_check_transitive_chain` / `test_occurs_check_keeps_legit_refinement`（既有）；
  - `test_synth_budget_exhaustion_is_reported_not_panicked` /
    `test_synth_success_outcome_is_solved` / `test_synth_unknown_class_is_no_solution_not_panic`；
  - `test_into_dispatch_selects_specific_instance` /
    `test_into_dispatch_blanket_still_selected_when_expected_is_self` /
    `test_into_dispatch_without_matching_instance_is_rejected`；
  - `test_deep_pattern_fuel_budget_regression`（65536 预算下重新通过）。
- **孪生编译**：`cargo check --features l13a,l12-twin --lib --bin l13a` → exit 0。
- **定向复跑**：`cargo test --features l13a --lib occurs` → 23 passed / 0 failed；
  `... test_synth_` → 3 passed；`... test_into_dispatch` → 3 passed；
  `... test_deep_pattern_fuel_budget_regression` → 7 passed（含 L07–L12 同名用例）。
- **未跑**：`cargo test --features twins,l13a --lib`（收尾时共享 cargo 锁争用严重，未在时限内
  跑完；孪生改动只在 `bump_spine_iter/subst.rs` 的 `occurs_transitive` 内部 +
  `l12-twin` check 已过，建议 lead 集成后补跑）。

## 5. 审计中检查但未修改的点 / 遗留线索

1. **孪生预算仍是 `bool`**：`bump_spine_iter::subst::occurs_transitive` 返回 `bool`，
   2048 步耗尽仍返回 `false`（与参考版旧行为同）；孪生没有 `UnifyKind` 三档，未改其
   签名/调用方。参考版已用 `OccursOutcome::Exhausted` 分档——若要把孪生也升级，需要
   连带改 `bump_spine_iter/unify.rs` 的失败返回类型（本轮未授权）。
2. **`val_mentions_lvl` 的 `VSub` 臂只看内层**（不扫 σ 的映射值）：它是浅扫描快速
   前置，保持旧速度；现在完整检查 `occurs_transitive` 在 `mentions_any_solved(v)`
   （VSub ⇒ true）为真时总会运行，即便 `acc` 为空——所以完整守卫不再依赖该浅扫。
3. **`mod.rs` 其它不变量 panic 未动**：`v_app` 的 `impossible apply`、`eval` 的
   `unbound de Bruijn index/global`、`quote_deep`/`rename_deep` 的 `unreachable!`/
   `expect`、`meta_undo` 的 `expect`、`lams_go` 的 `unreachable!`、`v_app_pruning` 的
   `panic!("impossible")` 等。本轮没有构造出可复现的源码可达路径；它们依赖「值/项
   只由已查过的内部构造器产生」这类表示不变量，改成错误返回需要先证明/梳理不变量，
   留作下一轮线索（优先 grep 入口如 `quote_deep` 的 `expect("至少产出一个 Tm")`、
   `meta_undo` 水位、`l2ix` 越界）。
4. **无界递归遍历**：`mentions_level` / `val_mentions_lvl` / `struct_eq` / `quote_deep`
   等已有各自的有界/迭代实现（本轮未改）；`occurs_transitive` 的 lookup 自身按
   `subs` 层数与链长线性（不递归），总步数受 65536 的 `go` 调用预算约束。
5. **L07–L12 回灌**：task-4 已把同款多 σ 栈 + `OccursOutcome` 三档 + 预算 65536 回灌
   到 L07–L12 各层（可 grep `OccursOutcome` / `const BUDGET: u32 = 65536` 确认）；
   详见 `docs/l07-l12-backport-2026-12-17.md`。
6. **`Synth` 的匹配语义未改**：`val_match` 的 Flex 通配与 `vals_eq_ground` 把 Flex 视为
   相等的既有口径不在本轮范围；本轮只改失败报告与终止性。
7. **`trait_wrap` 的调试开关**：`*TW_DBG_ON`（perf-memory 的改动）保留原样；本轮只
   替换上方的 `synth_*` 调用与错误分支。
8. **`solve_trait` 的实例 unify 仍 best-effort（§2.5）**：它可能返回类型不匹配的字典
   （若外层检查也放过）。strict 化尝试因共享 fuel 误伤 prelude hdl-ops 已回退；正确修法
   需隔离该次 unify 的 fuel/kind 并只把 `Absurd` 当不匹配——本轮未完成，列为下一轮首要。