# Q 队 · L13 参考版 quote 的 `pending` 实参修复

任务：`task-7`（清掉 HEAD 唯一红测试 `L13_namespace::legacy_tests::test_stuck_match_application_does_not_panic`）。
写作用域：`src/L13_namespace/mod.rs`、`tests/l13_quote_pending.rs`、本文件。未触碰其它 `src/**`、`Cargo.toml`；未跑 release、未 `cargo clean`。

## 1. 结论

- 根因与 E 队/lead 核实一致：commit `02dbbce9`（2026-11-30，R28）给 `Val::Match` 加了 `pending`（卡住期累积的应用实参），
  但 **L13 参考版 quote 的 Match 臂没同步**——它整臂不读 `pending`，只留了一个 `debug_assert!(pending.is_empty())`。
  debug 构建在 `src/L13_namespace/mod.rs:4595` 直接 panic；release 构建 assert 被编掉，quote **静默丢弃实参**。
- 修复：把 `pending` 按应用序 fold 成 `Tm::App` 链（与 `src/L13a_hybrid/mod.rs` 的 Match 臂同构），删掉那条 assert。
- 实测：HEAD 唯一红测试转绿，`cargo test --lib` = **1280 passed / 0 failed / 13 ignored**（= 原 1279 passed + 1 failed），
  `cargo test --features l13a --lib` = **1321 passed / 0 failed / 13 ignored**，新增 `tests/l13_quote_pending.rs` = **4 passed**。

## 2. 改动点

### 2.1 `src/L13_namespace/mod.rs`（quote_inner 的 `Val::Match` 臂，现 4591–4641 行）

- 删除 `debug_assert!(pending.is_empty(), "quote of a stuck match with pending args");`。
- 分支体重建逻辑**一字未改**（原 `simpl_decl` + 每分支 `eval` 后 `quote_inner`，语义不变）。
- 在 `Tm::Match(..)` 之后补：

```rust
let mut quoted: Rc<Tm> =
    Tm::Match(self.quote_inner(decl, l, val, nat_dec), tm_cases).into();
for (u, i) in pending.iter() {
    quoted = Tm::App(quoted, self.quote_inner(decl, l, u, nat_dec), *i).into();
}
quoted
```

- 注释里写清了两件事：pending 是 `v_app` 在卡住期的**实参值**（自由层级属调用方，故在入口 `l` 下 quote 正确）；
  以及 quote → eval 的往返由 `force` 的 `Frame::ApplyAfter → v_app(Val::Match)` 复原（见 §3）。

### 2.2 `tests/l13_quote_pending.rs`（新增，4 条）

1. `stuck_match_application_prints_its_pending_arg`：原回归输入，断言输出含 `match`，并把 `})` 之后的应用尾
   精确断言为 `["1"]`（旧断言只查 `contains("match")`；而 `contains("1")` 也会被 pretty 的分支注记 `succ(1)` 误命中，故用应用尾）。
2. `stuck_match_application_with_variable_arg_quotes_without_dangling_level`：known-diff #19 形态 `(pick m) j`，应用尾必须为 `["j"]`。
3. `chained_pending_args_are_all_quoted`：`((pick m) 7) 9`，应用尾必须为 `["7", "9"]`（**应用序**）。
4. `pending_fold_does_not_disturb_normal_evaluation`：`(pick zero) 5` → 输出 `5`（pending 为空 + 分支选中的普通路径不变）。

所有引擎调用都在 64MB 栈线程里包 `catch_unwind`（panic 变成失败断言，而不是测试进程中止）。

## 3. 为什么健全（不是"让这个输入不报警了"）

1. **pending 的语义**：卡住的 match 被应用时，`v_app` 把实参 push 进 `pending`（`mod.rs:3696-3699`），
   等 scrutinee 归约成构造子、分支选中后，再在**值层**把 pending 逐个应用。quote 是它的反函数：
   `Tm::App` 折叠后的项再 `eval` 时，`force` 的 `Frame::ApplyAfter` 对卡住的 `Val::Match` 调 `v_app`，
   又把实参 push 回 pending（`mod.rs:4267-4278`）。所以 `quote → eval` 是恒等的。
2. **层级正确**：实参是**调用方上下文**里的值（自由 rigid 属于应用发生处的层级），quote 在入口的 `l` 下重建它；
   绝不能 quote 进分支体——分支体的 env 多了 binder，`lvl2ix` 会越界或错位，这正是 known-diff #19 的根因。
   实参在 `Tm::App` 里位于 `Tm::Match` **之外**，天然不受分支 binder 影响。
3. **健全性后果**：quote 同时是 unify/结构相等的回读入口。丢 pending 会让 `(match y {..}) 1` 与
   `(match y {..}) 2`（甚至未应用的 `match y {..}`）quote 成同一个项，从而被判"相等"——
   那不是显示问题，是转换/证明可以悄悄错。修复后两侧都必须带上实参，比较才可能区分它们。
4. **显示口径**：`nat_dec` 与其它递归 quote 一致地传下去（`quote_dec` 只用于 nf/pretty；unify 走 `quote`，`nat_dec=false`，形态不变）。

## 4. 为什么不放宽 assert

那条 assert 的前提本身就是错的：`pending` 是 `v_app` 合法产生的状态，不是错误条件——quote 的职责是**把它反演出来**。
放宽（例如 `let _ = pending;`、或删掉判断继续用旧行为）等于把"quote 丢实参"定义成语义：

- release 构建下本来就是这么坏的（assert 编掉 → 静默丢参），assert 是当时唯一的探测器；删掉它而不实现折叠 = 永久失去探测器；
- 因为 quote 是 unify 的回读入口，丢参会让不同值比较相等（§3.3），属于健全性缺陷而不是纯显示瑕疵；
- 现在删掉 assert 不是"放宽"而是"被更强的事实取代"：该臂对每个 pending 实参都产出一个 `Tm::App` 节点，
  "pending 非空"不再是非法的，而"quote 后实参消失"才有回归测试钉住（§2.2 的 1–3）。

## 5. 验证（本机实测，Windows，debug/test profile）

| 命令 | 修复前 | 修复后 |
| --- | --- | --- |
| `cargo test --lib L13_namespace::legacy_tests::test_stuck_match_application_does_not_panic` | `1 failed`（panic @ `mod.rs:4595`） | **1 passed / 0 failed**（exit 0） |
| `cargo test --lib` | 1279 passed / **1 failed** / 13 ignored | **1280 passed / 0 failed / 13 ignored**（74.26s） |
| `cargo test --features l13a --lib` | ——（含在上一行口径） | **1321 passed / 0 failed / 13 ignored**（75.47s） |
| `cargo test --test l13_quote_pending` | ——（文件新增） | **4 passed / 0 failed**（exit 0） |

输出实证（`--nocapture` 打出来的真实 pretty 结果）：

```text
# (match x { case zero => y => y  case succ(n) => y => y }) 1
x => (match x {
  zero(0) => ...
  succ(1)(n) => ...
}) 1

# (pick m) j   —— known-diff #19 形态
m => j => (match m { ... }) j

# ((pick m) 7) 9
m => (match m { ... }) 7 9

# (pick zero) 5  —— 非卡住路径
5
```

修复前 debug 构建第一条是 panic；release 构建下第一条会打印成 `x => (match x { ... })`（`1` 消失）——本次修复正是让两者一致且正确。

## 6. 剩余风险 / 同类未修点（超出本任务写作用域，建议另开任务）

1. **`rename` 路径同样不读 `pending`**：`src/L13_namespace/unification.rs:701` 的 `Val::Match` 臂绑定 `pending` 却从不使用
   （编译器警告 `unused variable: pending` @ `unification.rs:701:41` 就是证据）。它是另一处 Val→Tm 重建，任何经过 rename
   的值都会丢实参。
   实测暴露方式（这组输入在本文件中**没有**被收进测试，因为失败原因与本任务无关）：

   ```typort
   enum Nat { zero  succ(x: Nat) }
   enum Eq[A](x: A, y: A) { refl(a: A) -> Eq a a }
   def rfl[A][a: A]: Eq a a = refl a
   def pick(n: Nat): Nat -> Nat =
       match n { case zero => k => k  case succ(k) => k => succ k }
   # 连"显然成立"的正控都失败：
   def good(y: Nat): Eq ((pick y) 1) ((pick y) 1) = rfl
   ```

   报 `can't unify`：expected 侧是 `Eq[Nat](((match y {..}) 1), ((match y {..}) 1))`（pending **保留**，说明本任务的 quote 修复生效），
   find 侧却是 `Eq[Nat]((match y {..}), (match y {..}))`（pending **丢失**）——丢在 `rfl` 的隐式参数/类型实例化路径。
   因此本任务**没有**提交 unify 健全性钉：它现在会因为无关的 rename 缺口而红。等 rename 修好后，
   应补一条 `def bad(y: Nat): Eq ((pick y) 1) ((pick y) 2) = rfl` 必须报 unify 错的钉（撤销条件：rename 臂消费 pending）。
2. **分支体 quote 口径与 L13a 的差异**：L13 仍用**真实** `decl` 表 quote 分支体，L13a 用 `declb`（简化表）。
   这是既有差异，本任务按约束未动（只加 pending 折叠，不改分支体语义）。
3. **性能**：本臂只多 O(|pending|) 次 quote，且 `pending` 为空时循环零次（prelude/常见路径不变）。未做 bench（本任务只跑 §5 四条命令）。

## 7. 约束遵守

- 只改了 `src/L13_namespace/mod.rs` + 新增 `tests/l13_quote_pending.rs` + 本文件；`git status` 里另外两项（`src/L13a_hybrid/elaboration.rs`、`tests/team_lead_probe.rs`）是 lead 的并行改动，未触碰。
- 未改 `Cargo.toml`，未 `cargo clean`，未跑 release 构建；全量测试只跑 §5 的两条 `--lib`。
- 任务板：`task-7` claim → 完成后 complete。
