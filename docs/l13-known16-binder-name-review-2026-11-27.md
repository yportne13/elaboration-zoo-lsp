# known-diff #16 复核（2026-11-27 R14）

> 结论：**它仍然只有 1 条**（-Full parity 的 640/641），已确认与 R1–R13 的所有改动无关。
> 修它需要动孪生的名字表 plumbing（不是一行改动）。本轮**不修**，只把它钉清楚。

## 1 复现

```
cargo test --release --features l13-twin --test l13_fast_parity
→ running 654 tests
→ 640 passed / 1 failed / 13 ignored

唯一失败：observation_tests::prelude_full_observation_tables_match_reference
  ref-only:  188..192 -> 612..616 "(n: Nat) → Nat"
  twin-only: 188..192 -> 612..616 "(n': Nat) → Nat"
```

## 2 与 R1–R13 的关系：无

| 检查 | 结果 |
|---|---|
| R3（改动前）跑同一套件 | 640 / 1 / 13 —— **与本轮逐位相同** |
| stash 掉全部 L13 改动后跑 | 同一用例以**同一形态**失败 |

⇒ 它是 [l07-l13-known-diff.md](l07-l13-known-diff.md) #16 登记的封印期漂移（2026-11-23↔24）。

## 3 为什么是 `n'`（机制）

两引擎渲染 decl 类型时都走 `pretty_tm(0, names, tm)`，但 **names 来源不同**：

| | 参考版 | 孪生 |
|---|---|---|
| 名字表来源 | `Cxt::names()` ← `Locals` 链（`Bind`/`Define`，每层一个名字） | `types_names_list(cxt.types)` ← `TCons` 链 |
| 结构 | 词法作用域链，**同名不会出现在同一层** | telescope，**同一层可能出现重复（如 `n` 与 `n`）** |
| pretty 的行为 | 直接用名字 | 遇到同名时 `fresh()` 加撇号 → `n'` |

`pretty::fresh()` 的规则是「候选名与已有 ns 冲突就追加 `'` 直到不冲突」。参考版的 `Locals`
天然不会有重复层名，孪生的 `TCons` 会。**这不是渲染逻辑差异，是名字表的形态差异**。

## 4 修法评估（未实施）

| 方案 | 改动面 | 风险 |
|---|---|---|
| A：孪生 `types_names_list` 去重（同名只保留最内层） | 1 个函数 | **低**，但可能改变其它 hover 条的显示（需全表互检） |
| B：孪生把 `Locals` 也维护成链（与参考版同构） | 新字段 + 全部 bind/define 点 | 中，动上下文表示 |
| C：不动 | 0 | `-Full` parity 持续 640/641；默认 gate（带 `--skip`）不受影响 |

**本轮选 C**：`gate_l13.ps1` 默认 parity 带 `--skip L13_namespace::`，不受影响；
而方案 A 会牵动全部 hover 条（不只是这一条），需要单独一轮全表互检才能验证。

## 5 附：R14 的完整 parity 读数（可作为后续基线）

| 项 | 值 |
|---|---|
| 编译用例 | 654 |
| passed | **640** |
| failed | 1（#16） |
| ignored | 13 |
| 用时 | 65.78s |
## 4.1 负向试验记录（本轮实跑，勿重复）

**假设**：孪生的 `types_names_list` 把 `source: false` 的合成 binder 也拼进了 `names`，
而参考版的 `Cxt::names()` 来自 `Locals`（只由 `bind`/`define` 扩展、不含合成 binder）；
多余的 `n` 触发 `pretty::fresh` 加撇号。

**做法**：`types_names_list` 改为只取 `tc.source == true` 的条目。

**结果**：**无效** —— `prelude_full_observation_tables_match_reference` 仍以**完全相同**的
差异失败（`(n: Nat) → Nat` vs `(n': Nat) → Nat`，同一对 span `188..192 -> 612..616`）。

⇒ 撇号不来自 `TCons` 的合成 binder。**该假设已排除**，改动已还原（只在函数里留负结果注释）。

下一步若继续查，应当从 `pretty_tm` 的 `fresh` 调用点反查：是哪一层 `Tm::Pi` 的 binder 名
与已累积 `names` 冲突 —— 注意参考版同一程序不冲突，说明**两侧给 pretty 的 names 列表长度不同**，
而不只是内容不同。
## 4.2 R20 的决定性探针（已定位根因，不是假设）

上一条的「下一步应当从 fresh 调用点反查」在本轮做到了：加了 L13_PROBE_16 环境变量探针，
在两侧 push 点打印**提交给 pretty 的实际输入**。

| 侧 | push 点 | 输入 | 输出串 |
|---|---|---|---|
| 参考版 | push_hover_decl（key=succ） | **decl 表缓存串 typ_pretty（非空）** | (n: Nat) → Nat |
| 孪生 | push_hover_cached → 回落 push_hover | **实时渲染**：lvl=1、names=["n"] | (n': Nat) → Nat |

孪生侧的 typ_pretty 实测为 **None**（final=false），因此永远走实时渲染。

### 为什么孪生的 typ_pretty 是 None

machine.rs:1142：`let (typ_pretty, typ_pretty_final) = if self.observe { … } else { (None, false) }`
—— prelude 装载段 observe=false（性能优化：那时渲染是纯死工作）。参考版无此优化，
elaboration.rs 无条件算 vtyp_pretty。

### 试过的修法与结果

**改动**：push_hover_cached 改为「只要 typ_pretty 非空就用」（与参考版 push_hover_decl 的
`!typ_pretty.is_empty()` 同口径）。

**结果**：**#16 仍红**（typ_pretty 是 None，条件再宽也取不到）。该改动保留——它本身是对的。

### 结论：只剩两条路，都超出 A 档

| 方案 | 内容 | 代价 |
|---|---|---|
| A1 | 孪生 prelude 段也渲染 typ_pretty | prelude 装载变慢，且与「prelude 表末即清」优化冲突 |
| A2 | 孪生实时渲染改用 decl 登记期的 decl/names 快照 | 每个 decl 条目存快照 = 新字段 + 全仓同步 |

### 方法论收获

前两次（R7 的「合成 binder」、R14 的「names 长度」）都是「提假设 → 试 → 失败」。
这次**先打输入再判断**，一次就把范围从「渲染逻辑」缩到「渲染时机」。
