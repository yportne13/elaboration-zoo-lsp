# L13a prelude 装载：从 0/35 到可用的关键修复（2026-12-04，Round 13）

## 本轮决定性进展

### 修复 1：继续型精化（Round 12）

L13 的 prelude 装载用 `Infer::failed_decls`（A2 继续型检查）：某条 decl 失败**不中断**
整份文件。而 L13a 的 `elab_decls` 是 `Err => return Err`，导致 `mul_succ_left` 失败后
`mul_comm` 及之后全部丢失，表现为 `name not in scope: mul_succ_left`。

已改为继续语义 + 失败时还原 `cxt` 快照。

### 修复 2：meta 水位回滚（本轮）

失败 decl 求解到一半的 **未解 meta** 会泄漏给后续 decl。实测表现为：

```
def f(x: Nat): Nat = succ x
  → Err(name not in scope: 'Equal'[Sum('Boolean'…); Sum('Boolean'…)])
```

即 prelude 里某条失败 decl 留下的 `Equal[Boolean]` 等式约束污染了后续所有检查。

已在失败分支加入 `infer.meta_snapshot()` / `meta_restore()`（O(1)，只回滚本次
decl 造成的覆写与追加）。

### 修复后的实测效果

```
def f(x: Nat): Nat = succ x                       → Ok
def g(x: Nat, y: Nat): Nat = x + y                → Ok
println (g (succ zero) (succ zero))               → Ok
```

`Nat` / `succ` / `+` / `println` 全部可用。**prelude 已真正装载成功**（此前所有
用户检查都因缺名而失败）。

## 当前 prelude 文件级统计（`--prelude`，共 35 个）

| 分类 | 数量 | 说明 |
|---|---|---|
| Ok | 1 | |
| redefine | 27 | **正常**：用 prelude 文件测 prelude 必然重复定义 |
| 其余 | 7 | 见下 |

7 个非重复定义的失败（真实待修）：

| 文件 | 错误 | 类别 |
|---|---|---|
| `string` | `cannot project field +` | 运算符投影 |
| `hdl-crossclock` | `name not in scope: newUIntRegNamed` | HDL 缺名级联 |
| `hdl-macros` | `name not in scope: createSignalExpr` | HDL 缺名级联 |
| `hdl-ops` | `can't unify UInt[[width]] == UInt[[width]]` | **两侧字面相同却不等** |
| `hdl-signals` | `name not in scope: createSignalExpr` | HDL 缺名级联 |
| `hdl-stream` | `can't unify Stream[[T]] == Stream[[T]]` | **两侧字面相同却不等** |
| `hdl-verilog` | `name not in scope: nat_to_dec` | HDL 缺名级联 |

## 下一步（优先级明确）

1. **`UInt[[width]] == UInt[[width]]` 与 `Stream[[T]] == Stream[[T]]`**：两侧渲染
   完全相同却判不等，说明 `Sum` 参数比较或 `Flex` 解链有缺陷。这是可独立定位的
   确定性 bug，价值高。
2. `cannot project field +`：`string.typort` 里的运算符解析。
3. HDL 缺名级联：排在 `hdl-ops` / `hdl-signals` 之后，多半由第 1 项连带。

## 注意

- 验收基准必须用**用户文件**，不能用 prelude 自身（必然 `redefine`）。
- `mul_succ_left` 仍是唯一失败的 prelude decl，但**已不影响其余部分可用性**。
---

## 2026-12-08 状态

- 「`mul_succ_left` 仍是唯一失败的 prelude decl」**已过期**：它现在通过了
  （移除休眠 `Call` + 同名调用短路，见 `a9410f00`）。
- 当前 `nat.typort` 的首个失败点前移到 `mul_distrib_left`（:141，第 19 条），
  其后 `mul_assoc` 级联。归因为**分支上下文 / 替换**，不是 case-tree 组合；
  证据与验收表见 `docs/l07-msl-degree-analysis-2026-12-04.md` §6.1j。
