# L13 账本 line_keep 的结构上限（实测，2026-11-27 R9）

> 结论：**plan §7.2 定的 `line_keep ≥ 0.70`（初稿曾写 0.95）在 L13 上不可达**。
> 本文件给出实测推导，把目标改成可验证的口径。

## 1 账本口径复述

`tools/inherit_audit.py` 的 `keep = 1 - Σdeleted / Σitem_lines`：

- `item_lines` = L12 侧每个条目的**自身行数**之和 = **31,340**
- `deleted` = diff 归到 L12 条目上的删除行之和 = **14,392**
- ⇒ `keep = 1 - 14392/31340 = 0.5408`（本轮实测）

## 2 为什么 0.95 不可达

`deleted` 有两个来源，它们的性质完全不同：

| 来源 | 行数 | 能不能消掉 |
|---|---:|---|
| `missing` / `missing-file`（条目在本层找不到） | **7,483** | 理论上能（回填条目） |
| `changed`（条目**存在**，只是被改写） | **6,909** | **不能** —— 那是形态改写本身 |

⇒ 即使把**全部** missing 完美回填（`deleted` 只保留 changed 的 6,909）：

    keep = 1 - 6909/31340 = **0.7795**  ← 结构上限

换算成各目标所需的删除行：

| 目标 keep | 允许 deleted | 现状 14,392 还差 |
|---|---:|---:|
| 0.70 | ≤ 9,402 | 4,990 行 |
| **0.78（上限）** | ≤ 6,895 | 7,497 行 |
| 0.90 | ≤ 3,134 | 11,258 行 |
| 0.95 | ≤ 1,567 | **12,825 行** |

## 3 为什么 changed 的删除不可能归零

L13 相对 L12 的**共享文件**从 20,587 行长到 **42,941 行**（32 个同名文件）。
这些新增行几乎全部落在**已有条目的内部**（`mod.rs` 的 `Val` 多三个变体、`elaboration.rs`
的 decl 登记多三列、`cxt.rs` 多 `src_names`/`namespace` 字段……）。
`inherit_audit.py` 只要看到条目内有删除行就记 `changed`，**不看新增行**。

⇒ 一个条目「删 3 行、加 200 行」与「删 3 行、加 0 行」在账本里**一模一样**。
这就是 `line_keep` 在 L13 上系统性偏低的结构原因，不是「继承没做到」。

### 实测佐证：换一种口径

| 口径 | 值 |
|---|---:|
| 账本 `keep`（只算删除） | 0.5408 |
| 若 missing 全回填后的上限 | **0.7795** |
| 条目级 `identical` 占比（不看行） | **203/921 = 22.0%** |
| 条目级「有删除但存在」+ identical = 未被判 missing 的比例 | **(921-350)/921 = 62.0%** |

## 4 建议的口径（供决策，本轮不擅自改阈值）

`tests/chain_inheritance.rs` 现在的 L13 门禁是 `min_keep = 0.52` + `allow-L13.tsv` 逐条登记。
本轮把 `allow-L13.tsv` 的 716 条**全部**登记成明确档位（0 条含糊的 ARCH-DIVERGED），
所以「unregistered == 0」这条**已经足够严**——它保证每一条差异都有人写过理由。

若要再加一条**下行保护**，建议用「未被判 missing 的条目比例」而不是 `line_keep`：

    coverage = (items - missing) / items ≥ 0.60     ← 现状 0.620

理由：`line_keep` 与产品面增长反向耦合（本章越加东西，keep 越低），
而 coverage 只问「上一章的条目还在不在」，与新增量无关。

**本轮不改阈值**（改验收口径需要评审）；本文件只是把「为什么够不到 0.70/0.95」测清楚。

## 5 复现

```powershell
python tools/inherit_audit.py --prev src/L12_canonical --next src/L13_namespace `
    --out docs/inheritance/L12_canonical-to-L13_namespace.tsv
# 输出行会打 item_lines / deleted / line_keep
python tmp/probe_ceiling.py     # 共享文件/新文件的行数拆分
```
