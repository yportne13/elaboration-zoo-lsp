# L13 复制前移：**最终验收证据**（2026-11-28，R40 定稿）

> 回答一个问题：**「先从 L12 复制、再叠加 L13 新特性」做到什么程度了？**
> 数字来自 tools/inherit_audit.py 与官方门禁 tools/gate_l13.ps1 -Full（R39/R40 实跑）。

## 1 四道硬门禁（官方 -Full，655.5s，fail=0）

| 门禁 | 结果 |
|---|---|
| lib L13_namespace:: | **625 passed / 0 failed / 13 ignored** |
| 孪生 parity（-Full） | **641 passed / 0 failed / 13 ignored** |
| twin | **28 passed / 0 failed** |
| hdl042 | **2 passed / 0 failed** |
| examples 5/5 | **exit=0 全过，且逐字节等于基线** |
| chain_inheritance | **4 passed**（keep 0.5432 / coverage 0.7698） |

## 2 账本终态（921 条）

| 项 | 起点（R1） | 终态（R40） |
|---|---:|---:|
| identical | 156 | **209** |
| changed | — | 365 |
| missing | — | 212 |
| line_keep | 0.5223 | **0.5432**（阈值 0.52） |
| coverage | — | **0.7698**（阈值 0.62） |

## 3 分类终态（716 行，**每行都有结论与理由**）

| 结论 | 条数 |
|---|---:|
| FEATURE | 312 |
| MORPHOSIS | 196 |
| **ARCH-DIVERGED** | **87**（全部 = L12 tests.rs，层内无同名文件） |
| **CARRIER** | **49**（σ 载体家族，每条带理由） |
| RENAMED | 47 |
| REPLACED | 11 |
| PATH / GENERIC-NAME / RENAME | 6 / 3 / 1 |

## 4 复制到什么程度（逐文件 identical 占比）

| 文件 | identical |
|---|---|
| bump_spine_iter/env.rs | **13/13（100%）** |
| bump_spine_iter.rs | **14/16（88%）** |
| bump_spine_iter/syntax.rs | **21/27（78%）** |
| struct_eq.rs（两侧） | 7/9、9/12 |
| bump_spine_iter/spine.rs | 10/18 |
| **参考版核心**（mod.rs / machine.rs / cxt.rs） | 32/198、2/66、2/40（**载体密集区**） |

⇒ **孪生核心基本按 L12 复制**；参考版核心是载体密集区（A 档口径，B 档才迁移）。

## 5 修的 known-diff（工作期内 4 条）

| # | 项 | 本轮修法 |
|---|---|---|
| 16 | 孪生 hover 绑定器命名 | 孪生 render_typ_pretty 去掉 observe 闸（R21） |
| 17 | get_global 缺名 / 卡住 Decl 与 String | 移植宽松合一臂并**移到通配之前**（R37） |
| 19 | 卡住 match 被外层变量实参应用（崩溃） | 补回 Val::Match 的 pending（R28） |
| 20 | 荒谬嵌套模式空诊断 | unify_pm 九处补真实文案（R25） |

## 6 **没有**做到（诚实清单）

| 项 | 状态 |
|---|---|
| 载体迁移（σ ↔ update_cxt，49 条） | **未做**（B 档，需用户批准；5 轮失败史） |
| L12 tests.rs 剩余 13 条 | **未搬**（依赖 σ 载体或 L12-only API） |
| known-diff #18 | **不修**（L13 成文产品口径 §S3） |
| known-diff #21 | **不修**（诊断精度） |
| 孪生诊断 Debug-Span 全零 | **未修**（值表示层无 span 槽，B 级） |

## 7 复跑

```powershell
python tools/inherit_audit.py --prev src/L12_canonical --next src/L13_namespace --out docs/inheritance/L12_canonical-to-L13_namespace.tsv
python tools/gen_allow.py
cargo test --release --test chain_inheritance
powershell -ExecutionPolicy Bypass -File tools/gate_l13.ps1 -Full -CargoArgs --release
```
