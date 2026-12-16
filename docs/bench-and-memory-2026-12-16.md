# L13a 性能与内存实测（2026-12-16）

> 本轮在完成 L13 输出对齐 / HDL 修复之后，对 **当前 HEAD** 做 release
> 端到端 benchmark 与峰值工作集（WorkingSet，近似 RSS）测量，并和 L13
> 参考版对比。旧版数字见 [bench-l13a-vs-l13-2026-12-15.md](bench-l13a-vs-l13-2026-12-15.md)。

## 1. 口径

- 构建：`cargo build --release --features l13a --bin l13a`（opt-level 3）；
- 二进制：`C:\ezl-target\release\l13a.exe`（同一二进制同时含 `check` 与 `ref`）；
- L13a：`l13a check <file> --full-prelude`（core + HDL + show，每次进程重新装载）；
- L13 参考版：`l13a ref <file> --no-ref-budget`（同一 `run_with_prelude` 口径）；
- 计时：进程级 wall clock，min-of-3（逐文件、隔离进程）；全部成功退出（exit 0）；
- 内存：Windows `Process.PeakWorkingSet64` + 20ms WorkingSet 采样取大；
- 机器：本会话 Windows 环境（同一台机器上两引擎同一时段测量）；
- 选样：2026-12-15 文档的 7 个代表文件 + `16-counter`；另测 A 组 32 个
  examples（L13a，1 次/文件）与空输入（仅 prelude 装载）。

## 2. Prelude 装载基线

| 引擎 | min-of-3 wall | 峰值 RSS |
|---|---:|---:|
| L13a 全量 prelude | **0.874 s** | **171.3–172.2 MB** |
| L13 参考版 prelude | 7.686 s | 305.1 MB |

L13a 的冷启动 prelude 装载约为参考版的 **1/8.8 时间**、**56% 内存**。

## 3. 代表负载（L13a vs L13，min-of-3）

| 文件 | L13a 时间 | L13a 峰值 RSS | L13 时间 | L13 峰值 RSS | 速度比 | 内存比 |
|---|---:|---:|---:|---:|---:|---:|
| `hdl/01-basics` | **1.134 s** | 177.0 MB | 8.115 s | 305.1 MB | **7.16×** | 0.58× |
| `hdl/19-stream` | **2.665 s** | 200.1 MB | 10.554 s | 305.1 MB | **3.96×** | 0.66× |
| `hdl/27-blackbox` | **1.256 s** | 183.5 MB | 8.246 s | 305.0 MB | **6.56×** | 0.60× |
| `hdl/07-registers` | **1.283 s** | 180.7 MB | 8.350 s | 305.1 MB | **6.51×** | 0.59× |
| `hdl/16-counter` | **1.019 s** | 174.3 MB | 7.843 s | 305.2 MB | **7.70×** | 0.57× |
| `theorem_proving` | **0.962 s** | 178.2 MB | 7.651 s | 305.1 MB | **7.95×** | 0.58× |
| `typeclass_complex` | **0.913 s** | 172.6 MB | 7.703 s | 305.1 MB | **8.44×** | 0.57× |
| `adder_proof` | **1.480 s** | 226.9 MB | 8.296 s | 305.1 MB | **5.61×** | 0.74× |

结论：L13a 在当前代表负载上比 L13 参考版快 **3.96–8.44×**，峰值内存为
参考版的 **57–74%**。与 2026-12-15 文档旧 HEAD 的 0.890–1.45s 比较，部分负载
变慢（例如 19-stream 1.16s → 2.67s），来自本轮补齐的完整输出/声明期模块自检/
类型类全实参求解等正确性机制；仍比 L13 参考版快 4–8×。

## 4. A 组 32 个示例（L13a，1 次/文件，全部 exit 0）

- 端到端逐文件合计（每个进程含全量 prelude 装载）：**46.61 s**
  （每个文件均值 1.46 s；prelude 基线 0.87 s）；
- 最慢单文件：`hdl/18-utils` 4.805 s、`hdl/20-misc` 4.243 s、`hdl/19-stream` 2.750 s；
  其余 29 个文件 ≤ 1.86 s；
- 峰值 RSS：平均 **183.8 MB**，最小 171.3 MB，最大 **226.9 MB**（`adder_proof`）。

这是「32 个独立进程」的总和，不是多文件单进程总耗时；单进程只装载一次
prelude 会显著更低。

## 5. 本轮发现并修复的性能回归

首次对当前 HEAD 测量时发现：`force` 对 `Val::SumCase` 无条件递归强制全部字段，
没有 L13 reference 的 force memoization，导致每次 force 都重建整棵
`ModuleTree` / record 树（共享子值被反复遍历），峰值退化到：

| 负载 | 递归强制字段 | 去掉递归强制后 |
|---|---:|---:|
| `hdl/18-utils` | 70.040 s | **4.805 s** |
| `hdl/20-misc` | 37.602 s | **4.243 s** |
| `hdl/19-stream` | 12.583 s | **2.750 s** |
| `hdl/21-crossclock` | 9.916 s | **1.692 s** |
| A 组 32 例总耗时 | 188.36 s | **46.61 s** |
| A 组峰值 RSS 最大 | 245.5 MB | **226.9 MB** |

修复机制：L13a 的 `eval` 对构造子字段、fully-applied def 和 prim 应用都是 eager
求值/应用（`v_app` 已执行 `closure_apply` 与 `prim_reduce`），因此 `force` 只需
返回 `Val::SumCase` 的 WHNF，不再递归穿透字段。此修改后：

- `cargo test --features l13a --lib` = **1459 passed / 0 failed / 19 ignored**；
- 32 个 A 组示例逐行对照仍为 **31/32 完全一致**，余下 `typeclass_complex`
  第一行是 L13 参考版未归约的 `string_concat ...`，L13a 输出正确值
  `succ(succ(succ(zero)))`（详见 [L13a-parity-2026-12-16.md](L13a-parity-2026-12-16.md)）。

## 6. 相关命令

```powershell
cargo build --release --features l13a --bin l13a
# 下面两个产物在 target/ 下（未入库）：bench_metrics.csv、bench_harness.ps1
# 代表文件 min-of-3 + 全部 A 组 + prelude 基线
```

原始测量数据保存在本地 `target/bench_metrics.csv`；报告表格均由该 CSV 聚合。

## 7. 后续微优化（同日）

在 Nat 显示与诊断定位修复后做了一轮低风险优化：

- `surface::raw_span_pref` 不再递归扫描 `Raw::Let` 的 body 与 `Raw::Match`
  的臂体（只取当前节点的 binder/注解/RHS、scrutinee/模式）；嵌套 let/match
  节点的 span 计算从最坏 O(n²) 降为逐层局部扫描，body 内表达式仍各自取 span。
- prelude 装载阶段（没有用户源 `source_path_id`）跳过 span 扫描；只有真实
  用户源码检查时记录 meta 位置。
- Nat 链检测只在可能为 Nat 的节点形态（`SumCase`/`App`/`Decl`/`Obj`，
  raw 侧为 `Var`/`Obj`/`App`/`SumCase`）上尝试，避免在每个节点上做无效匹配。

spot check（release，单次进程，含全量 prelude；min-of-3 的 prelude 基线为
0.871 s）：`hdl/18-utils` 4.715 s、`hdl/20-misc` 4.107 s、`hdl/19-stream`
2.663 s、`hdl/01-basics` 1.127 s。与 §4 原结果无显著差异（上述大文件时间本身
主要来自 HDL 检查/类型精化，不是 span 扫描）；这轮优化主要消除了长 let/match
链上的潜在二次复杂度。
