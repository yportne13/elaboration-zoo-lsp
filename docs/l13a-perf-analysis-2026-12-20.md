# L13a 性能提升空间复核（2026-12-20）

> 范围：当前工作树中的默认 L13a 引擎（包含 2026-12-18/19 canonical quickfix 的未提交改动）。
> 口径：Windows，release（LTO、codegen-units=1），`l13a check <file> --full-prelude`；每个文件
> 独立进程、冷装载 35 个 prelude 文件。除非特别说明，时间都是进程级 wall，min-of-5。
> 本轮所有计时/环境变量实验的源码改动已在测量后还原，没有落到产品代码。

## 0. 结论

**还有空间，但不是上一轮那种单一的大头。** 本轮确认了一个仍然留在热路径上的低风险小刀口：
`unification.rs` 的 `L13A_UNIFY_DBG` 仍在每次 `solve` 时调用 `env::var_os`。把它与同文件的
`L13A_SUM_DBG` 一起改成进程内一次的 `LazyLock<bool>` 后，同树 6 轮交错 A/B 的 7 个代表负载
**min 全部下降 1.6%–3.3%，median 全部下降 1.0%–3.6%**（§4）。

更大的剩余空间集中在四处（按建议顺序）：
1. **prelude 固定成本仍大半集中在 `infer`**：35 个文件 398 ms 中 parse 仅 20.8 ms（5.2%），
   infer 377.1 ms（94.7%）；且耗时分散在 1459 个 decl 的长尾里，不能靠优化 parser 或再找一个
   “整表克隆”解决（§3）。
2. **CLI 的批处理把整份 prelude 对每个文件重新装一遍**：`cmd_check` 和 `cmd_matrix` 的循环内
   每次 `run_l13a` 都新建 `Infer` 再 `load_list`。同一进程跑 A 组 32 个文件实测 15.37 s，其中
   prelude 约重复 32 次（按本轮计时约 12.7 s）；复用只读状态（每文件 clone 隔离）是明确的
   ~12 s 量级机会（§5.2）。这不影响“每文件独立进程”的现有基准，但影响真实的批量调用。
3. **未解 hole 的 quickfix 闭包每洞捕获整份 `Infer::clone()`**：full prelude 约 3.2 MB/份，
   文档既有的 100-hole 测量为 +335 MB。普通文件只有个位数 `_` 时无所谓；生成代码/编辑中的证明
   文件会线性涨内存（§5.3）。
4. **LSP 每轮仍是用户文件全量重推**；prelude 不再重装（有线程本地缓存），但用户 `infer` 的成本
   每次按键都付。`18-utils` 的 `user_infer` 在本轮仪器化中为 446 ms（§3.3）。这是长期最大上限，
   但也是正确性风险最高、工程量最大的一条。

**不建议现在主攻**：parser 微优化（只占 prelude 的 5.2%）、再建 trait 方法名索引（第二轮负结果）、
在没有 taint/版本失效设计时直接上 FORCE_MEMO。

## 1. 本轮基线（稳定后重测）

构建：`cargo build --release --features l13a --bin l13a`。`empty/full` 是 0 字节输入：解析器会报
`parse error`（exit 1），**只用它把 prelude 装载成本单独量出来**，不代表正常输入。其余文件全部 exit 0；
每个文件中 5 次 stdout 的 SHA-256 一致。peak 取 psutil 的 `peak_wset`（OS 峰值）并以 5 ms 轮询 rss 兜底。

| 负载 | min (s) | median (s) | peak (MB) |
|---|---:|---:|---:|
| empty + full prelude | 0.4445 | 0.4491 | 151.5 |
| hdl/01-basics | 0.4857 | 0.4878 | 153.8 |
| hdl/18-utils | 0.8924 | 0.8940 | 162.7 |
| hdl/19-stream | 0.6439 | 0.6495 | 159.3 |
| hdl/20-misc | 0.7573 | 0.7598 | 164.8 |
| theorem_proving | 0.4762 | 0.4796 | 155.9 |
| adder_proof | 0.6126 | 0.6169 | 187.4 |
| typeclass_complex | 0.4531 | 0.4542 | 151.9 |
| empty + core prelude | 0.0421 | 0.0425 | 15.2 |

说明：本轮最初一轮的绝对值偏高（empty 0.556 s、18-utils 1.071 s），同机安静后重测得到上表；
该现象与运行窗口有关（未逐项归因）；本文只采用重测的稳定值，且不把不同批次绝对值互相比。
`empty/full − empty/core ≈ 0.402 s` 即 HDL+show prelude 的装载成本。

A 组 32 个示例（`tools/l13a_manifest.tsv`，每个一行、独立进程、一次）：合计 **16.88 s**，32/32 exit 0。
若用 `empty/full` 作为每个文件的固定下限，32 × 0.4445 = 14.22 s，即约 **84% 的总时间花在
每个进程都要重装的 prelude/启动上**；余下约 2.66 s 才是 32 个示例各自的用户代码检查。

## 2. 成本结构：先看 prelude 内部

临时在 `load_list` 的每个文件边界与每个 `infer_owned` 前后加了 `Instant`（`L13A_PHASE_TIME=1` 才打印），
用带符号的 release-profiling 构建测一轮；之后还原源码。与上表不是同一批次，下面的绝对值看量级，
占比看结构。

35 个 prelude 文件合计 1459 个 decl：

| 阶段 | ms | 占比 |
|---|---:|---:|
| prelude 总计 | 398.0 | 100% |
| parse（lex + 宏展开 + expand_derives） | 20.8 | 5.2% |
| infer（逐 decl `infer_owned`） | 377.1 | 94.7% |
| 其它（注册 builtin / 文件尾杂项） | 0.2 | 0.1% |

最贵的 prelude 文件：

| 文件 | total ms | parse ms | infer ms | decls |
|---|---:|---:|---:|---:|
| hdl-verilog | 111.0 | 2.4 | 108.6 | 120 |
| hdl-ops | 46.6 | 1.1 | 45.5 | 82 |
| hdl-utils | 40.6 | 2.0 | 38.6 | 155 |
| hdl-check | 36.7 | 1.5 | 35.2 | 66 |
| hdl-check-graph | 24.4 | 3.4 | 21.0 | 214 |
| hdl-stream | 16.0 | 1.0 | 14.9 | 47 |
| hdl-crossclock | 15.9 | 0.4 | 15.5 | 21 |
| hdl-misc-io | 14.2 | 0.4 | 13.8 | 31 |
| hdl-core | 13.1 | 1.0 | 12.1 | 78 |
| show | 10.8 | 0.4 | 10.5 | 74 |

前 4 个文件（hdl-verilog/ops/utils/check）约 235 ms，占 prelude 的 59%。逐 decl 达到 ≥5 ms 的只有 7 个，
合计 91.6 ms（23%），其余 1452 个 decl 是约 306 ms 的长尾。例如 `hdl-check::exprKey` 26.9 ms，
`hdl-verilog::collectInstHelp` 16.6 ms，`exprVL` 13.3 ms，`exprVL_proc` 12.7 ms。
**结论：prelude infer 已经摊平为大型递归 def / match 的检查；优化必须按这几类 decl 的机制做，
不能靠单点缓存或换 allocator。** 第二轮文档给过的 hdl-verilog 逐 def 名字（collectInstHelp、exprVL、
collectInitLinesCd、collectRegLines 等）与本轮前几名仍一致。

## 3. 用户文件侧：重文件由用户 infer 主导

### 3.1 阶段表（仪器化单次；wall 含进程启动/退出）

| 文件 | wall | run total | prelude | user_parse | user_infer | 用户 decls |
|---|---:|---:|---:|---:|---:|---:|
| theorem_proving | 0.485 | 423.9 | 391.6 | 0.4 | 31.8 | 40 |
| adder_proof | 0.630 | 557.9 | 398.0 | 0.9 | 159.0 | 25 |
| hdl/01-basics | 0.488 | 428.0 | 390.0 | 0.4 | 37.6 | 9 |
| hdl/18-utils | 0.905 | 840.4 | 397.7 | 1.2 | 441.5 | 21 |
| hdl/19-stream | 0.653 | 589.1 | 392.0 | 1.5 | 195.6 | 26 |
| hdl/20-misc | 0.759 | 693.1 | 389.6 | 2.1 | 301.4 | 33 |
| typeclass_complex | 0.460 | 401.5 | 394.3 | 0.3 | 7.0 | 71 |

（这里 `run total` 不含进程启动/退出；例如 18-utils 的 wall 0.905 vs run 0.840，差约 65 ms。
表中的 `user_parse` 只含用户源 parse；prelude 的 parse 见 §2。）

prelude 固定成本只在**单文件冷启动**里占主导：01-basics 的 wall 约 92% 是 empty/full 下限。
但 18-utils 的 21 个用户 decl 的 infer 比整个 prelude 还贵（441.5 vs 397.7 ms），说明 LSP 的
每键延迟若要继续压，必须看用户 infer 而不是 prelude。

### 3.2 18-utils 的逐 decl 拆账（仪器化单次）

18-utils 共 21 个 decl，其中达到 5 ms 打印阈值的 14 个如下（7 个 `<println>` 也算进去；
另一轮捕获的 user_infer 为 446.3 ms，与上表 441.5 ms 属同一量级的单次波动）：

- 7 个 `<println>` 声明段合计 **157.9 ms，占 user_infer 的 35.4%**。
  代码路径是 `infer_expr`（elaboration.rs:1248）之后在 `finish_decl_output` 里 `infer.nf`
  （prelude.rs:146 / mod.rs:2933）再 pretty；也就是说这 158 ms 包含表达式检查 + 归一化 + 打印。
  这是下一轮值得单独拆 `infer_expr` vs `nf` 的一段；“打印贵”不是一个可以直接下刀的结论。
- 非 println 的前几名：utilsRev 82.0 ms、utilsCount 46.3 ms、utilsCounters 37.8 ms、
  utilsMux 34.2 ms、utilsGray 32.9 ms、utilsOh 29.2 ms、utilsReg 26.0 ms。
- 20-misc 的 `<println>` 合计约 100 ms / 301 ms（约 33%）；非 println 前几是 busAxiLite 40.3 ms、
  busWb 38.7 ms、miscDivider 25.4 ms、miscPrescaler 14.5 ms、miscGpio 13.4 ms。

### 3.3 两个值得继续拆的点

1. **`<println>` 的 35%**：先按 `infer_expr` / `nf` / pretty 三段再加计数器；如果 `nf` 占大头，
   再看是否可按 Rc 指针/decl 版本做不改变 fuel 语义的值层 memo，或合并重复的 `moduleTreeVL` 归一化。
   没有分段数据前不要盲做。
2. **18-utils 的 utils* 模块**：每个 25–82 ms，都是 class/module Phase A + create + tree + trait 派发
   与类型检查，符合第二轮“大 match / class 精化” 的判断；这是机制级工作，不是低风险微优化。

## 4. 已确认的剩余小刀口：两次 `env::var_os` 热路径读取

在 [src/L13a_hybrid/unification.rs](../src/L13a_hybrid/unification.rs#L714) 的 `solve` 入口仍有：

```rust
let dbg = std::env::var_os("L13A_UNIFY_DBG").is_some();
```

`solve` 是每个被解 meta 都要走的热入口；Windows 的 `env::var_os` 要锁进程环境。第三轮已把 7 个
热路径开关 hoist 成 `LazyLock`（当时 5/7 个负载降 13–37 ms），并在第三轮 §2.4 明说“其它文件中仍有
同型热路径 env 读取，尤其是 `unification.rs` 的 `L13A_UNIFY_DBG`”，但一直未做。另一个
[unification.rs:1513](../src/L13a_hybrid/unification.rs#L1513) 的 `L13A_SUM_DBG` 只在 Sum 失配
分支上，量级应当很小。

本轮把两者 hoist 到 `LazyLock<bool>`（只影响调试打印，不改任何判定），在同工作树做了 6 轮交错
A/B（每轮交换先后，min/median；两个版本都对同一 7 文件保持 stdout SHA-256 相同）：

| 负载 | before min | after min | Δmin | before med | after med | Δmed |
|---|---:|---:|---:|---:|---:|---:|
| hdl/01-basics | 0.4840 | 0.4679 | −3.31% | 0.4918 | 0.4740 | −3.61% |
| hdl/18-utils | 0.8969 | 0.8797 | −1.93% | 0.9004 | 0.8916 | −0.98% |
| hdl/19-stream | 0.6465 | 0.6359 | −1.64% | 0.6486 | 0.6412 | −1.15% |
| hdl/20-misc | 0.7578 | 0.7399 | −2.36% | 0.7604 | 0.7420 | −2.42% |
| theorem_proving | 0.4776 | 0.4647 | −2.71% | 0.4809 | 0.4680 | −2.69% |
| adder_proof | 0.6149 | 0.6001 | −2.40% | 0.6217 | 0.6029 | −3.02% |
| typeclass_complex | 0.4542 | 0.4394 | −3.25% | 0.4561 | 0.4407 | −3.37% |

口径注：这里 before/after 都是带文件级计时代码的 release-profiling 构建，after 还多了每 decl
的 `Instant` 统计（只增加耗时，不会制造增益）；绝对值与 §1 不是同一批，只读 Δ%。**7/7 的 min 和
median 都下降**，方向和幅度一致，足以确认这是真收益。

风险：低。只是把只读调试开关从“每次调用读环境”改成“进程内首次调用读一次”，与已 hoist 的 7 个
开关同模式。若落地，保留 `L13A_UNIFY_DBG=1` 在首次使用前设置的行为（和现有 hoist 的约定一致）。

## 5. 其余剩余空间（按优先级）

### 5.1 prelude infer 的 top decl（机制级）

按 §2 分布，`hdl-verilog` 的 collectInstHelp / exprVL / exprVL_proc / collectRegLines / collectInitLinesCd、
`hdl-check::exprKey`、`hdl-utils` 与 `hdl-ops` 的一批 impl 仍是固定成本的 60%。上轮已经把投影接收者
求值、trait 定义整表 clone、无用实参求值等去掉，剩余更像是在这些大递归 def / match / class impl 内
部反复遍历和精化，而不是一个低风险“再缓存一个表”。建议下一轮只做：
- 逐个给上述 top decl 加阶段计数器（force/eval/quote/unify/check/typeclass），先确认是哪个阶段；
- 再考虑针对该机制的批量（例如某类 `val_match`/instance 候选预过滤）。
把整个 parser 或泛型小函数当目标基本无收益：prelude parse 只有 20.8 ms。

### 5.2 同进程多文件时的 prelude 复用（省约 12 s 的整批机会）

- [src/bin/l13a.rs:159](../src/bin/l13a.rs#L159) 的 `cmd_check` 对 `files` 逐个 `run_l13a`；
  `run_l13a` 的 `--full-prelude` 分支调用 `run_with_full_prelude`，它每次都 `Infer::new()` 并
  `load_list`（[prelude.rs:168](../src/L13a_hybrid/prelude.rs#L168)、#L173-174）。
- [src/bin/l13a.rs:305](../src/bin/l13a.rs#L305) 的 `cmd_matrix` 也是每个 manifest 行调一次
  `run_l13a`（#L324），同样重装。
- 实测：一条命令 `l13a check <32 个 A 组文件> --full-prelude` 用时 **15.374 s**（exit 0）；
  同一批文件分 32 个独立进程总计 16.88 s。仪器化的 prelude 约 398 ms/次，32 次即约 12.7 s；
  只读状态沿用、每文件浅折 clone 隔离的话，理论可直接拿掉约 31 × 398 ms ≈ **12 s** 的重复工作。
  现有 `load_prelude_state` + `L13aPreludeState: Clone`（[prelude.rs:277](../src/L13a_hybrid/prelude.rs#L277)）
  已经是 LSP 每文件 clone 隔离的通路；但这条通路当前会开 `lsp_collect` / 渲染观察面（CLI 不需要），
  落地需要一份不开观察面的可缓存状态（或参数化 `load_prelude_state`）。
- 注意：这项只改 CLI 批处理的墙钟，不改变“独立进程/单个文件”的基准口径；LSP 已经是缓存 + clone，
  不受益。要验证状态无泄漏：同一批前后文件的诊断/输出与分开进程逐字节一致，且 `Infer` 不能跨文件共享
  可变字段。

### 5.3 未解 hole 的快照内存：每个约 3.2 MB

- [elaboration.rs:1119–1126](../src/L13a_hybrid/elaboration.rs#L1119-L1126)：只有源码 `_` 洞在
  生成 quickfix 闭包时 `self.clone()` 一份完整 `Infer` 并捕获进闭包；CLI 的 `quickfix_collect=false`
  所以不付，LSP 的 `elaborate_l13a` 会开。
- 2026-12-18/19 的手动记录：full prelude 的 `Infer::clone()` ≈ 3.2 MB；100 个未解 hole 的闭包
  常驻 +335.1 MB。`load_prelude_state` 的 clone 已在第三轮清掉 `meta_undo`/`simpl_cache`，但
  `meta`/`meta_spans`/`meta_hole`、trait 表与 decl 表等仍随 `Infer` 深拷。
- 影响是 **LSP 长驻内存** 而非单次 CLI 时间；普通源码个位数 `_` 时约十几 MB 级别，不值得当首项；
  生成代码 / 大 proof 编辑中几十上百 `_` 时才是问题。
- 方向：只捕获搜索必须的状态（meta 快照 + 不可变表的 Rc/COW），或把大表改成结构共享；先量
  “未解 hole 数 × 常驻增量”再决定。不要为了这个把常规每文件 clone（文档 2.2 ms）当 CPU 瓶颈。

### 5.4 `Infer::clone` / 每文件状态的结构共享

第三轮已把 LSP 每文件 clone 从约 4.9 ms 降到约 2.2 ms（清 `meta_undo` 后）；对 0.4–0.9 s 的文件检查是
0.5% 量级，**不是 CPU 优先项**。但同一批 `Infer::clone()` 是 §5.3 内存放大的来源。若将来做
`Rc/COW` 共享 `trait_definition` / `decl_shapes` / `quoted` 等大表，先保证写路径 `Rc::make_mut`
语义及 `quickfix_records` 的隔离，别引入一个“只在 LSP 上偶发”的别名 bug。

### 5.5 L13 参考版的 FORCE_MEMO（高上限、高风险，暂不直接移植）

L13a 当前 [force 入口](../src/L13a_hybrid/mod.rs#L1635) 没有 memo；L13 参考版历史清单记录过
FORCE_MEMO 把 prelude 22.4 s→6.0 s、force 调用 636.6M→4.41M（3.7×）、用户文件 ±0。这个历史数字
**不能当作 L13a 的预测**（实现和表示都不同），但它说明这是一个还未探索的高上限方向。
若做试验，至少需要：meta 状态 / `mutable_map` / prim 版本 / decl 版本的失效，副作用/未解 meta 的
taint，缓存 key 的 Rc keepalive，以及不能因为 memo 命中而跳过 `unify_fuel` 的计费（L13a 的 fuel
会改变 Undecided/Absurd 的分档）。在这些都没设计好之前，直接照 L13 抄会伤正确性，不建议作为
下一刀。

### 5.6 长期：LSP 的“每键全量重推”

LSP 已经避免重复装 prelude，但 `elaborate_l13a` 还是会从完整文件的最外层重新走一遍；§3 的
18-utils user_infer 441 ms 就是每个 key 的潜在成本。真正的增量（按 decl / 表达式缓存）会牵涉
上下文、meta 与副作用，属于产品级重构，不是本轮低风险项。若用户体感目标是输入延迟，它的上限比
继续削 20 ms 的 prelude 大得多。

## 6. 负结果 / 不要做

- **再建 trait 方法名索引**：第二轮 step6 已试，min 差只在噪声内（prelude 0.479 vs 0.487 s、
  18-utils 0.973 vs 0.956 s），复杂度不值。
- **parser / derive 微优化**：本轮 prelude parse 20.8 ms / 398 ms（5.2%），用户 parse <2.1 ms；
  即使把 parse 砍半也只有几毫秒。
- **拿 sampler 的加权自采样当真相**：本轮 ETW/samply 在 Windows 上出现约 900 ms 的单条大权重
  栈，和逐阶段计时（prelude 398 ms）矛盾；因此报告没有用该权重归因。以阶段计时和 A/B 为准。
- **用 `L13A_SUM_DBG` 当大头**：它只在 Sum 失配时检查，实际收益应远小于 `L13A_UNIFY_DBG`；
  本轮只是顺手 hoist 保持一致性。

## 7. 建议的下一步

1. 落 `UNIFY_DBG` + `SUM_DBG` 的 `LazyLock` hoist（改动小、A/B 已证；需检查测试中有没有在首次
   触发后才 `set_var` 的用法——现有 hoist 约定是使用前设置）。
2. 若 CLI 矩阵/多文件是常见用法，先做“同进程 prelude 只读状态复用 + 每文件 clone 隔离”，用
   32-file 一条命令的 15.37 s 作为验收基线。
3. 对 `hdl-verilog` 的 collectInstHelp/exprVL/collectRegLines 与 `hdl-check::exprKey`、`hdl-utils`、
   `hdl-ops` 的大额 decl 做阶段计数器；目标是把这 4 个文件（约 235 ms / 398 ms）逐层拆开，而不是
   盲改泛型容器。
4. 对 18-utils 的 7 条 `<println>`（158 ms / 446 ms）拆 `infer_expr` / `nf` / pretty；如果 nf 占大头，
   再评估值层 memo。
5. 只有确实观察到很多未解 `_` 时，才做 hole 快照结构共享；FORCE_MEMO 单独立一个正确性设计评审。

## 8. 复现文件（本机临时目录，不入库）

- 基准脚本/结果：`C:\ezl-perf-analysis-2026-12-20\bench_current.py`、`current_bench.json`、
  `all_a_current.json`；
- 阶段计时：`phase_*.log`、`capture_phase.py`、`summarize_phase.py`、`top_prelude_decls.py`；
- 环境 hoist A/B：`ab_hoist.py`、`ab_hoist.json`（before/after 二进制 `l13a_phaseprobe.exe` 与
  `l13a_hoist_probe.exe`，均在本目录）；
- 32 文件同进程：`measure_multi32.py`（15.374 s）；
- 以上临时源码改动已按 `.orig` 备份恢复，`git diff -- src/L13a_hybrid/prelude.rs src/L13a_hybrid/unification.rs` 为空。
