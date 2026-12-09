# L13a prelude 装载性能分析（2026-12-10）

> 结论先行：装载从 **37.9s → 6.6s**（debug，release 35.7s → 约 3s 量级，见 §5），
> 0 失败 decl 不变。根因是一个**指数级**的派发实现缺陷：`trait_wrap` 把接收者的
> `Raw` 重新塞进合成项再精化一遍，于是 `+`/投影的嵌套链呈 2^depth 爆炸。

## 1 测量方法

- 探针：`L13a_hybrid::prof`（默认全关、零成本）。`L13A_PROF=1` 开 + 计数，
  `L13A_PROF_FILES=1` 出逐文件 `(墙钟 + 计数器)`，`L13A_PROF_DECLS=1` +
  `L13A_PROF_DECL_MS=<ms>` 出超过阈值的逐 decl 报告。
- 新增（本轮）：`prof::guard` 包含式计时器 `WRAP_NS` / `MATCH_NS` 与 `trait_wrap`
  子阶段 `WRAP_INST_NS`（实例扫描）/ `WRAP_SYNTH_NS`（求解器）/ `WRAP_EXP_NS`
  （期望项引回）/ `WRAP_INFER_NS`（合成项精化）。嵌套调用会叠加，只用于量级判断。
- 数字都是**同一次运行内**计数器与墙钟的对齐读数。

## 2 修复前的分账（debug，37.9s）

| 文件 | 墙钟 | 备注 |
|---|---|---|
| hdl-verilog | **25.5s** | 单文件占 67% |
| hdl-check | **14.2s** | 其中 `#21 exprKey` 一条 decl **14.0s** |
| hdl-check-graph | 3.7s | `reportHdl037` 2.9s |
| show | 0.74s | |
| 其余 32 个文件 | < 1s（合计约 1.1s） | core 段全部 < 200ms |

单条 decl 的前排（墙钟 / `force` / `eval` / `quote` / `vapp`）：

| decl | 墙钟 | force | eval | quote | vapp | wrap_calls |
|---|---|---|---|---|---|---|
| hdl-check #21 exprKey | 14.0s | 2.74M | **73.7M** | 0.74M | 27.7M | 3548 |
| hdl-verilog #81 clockedBlockExtraVL | 5.3s | 2.57M | 46.4M | 0.77M | 23.3M | 924 |
| hdl-verilog #94 moduleDefVLPlain | 4.1s | 0.81M | 28.5M | 0.14M | 22.0M | 175 |
| hdl-verilog #82 clockedBlockVL | 3.5s | 1.75M | 30.7M | 0.51M | 15.4M | 609 |
| hdl-verilog #91 collectInstHelp | 2.1s | 1.24M | 17.6M | 0.36M | 7.6M | 412 |
| hdl-verilog #12/#14 exprVL_proc / exprVL | 1.95s ×2 | 1.23M | 19.1M | 0.39M | 8.2M | 460 |
| hdl-check-graph #193 reportHdl037 | 2.9s | 1.52M | 42.4M | 0.41M | 15.8M | 2047 |

两个结构性观察：

1. **`wrap_infer_ns ≈ wrap_ns`**（exprKey：19.2s vs 19.6s）——`trait_wrap` 的耗时几乎
   全部落在「合成项 `let $m : Π(...) = λ….$$.m $this; $m x` 的 `infer_expr`」上，
   而实例扫描（`wrap_inst_ns`）与求解器（`wrap_synth_ns`）只有毫秒级。
2. **`exprVL` 与 `exprVL_proc` 的计数器逐项相同**（`force=1230560/1230643`、
   `eval=19096069/19097514`…）：两处几乎逐字相同的 decl 各精化一遍（prelude 侧的小
   重复，属另一类可回收成本）。

## 3 根因：派发把接收者 Raw 重新精化 → 指数爆炸

`trait_wrap` 合成 `Raw::Let($m, …, $m <实参> x)`，其中 `x` 是**接收者表达式**；
`infer_expr` 这个合成项时，接收者子树被**再精化一次**。而接收者本身又是上一次派发
的结果（`(("a" + "b") + "c") + "d"`），于是：

```
cost(chain_n) = cost(chain_{n-1}) [外层接收者自己的精化]
              + cost(chain_{n-1}) [合成项里再次精化接收者]
              = 2^n
```

微基准（core prelude 内，先装载再计时）实测：修复前 `"a" + "b" + …` 50 项即**分钟级**
（一次探针跑 9 个用例 600s 超时），200 项更大。这条路径在 HDL prelude 里被
`exprKey`（3548 次投影）、`clockedBlock*`、`moduleDefVLPlain` 等大量触发。

## 4 修复（已落地，正确性等价）

接收者**已经精化过**（`trait_wrap` 的 `tm` 参数），因此：

1. 合成项只产生「派发 shim」——`let $m : Π(Self, out…, $$)($this)(方法参数) -> ret
   = λ….$$.m $this 方法参数; $m <具体化实参>`，**不含接收者应用**；
2. 精化 shim 后走 `insert`：补齐 `Self`/out 位/`$$` 的隐式实参，类型停到
   `Π($this: Self)(方法参数…) -> ret`；
3. 把 `$this` 的域与接收者类型合一，再 `Tm::App(ins_tm, tm, Expl)` **在项层**应用
   已精化的接收者，结果类型用 `closure_apply` 求出。

语义与旧路径一致（同一个 shim 类型、同一个显式位、同一套隐式插入），只是不再重复
精化接收者子树。

微基准（修复后，debug）：

| 用例 | 修复前 | 修复后 |
|---|---|---|
| `+` 链 50 项 | 分钟级（600s 超时内未跑完） | **93ms** |
| `+` 链 200 项 | 同上 | **756ms** |
| 结构体投影链 200 项 | 同上 | **779ms** |
| 大 enum match 60 臂 | ~100ms | ~100ms（不受影响） |

全量 prelude：**37.9s → 6.55s**（debug），0 失败。

## 5 现状与下一步

修复后 6.55s 的分账（debug）：

| 文件 | 墙钟 | 主要 decl |
|---|---|---|
| hdl-verilog | 3.41s | `moduleDefVLPlain` 730ms、`exprVL`/`exprVL_proc` 各 323ms、`collectInstHelp` 213ms |
| hdl-stream | 0.58s | `streamFifo` 138ms |
| hdl-ops | 0.47s | 纯 impl 段（`wrap_calls=0`） |
| hdl-utils | 0.43s | |
| hdl-check | 0.37s | `exprKey` 287ms（`match_ns` 307ms 包含） |
| hdl-check-graph | 0.19s | |
| show | 0.33s | 8 个 product/tuple 各 ~58ms（修复前也是这个数） |
| core 段（15 文件） | ~0.18s | list 56ms |

> release 数字（已复测）：修复前 **35.7s** → 修复后 **6.25s**（debug 6.55s）。
> 两者几乎相同 ⇒ 剩下的 6.2s 也不是「解释器常数因子」：要么仍有超线性成分，
> 要么成本集中在分配/`Rc` 构造（`Val::SumCase`/spine 每步新建 `Rc<Vec>`）这类
> 优化器帮不上的地方。下一轮应当用分配计数或把 `L13A_PROF_DECLS` 子阶段
> （`check`/`eval`/`quote` 本体）再细分，而不是继续压常数。

剩余热点按「下一刀」排序：

1. **hdl-verilog（3.4s）**：`moduleDefVLPlain` 730ms / `exprVL` 322ms。这些是「大量
   小 match + 深调用链」的纯精化成本，`eval` 仍有 5.1M/3.2M 次。下一步可用
   `L13A_PROF_DECLS` 再细分（目前 `wrap_ns` 已小，耗时在 `check`/`eval` 本体）：
   候选优化是 `force`/`v_app` 的构造分配（`Val::SumCase` 每次新建 `Rc<Vec>`）与
   `quote`/`rename` 的重复工作。
2. **`exprVL` vs `exprVL_proc` 重复 decl**：prelude 里两处近似逐字相同的定义各精化
   一遍（~0.6s 合计）。属 prelude 可清理项，不影响语义。
3. **`match` 臂精化**：`match_ns` 在深 decl 上仍是数百 ms（`collectInstHelp` 811ms
   包含式）。L07/L13a 的逐臂 `subst_cxt` + 期望类型重锚已经在 `phases::*` 里有
   分阶段计时，可按 `COVER_NS`/`ARMS_NS`/`BODY_NS` 再分。
4. **`hdl-ops` 474ms（wrap_calls=0）**：纯 impl 段成本，`elab_impl` 每次都会 infer
   instance 类型、构造方法 λ 链；可看 `impl` 数量与重复 work。

## 5.1 第二轮：独占计时（修复后，prof on）

给热路径加了**独占**计时（`phases::G` 同款子阶段时间栈，见 `prof::enter`）：

| 路径 | 独占占比 | 调用次数（全量） |
|---|---|---|
| `eval` | **54%** | 64.1M |
| `v_app` | **29%** | 31.3M |
| `check` | 5% | — |
| `unify` | 3% | 57K |
| `force`（独占） | 2% | 3.5M |
| `quote` | 1.6% | 908K |
| `trait_wrap`（含内层） | 剩余 | 1.6K 次 |

（prof on 时总墙钟 13.4s ≈ prof off 6.4s 的两倍——探针本身在 31M 次调用上计入开销；
比例仍然可用。）

### 机制：成本是 β 归约的调用次数，不是分配

新增计数后可见：`closure_apply` ≈ `eval` 的 2/3，且占 `v_app` 的 **37%–98%**：

| decl | 墙钟 | eval | **closure_apply** | v_app | meta_new |
|---|---|---|---|---|---|
| hdl-verilog #94 moduleDefVLPlain | 1342ms | 5.12M | **3.94M**（v_app 的 99%） | 3.96M | 290 |
| hdl-check #21 exprKey | 695ms | 4.31M | **1.62M**（37%） | 1.64M | 1854 |
| hdl-verilog #12/#14 exprVL_proc / exprVL | 645ms ×2 | 3.24M | **1.38M**（97%） | 1.42M | 695 |
| hdl-verilog #91 collectInstHelp | 407ms | 1.91M | 0.83M（97%） | 0.86M | 389 |
| hdl-stream #24 streamFifo | 284ms | 1.27M | 0.85M（98%） | 0.87M | 135 |

⇒ 每次对 `Lam`/`Pi` 的 `v_app` 都 `closure_apply` → `eval` 一次闭包体。**元变量创建
不是驱动**（每 decl 只有 135–1854 次），`quote` 也不是。

### 结论与下一刀

1. **分配优化不是杠杆**：成本按「Π 应用次数 × 闭包体大小」计价，`List`/`SumCase` 的
   分配只是其中的常数；先减少应用次数，再谈分配。
2. 这些应用集中在**逐臂上下文重锚**：每臂 `subst_cxt` + 期望类型/局部类型在 σ 下
   重新求值。下一轮直接用现成的 `phases::COVER_NS / ARMS_NS / SUBCXT_NS /
   REANCHOR_NS / BODY_NS` 做逐臂细分，再决定「按臂惰性重锚」还是「同臂内 σ 推送
   去重」。
3. **禁路（记录，勿试）**：不能用「`force(VSub)` 指针 memo」这类缓存——`force` 会走到
   `prim_reduce`，而后者有**副作用**（`create_global` / `change_mutable*` 等），memo
   命中会吞掉副作用，语义立刻变形。
4. `exprVL` 与 `exprVL_proc` 是**有意自包含**的重复（注释写明「no forward reference
   to exprVL」），合并有语义风险，暂不动；真要省这 ~0.6s，得先把「过程式/连续赋值」
   的差异参数化。
## 6 复现命令

```powershell
# 全量装载（debug）
cargo test --features l13a --lib -- full_prelude_loads_without_failed_decls --ignored --nocapture

# 逐文件 / 逐 decl 探针
$env:L13A_PROF_FILES='1'; $env:L13A_PROF_DECLS='1'; $env:L13A_PROF_DECL_MS='100'
cargo test --features l13a --test <probe> -q -- --nocapture --test-threads=1
```

## 7 回归钉

`tests/l13a_dispatch_perf.rs`：300 项 `+` 链必须在 30s 预算内完成（修复前 200 项
已是分钟级），钉住「派发不得重新精化接收者」这条不变量。
