# L07 上的 `delayed-subst` 实验：改前 / 改后实测

> 对象：把 dpm-nbe `delayed-subst` 分支的「值级 thunk」（`data Value = ... | VD (~Val)`）
> 搬到本仓库 L07 的参考版（`src/L07_sum_type/`，默认引擎）。
> 基线 = `02dbbce9`（实验开始时的 HEAD）；实验代码在独立 worktree 里改，**未进本仓库**。
> 计时：Rust 1.98.1 `--release`，Windows 10；每格 `--reps 9` 取最小值，base/vd **交替**跑以抵消机器漂移。

---

## 0. 结论先说

| | 结论 |
|---|---|
| 性能 | **基本打平**（matchbench 8 档：−2.5% ~ +9.3%，多数落在 ±3% 噪声内；非 match 语料 −10% ~ +10%，同为噪声量级）|
| 正确性 | 结构搬运版（vd）**全库 1272 个测试全绿**；把「包裹点」也换成 thunk 的版本（vd2）**12 个 L07 语义测试失败** |
| 为什么没有 dpm 那种 100× | L07 的 `frcs` **已经**是「组合 = O(|outer|) 结构操作、推进只在读点」的惰性形态；dpm `main` 的退化来自 `IM.map (subst s2) s` 的**递归组合**，L07 从来没有那个 |
| 该不该合 | **不建议**：收益在噪声里，代价多一个值变体、一条新环守卫、一处保守化（`val_mentions_lvl` 见 thunk 即判「提到」，会跳过那次头部精化）|

这反过来印证了上一轮调研的 §6：dpm 那边「抄一份快 100×」，是因为它的组合是深遍历；
L07 的组合本来就不是，所以没有同样的钱可捡。

---

## 1. 改了什么（vd：结构搬运版）

`git diff --stat`：`mod.rs` +61、`unification.rs` +7、新增 `delayed.rs`。

### 1.1 新值变体 + thunk 单元

```rust
pub enum Val { ... , Delayed(Rc<DelayedVal>) }

pub(crate) struct DelayedVal { state: Cell<ThunkState> }
pub(crate) enum ThunkState { Pending(TmThunk), Busy, Ready(Val) }
```

- `Pending` 存「项 + 求值环境」，第一次 `force` 时求值，结果**写回** `Ready`（记忆化）；
- `Busy` 是环守卫（自身递归求值 ⇒ 退回未求值形态，与 fuel 降级同构）；
- 对应 dpm-nbe `delayed-subst` 的 `VD`：那边靠 GHC 惰性字段天然记忆化，这边靠 `Cell` 显式记忆化。

### 1.2 读点接线（4 处）

| 位置 | 改动 |
|---|---|
| `force` | 新增 `Val::Delayed(d) => force_delayed(...)` 臂（置于 `VSub` 臂之前）|
| `frcs` | 新增 `Delayed` 臂：**先推开单元，再在 σ 之下推它的结果**（对齐 `VD v -> VD (substStrict s v)`）|
| `v_app` | 新增 `Delayed` 头臂（`eval(App)` 这类不经 force 的调用点会送进 thunk 头）|
| `quote` | 新增 `Delayed` 臂：先推进再打印 |

### 1.3 四处**保守化**（错误处理路径，必须改）

| 位置 | 改动 | 为什么 |
|---|---|---|
| `Subst::mentions_level` | 未就绪的 thunk 一律 `true` | 误报只多包一层（原版「宁宽勿窄」）|
| `occurs_transitive` | 未就绪的 thunk 一律 `false` | 与原版「宁漏不误杀」一致 |
| `val_mentions_lvl` | 见 thunk **直接 `true`** | 工作栈存 `&Val`，放不进临时拥有的值；代价只是跳过那次头部精化 |
| `rename_arm`（`unification.rs`）| `Delayed` ⇒ `Undecided` | 不变式被破时的防御性回落，与 `VSub` 同款 |

---

## 2. 实测 A：matchbench（L07 参考版，交替跑，min of 9）

| depth,copies,width | base (ms) | vd (ms) | Δ | ok |
|---|---|---|---|---|
| 2,4,8 | 0.34 | 0.38 | +9.3% | true |
| 4,4,8 | 0.50 | 0.53 | +7.7% | true |
| 6,4,8 | 0.65 | 0.65 | +0.2% | true |
| 8,2,8 | 0.53 | 0.52 | −2.2% | true |
| 4,8,8 | 0.87 | 0.88 | +1.6% | true |
| 4,4,16 | 0.83 | 0.81 | −1.9% | true |
| 4,4,32 | 1.84 | 1.89 | +2.6% | true |
| 10,2,8 | 0.63 | 0.62 | −2.5% | true |

小尺度（2,4,8）的 +9% 最可能来自每次多一次 `Rc<DelayedVal>` 分配；大尺度被负载摊平。


### 2.1 噪声声明（重要）

同一格连跑 5 轮的实测（每轮 `--reps 9` 取最小值，base/vd 交替）：

```text
4,4,8  base: 0.91 0.88 0.84 0.92 0.86   → min 0.84
       vd  : 0.90 0.90 0.78 0.79 0.91   → min 0.78   (Δ −8.0%)
4,4,32 base: 3.44 1.86 1.87 1.90 1.83   → min 1.83
       vd  : 1.94 1.87 1.86 1.93 1.87   → min 1.86   (Δ +1.9%)
```

同一配置的**单轮**读数在 0.84 ~ 0.92 之间摆动（≈±5%），且与上一轮（0.50 / 0.53）相比
整体抬高了 60%——这是机器负载（编译/其它进程）造成的系统性漂移，不是代码差异。
**因此本文所有 Δ 都应读作「无法区分」**，只有量级差一个数量级以上的才算信号。
结论「打平」正是基于这一点：没有任何一格出现稳定、可复现的加速。

## 3. 实测 B：workbench（非 match 语料——验证「没碰到的路径不许变慢」）

| workload:k | base (ms) | vd (ms) | Δ |
|---|---|---|---|
| church:10 | 2.31 | 2.28 | −1.3% |
| strchain:10 | 10.93 | 10.39 | −4.9% |
| global:10 | 16.26 | 16.67 | +2.5% |
| enum:10 | 0.40 | 0.41 | +2.5% |
| natadd:10 | 2.37 | 2.20 | −7.2% |

`strchain` / `natadd` 的 −5% / −7% 仍在重复跑抖动范围内（同一侧基线自身会漂 ±10%），不能读成「变快了」。

## 4. 正确性

- **vd**：`cargo test --release --lib` → `1272 passed; 0 failed; 13 ignored`（75.8 s）。
- **vd2**（把**包裹点** `wrap_sub` 也改成 memoised thunk）：`59 passed; 12 failed`，失败全是 L07 语义测试
  （`test_basic` 报 `can't unify ?7 Nat::zero y == Nat`，另有 `test_eq_add_*`、`test_nested_patterns`、
  `test_deep_pattern_fuel_budget_regression` 等）。

> 根因：`wrap_sub` 的 `VSub(v,σ)` 是**槽位纪律**的载体——`frcs` 对 spine / Sum / SumCase 的槽
> 「只包裹不物化」，`invert`/`prune_vflex` 靠它保持 `?m x y` 的 spine 可逆。把包裹点换成 thunk
> 等于「读到就沿 σ 推到底」，可逆 spine 被物化，正是 `docs/l07-dpm-refactor-design.md:85-90` 记的那条纪律。
> vd2 的性能也没变好（−5.5% ~ +9.5%），连「带病也更快」都不成立。

## 5. 为什么 L07 没有 dpm-nbe 那种 100×

| | dpm `main` | dpm `delayed-subst` | **L07（base）** |
|---|---|---|---|
| σ 组合 | `IM.union (IM.map (subst s2) s)`：**递归深替换** | 同（未改） | `cons_all(outer.head, inner.head)`：**O(|outer|) 结构操作** |
| 推进 | 读点 `frcS`，每次读都重走组合链 | 生产点 `substStrict` 一次烧进 | 读点 `frcs`，**槽位只包裹不物化** |
| H_k 编译（k=256） | 5.78 s（+λ补丁后）| **0.03 s** | — |
| H_k 内存（k=512） | 16.7 GB | **41 MB** | — |

dpm 的 100× 来自把**深遍历组合**换成**结构组合**——L07 早就是结构组合。
照搬 `VD` 只是给一个本来就惰性的系统再包一层 thunk：多一次 `Rc` 分配 + 一次 `Cell` 状态机，
换不到任何遍历。**净收益 ≈ 0。**

## 6. 臂级 thunk 是唯一还有想象空间的方向（但不在这次范围）

把 `subst_cxt` + 期望类型 `quote→eval` 重锚整段包成一次求值（`arm_ctx = thunk(...)`）
才有可能省掉重复工作。但 `subst_cxt` 的产物是 `Cxt` 不是 `Val`，要动 `Locals`/`Cxt` 表示，属 A 档重构。
而且 base 的 `--prof` 显示这部分**本来就不是大头**（d=4,c=4,w=8，独占纳秒）：

```text
SUBCXT_NS=59500  REANCHOR_NS=72900  BODY_NS=57500     ← 臂内三块
WALK_NS=98900    WC_BIND_NS=147800  WC_DECL_NS=44400   ← 走查三块
```

## 7. 复现

```powershell
git worktree add F:\projects\hermes\ezl-perf\base 02dbbce9 --detach
git worktree add F:\projects\hermes\ezl-perf\vd   02dbbce9 --detach   # 改 §1 的四个文件
cargo build --release --bin matchbench --bin workbench
.\target\release\matchbench.exe --chapter L07 --depth 4 --copies 4 --width 8 --reps 9
.\target\release\workbench.exe  --chapter L07 --workload all --k 10 --reps 9
```

（`vd2` 同样由 `base` 派生，唯一差别是 `wrap_sub` 返回 thunk 而不是 `VSub`；用于证明「改包裹点」会破坏槽位纪律。）