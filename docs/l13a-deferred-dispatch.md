# L13a 派发遗留：未解接收者上的候选选择（deferred dispatch）

> 2026-12-26 更新。承接 `docs/l13a-review-fixes-2026-12-25.md` §5/§5.1（确定性候选派发修复）。
> **状态：已解决（候选搜索机制）**；本文件保留原问题证据，并补上机制、实测、残差与性能。
> 原文「根治方向 / 建议顺序」两节改写为第 3 节（为何不落 pending term）与第 4 节（实际机制）。

## 1. 结论（TL;DR）

不可判定接收者（`Val::Flex`，以及无构造子头的卡住值）上「同名方法多候选」的派发，
不再由候选**收集顺序**（`trait_definition` 的哈希迭代序）决定：

- 机制不是 pending term / 析取合一约束，而是**有界、确定序、被完整类型检查验证的候选搜索**：
  按 trait 名字典序枚举候选；某次尝试让整个 def 检查失败，就回滚到 def 起始状态、换下一个
  候选重跑；**首个完整通过的尝试胜出**。穷尽/超预算则报**规范序首个**尝试的错误（确定、诚实）。
- 可判定接收者（`Sum` / `SumCase`）路径不变：`receiver_match_count` 适用性选择 + trait 名排序。
- 代码：`src/L13a_hybrid/elaboration.rs` 的 `DefSearch` / `Infer::infer_def_with_search` /
  `trait_wrap` 选择分支 / `ambiguous_method_names` 预扫描；`src/L13a_hybrid/mod.rs` 的
  `def_search`、`ambiguous_method_cache`、`trait_table_gen` 三个旁表字段。
- 回归：`src/L13a_hybrid/tests.rs` 的 `test_undecidable_receiver_dispatch_is_order_independent`、
  `..._exhaustion_is_deterministic_error`、`..._failed_attempts_leave_no_diagnostics`、
  `test_def_search_dfs_enumeration_is_deterministic_and_exhaustive`。

## 2. 问题与实测证据

### 2.1 原始现象

`Infer::trait_wrap` 收集「声明了同名方法的所有 trait」作为候选后按两条规则选择（修复前）：

| 接收者类型 | 规则 |
|---|---|
| 可判定（`Val::Sum` / `SumCase`） | 按 trait 名排序（确定性）+ 取第一个 `receiver_match_count > 0` |
| 不可判定（`Val::Flex` / `Pi` / 其它） | **保留原收集顺序**，取第一个（旧「先留一个、后续合一钉住」） |

第二行是妥协而不是设计：实测（`examples/hdl_ripple_adder.typort`，探针）

```text
[tw-probe] method=|| recv=Flex(...) cands=[("$inherent$Bool", 1), ("$inherent$Boolean#0", 1)]
```

即接收者还是未解 meta（`cong(x => x || b, e1)` 里 lambda 域的类型），`receiver_match_count` 对
两个候选都报 1——实例匹配谓词在未解 meta 上没有区分力。若按 trait 名排序，`$inherent$Bool`
（`Bool` 是 `Boolean` 前缀，字典序更小）先被选中，等 meta 最终解成 `Boolean` 时后续合一报
`can't unify Bool == Boolean`。历史哈希/收集顺序恰好先取 `Boolean`，所以旧代码「是对的」；
提交 `a81a2033` 记录了「改为排序 ⇒ examples gate 红」的实测。

**根本原因：候选选择的正确性取决于最终类型，而最终类型在派发时还未解。**

### 2.2 本次测量（`L13A_TW_PROBE=1`，HEAD `4104d532`）

探针（`TwProbeEntry`，默认关）在声明收尾打印派发点：排序候选集、收集序首个、最终接收者
类型、两候选的一阶实例匹配数、头部 meta 的求解形态。53 个示例文件（`hdl_l13a_examples_gate`
的 49 + 4 个附加）+ `cargo test --lib` 1088 条实测：

| 观测 | 结果 |
|---|---|
| 多候选 + 不可判定接收者的派发点总数 | **2**，全部在 `examples/hdl_ripple_adder.typort` |
| 位置 | `decl=evalCarryEq`（`||`）、`decl=rippleExprEval`（`^`） |
| 收集序首个候选 | 恰是最终类型匹配者（`chosen_match=1`）——所以旧代码 Ok 是靠收集序 |
| 排序首个候选 | **不匹配**最终类型（`sorted_match=0`）——直接排序会换错的候选 |
| 头部 meta 求解形态 | `solved:Lam`（type-level lambda），最终 `force` 到 `Sum(Boolean)` |
| `cargo test --lib` 内的派发点 | 0 条 |
| core prelude 的歧义方法名 | 有（如 `Ordering.pick[T]`），但只在用户程序的 flex 接收者上才触发 |

头部 meta 是 `solved:Lam` 这一点很关键：接收者 meta 的解析经常是**链式/延迟**的
（`m := ?A` 再 `?A := …`，甚至类型层 lambda），不是一次直接 `overwrite_meta`；
这也是「按 meta 写点挂 pending 完成钩子」在实测上不可靠的依据之一（见 §3）。

## 3. 为什么没有落 pending term / 析取约束

原先设想的三条路径（延迟候选集合 / 析取约束 / 延迟合成项）在 L13a 的精化结构里都撞上同一类
硬约束。按任务约定「若 pending 状态无法在每条路径上完成，则不落、改记实测与计划」，
这里记录排掉 pending term 的具体理由（每一条都能在代码里指到位置）：

1. **占位项的类型会被立刻消费**：`Raw::App` 在函数类型不是 Π 时，先做 `.apply` 兜底试探
   （把占位项当接收者再投影一次 —— 递归），再 `unify(Pi(?a,?b), tty)`（`elaboration.rs` 的 App 臂）。
   也就是说占位 meta 还没等到接收者解出，就先被当成函数类型约束掉了。
2. **完成钩子无处可挂**：唯一能挂的写点是 `overwrite_meta`，但接收者 meta 常经别名链解析
   （实测头部 `solved:Lam`），`force` 是 `&self`（不能再入精化），而完成动作本身要跑
   `trait_wrap`/`insert`/trait 求解（需要 `&mut self` + `Cxt` + 可能再入 `unify`）。
3. **完成失败无处返回**：完成若发生在 `unify` 栈里，`unify_catch` 的错误通道不承载「派发重做失败」；
   而占位 `Tm::Meta` 已嵌进外层 Tm，`struct_eq` 按 meta id 比较（`struct_eq.rs:275`），仓库没有 zonk pass
   会在使用点把已解 meta 展开并改写项。
4. **生命周期/回滚面太大**：`Infer::clone`（canonical quickfix 的 iddfs 搜索）会清空瞬态、
   prelude 状态被跨轮缓存（`L13aPreludeState`）、`check_globals_restore` **故意保留**
   `CheckIssues`/`ModuleSigs`、`meta_restore` 不覆盖新旁表。pending 表必须同时进
   `MetaSnapshot` / `Clone` / 每 decl 作用域，并覆盖失败 unify 回滚与 LSP 多错继续——任一路径漏掉
   就是「半解决方案」，会把未完成的占位项留给后续声明。

因此实际落的是**路径 2 的搜索实现**：把「选哪个候选」变成「枚举 + 完整验证」，
不需要越出 `Decl::Def` 的精化边界，也不引入任何跨声明的 pending 状态。

## 4. 机制：确定性候选搜索

### 4.1 触发与候选序

`trait_wrap` 在 `!recv_decidable && traits.len() > 1 && self.def_search.is_some()` 时：

- 先按 trait 名 `sort`（候选序只由名字决定 ⇒ 与收集顺序/注册顺序无关）；
- 由 `DefSearch::choose` 给出**本次尝试**在该派发点采用哪个候选（站按出现序编号）；
- 选中的候选照原下游路径合成派发项 —— 即「不猜类型，但可以为一次尝试选择候选」。

不在搜索上下文时（`def_search` 为 `None`，见 §5-1），保留旧的收集序行为：
那是没有 def 级回滚点的上下文，硬排序只会把「靠收集序偶然正确」变成「一定错」。

### 4.2 入口（保守预扫描）

`infer_owned_inner` 对 `Decl::Def` 先做保守预扫描：body 里是否出现「被 ≥2 个 trait 声明的方法名」。
这是歧义的**必要条件**（一个派发点必然来自某个被多 trait 声明的方法名），因此不会漏；
命中则进入搜索路径，未命中的普通 def 不付任何语义成本（只剩一趟 AST 遍历）。
歧义名集合按 `trait_table_gen` 缓存；任何 `TraitDecl` 插入后 `gen += 1` 使缓存失效
（目前唯一插入点是 TraitDecl 臂，注释已标为不变量）。

### 4.3 尝试 / 回滚 / 胜出

`Infer::infer_def_with_search` 对同一个 `Decl::Def` 反复跑**完整一轮精化**（含收尾登记）：

- 每次尝试前取 `DefAttemptSnap`：`meta_snapshot()`（O(1) undo-log 水位）、`mutable_map` 整表快照、
  `accumulated_errors` / `hover_table` / `completion_table` / `inlay_hint_table` / `println_spans` 水位；
- 失败后 `def_attempt_restore`：`meta_restore`、全局表整表回填、诊断/观察面水位截断、
  unify fuel / match 预算 / `unify_kind` 重置、`trait_solver.clean()`、`meta_expanding` 清空、
  `binding_name`/`out_hint` 复位；
- decl 表隔离靠 `cxt.clone()` 的 COW：尝试内第一次 `decl_insert_mut`（递归占位）才会 `Rc::make_mut`
  出新表，失败尝试的占位写不进外层 `cxt`，通过的那次尝试返回它自己那份表；
- 第一个完整通过的尝试胜出（它的项被完整类型检查验证过：接收者类型必然与该候选相容）；
- 枚举穷尽或超 `DEF_SEARCH_MAX_ATTEMPTS = 8` 时，报**第 1 次尝试**的错误（规范序首个候选），
  绝不静默接受某个候选；
- `DefSearch::advance` 是深度优先：把最后站点的候选换到下一个；该站点枚举完则回退一层，
  更深站点在下次尝试里重新从首个候选枚举（枚举序见 `test_def_search_dfs_*`）。

### 4.4 为什么这是「类型正确」而不是「赌」

被接受的项来自一次**完整通过**的 def 精化；失败尝试的结论（包括它解出的 meta、写下的全局状态、
观察面条目）在重跑前被整体撤销。候选只按 trait 名排序枚举，因此结果与注册/收集顺序无关；
若多个候选都能让 def 通过，则取字典序首个——这是在「都能通过」的等价类里的规范选择，
而不是对未解类型下注。

## 5. 残差与边界（诚实记录）

1. **作用域**：只有 `Decl::Def` 体进入搜索。顶层 `println` 实参、class Phase A 类型探测、
   enum 宇宙预扫描等上下文没有 def 级回滚点，仍是旧收集序。实测 corpus 中这些上下文**没有**
   多候选不可判定派发点；若未来出现，需要为对应驱动加回滚点（不是改选择规则）。
2. **重放假设**：每次尝试重跑整个 def（含声明期检查与登记期求值）。可重放的前提是声明期副作用
   都落在 `mutable_map`（尝试快照整表恢复），以及 0 参 effectful def 走 `def_replay_body` 延后。
   若未来新增在 check 期直接写**进程外**状态（文件/环境）的 builtin 且不延后，重试会重放该副作用。
   当前 corpus 无此情形（ripple 的两个重试 def 都是纯证明项）。
3. **预扫描保守**：命中的普通 def 多付一次 body 克隆（AST）+ 每次尝试一次全局表快照；
   未命中的 def 只付一趟 AST 遍历。实测见 §6.3。
4. **缓存失效不变量**：任何向 `trait_definition` 插入的代码都必须 `trait_table_gen += 1` 并清缓存；
   漏掉只会让某些 def 不进入搜索（行为退回旧收集序），不会产生错误类型，但会重新引入顺序相关。
5. **跨 def**：接收者 meta 若在本 def 内始终未解，搜索取规范序里**能通过本 def** 的那个候选；
   之后别的 def 再撞类型错不会回头重试本 def（per-decl 精化的设计边界）。要彻底解决跨 def 歧义
   仍需 §3 的 pending dispatch（届时可直接复用 `DefSearch` 的确定序候选枚举）。
6. **预算**：8 次尝试；多派发点组合最坏 2^k。超预算按第 1 次错误报（确定、诚实，不静默接受）。

## 6. 验证

### 6.1 门禁

| 门禁 | 本轮实测 |
|---|---|
| 共享树 `cargo build --release --features l13a --bin l13a` | exit 0 |
| 共享树 4 条新单测（`test_undecidable_receiver*` / `test_def_search_dfs*`） | 4 passed / 0 failed |
| 隔离 worktree（同一代码、HEAD prelude）53 个示例文件 | 53/53 Ok（含 `hdl_ripple_adder`） |
| `hdl_ripple_adder` stdout vs HEAD baseline | SHA256 相同（`12EAAC63…C95682`） |
| HEAD 基线 `cargo test --lib` | 1088 passed / 0 failed / 13 ignored |
| 完整 `cargo test --lib` / `cargo test --tests` / examples gate / coverage | 由 lead 权威轮执行（本分支未留未完成项） |

### 6.2 行为证据

- `examples/hdl_ripple_adder.typort` 的 stdout 与 HEAD 逐字节一致（两个派发点各自重试一次后通过）；
- 新单测（`tests.rs`）：
  - `test_undecidable_receiver_dispatch_is_order_independent`：同一程序两种 `impl` 声明顺序，
    输出逐字节一致（候选按名字枚举，修复前由收集序决定成败）；
  - `test_undecidable_receiver_dispatch_exhaustion_is_deterministic_error`：所有候选都被反驳时
    报规范序首个尝试的错误，两次运行文案一致；
  - `test_undecidable_receiver_failed_attempts_leave_no_diagnostics`：**有失败尝试**的程序与
    「只有胜出候选」的程序，在 goal 区域内的 hover / inlay / CheckIssues / println 逐条相同
    （回滚不漏诊断/观察面条目）；
  - `test_def_search_dfs_enumeration_is_deterministic_and_exhaustive`：DFS 枚举序与穷尽语义。

### 6.3 release 性能（A/B 交错，min/median of 9，PEAK 见下）

A/B 交错（同一 HEAD prelude、release `l13a` bin、`> out` 后按 stdout SHA 校验一致），机器当时被 3 个并发
cargo/test 进程占满（绝对值被抬到约 2×，百分比的噪声相应变大；min-of-5 / median-of-5，ms）：

| 负载 | base min/med | new min/med | min 变化 | med 变化 | stdout |
|---|---:|---:|---:|---:|---|
| `examples/hdl/06-select-cat` | 2538 / 2892 | 2693 / 2976 | **+6.1%** | +2.9% | 相同 |
| `examples/hdl/18-utils` | 5438 / 6267 | 5918 / 6195 | **+8.8%** | −1.1% | 相同 |

结论与后续：min-of-N 显示个位数百分比开销（保守预扫描 AST 遍历 + 每个「预扫描命中」def 的 body 克隆与
一次全局表快照；未命中的 def 只有遍历）。median 在负载噪声内。**这超过约定的 3% min 阈值，故如实上报而非
静默接受**；已记录三条不改变语义的优化方向（复用 Def 臂已有的 body 克隆、把全局表快照移到首次派发点、
收紧预扫描的保守条件），但需要在安静机器上重新测量后再决定。

## 7. 探针

`L13A_TW_PROBE=1` 保留（`TwProbeEntry` + `Infer::tw_probe`）：在声明收尾打印
「派发点 / 排序候选 / 选中的收集序首个 / 最终接收者 / 两候选匹配数 / 头部 meta 形态 / decl 成败」。
只打印、不改任何判定，默认关（零成本：`LazyLock` + 一次 false 分支）。
复现本次测量：

```text
$env:L13A_TW_PROBE='1'
target\release\l13a.exe check examples\hdl_ripple_adder.typort --full-prelude 2> probe.txt
```

## 8. 与旧修复的关系

- `6c7ffed1` 引入的 `recv_decidable` 选择保留：可判定接收者的「排序 + 适用性」选择不变；
  `trait_wrap` 里旧的「不可判定必须保留收集序」注释已改写为「def 体内候选搜索 / 非 def 上下文残留」。
- 旧的 `docs/l13a-review-fixes-2026-12-25.md` §5/§5.1 的结论（「确定性排序不得用于不可判定接收者」）
  只对「没有完整验证」的排序成立；本机制下排序 + 重试验证取代了它。
