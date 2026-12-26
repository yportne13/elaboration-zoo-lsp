# L13a review 修复与 release 性能实测记录（2026-12-25）

> 执行环境：独立 git worktree `C:\ezl-wt-review`（分支 `fix/l13a-review`，基于主线 `11187c94` 切出），
> 独立 target 目录 `C:\ezl-target-review` / 独立盘目录，全程未修改主仓工作树、未与主线争抢 target 锁。
> 性能测试全部使用 **release** 构建（`opt-level=3`、`lto=true`、`codegen-units=1`），
> A/B 交错多轮（每轮交替先后手）测量：wall time（进程启动到退出）与 Windows `GetProcessMemoryInfo`
> 的 `PeakWorkingSetSize`（峰值工作集 RSS），并校验每次运行 stdout 的 SHA-256 与 exit code。

## 1. 正确性修复与实测复现证据

| # | 问题（根因） | 修前复现结果 | 修法 | 回归测试 |
|---|---|---|---|---|
| C1 | 顶层宏 `p_top` 递归展开漏挂 `MacroDepthGuard`（`p_raw`/`p_decl` 有，`p_top` 没有），且 `MacroFragment::Name` 递归无守卫；超限时错误被多规则 fallback 吞掉、顶层仍返回 Ok | `macro_rules m { () => { m } }` + `m`：进程 3 秒不退出，工作集 >625 MB（另测 1 s 内涨到 ~1 GB），LSP parse 无 `catch_unwind` 直接挂死 worker | `p_top` 与 `MacroFragment::Name` 接 `MacroDepthGuard`；新增线程级 `MACRO_DEPTH_EXHAUSTED` 标志穿透多规则 fallback，顶层诚实返回 `macro expansion too deep (limit 256)`；LSP `parser_with_macros_full` 包入 `catch_unwind` | `review_top_level_macro_recursion_is_bounded` |
| C2 | `infer_expr` 的 `.apply` 兜底失败时裸 `meta.truncate` 而不回滚 `meta_undo` | 真实 `MyAp` trait + 非函数局部 `v[u]` 触发后，`meta_undo` 残留悬空下标 `[2246, 2247]`（`meta.len()=2246`），后续 `meta_restore` 执行 `self.meta[i] = old` 越界 panic，或覆写被复用的无关 meta 槽 | 改用 `meta_snapshot()` / `meta_restore(snap)` 并恢复 `unify_kind` | `review_apply_real_branch_leaves_dangling_undo` |
| C3 | `SumCase` 合一：仅检查未限定 `case_name`；`typ` 为 `VSub` 时 `if let (Val::Sum, Val::Sum)` 不命中跳过家族检查；`zip` 不查长度丢尾部字段 | 直接驱动 `Infer::unify`：`VSub(E1.c)`（0 字段）与 `E2.c`（1 字段）判 `Ok(())`；同家族 1 字段与 2 字段也判相等 | 两侧 `typ` 先 `force` 到 `Val::Sum`，强制 `na.data == nb.data` 且 `datas.len()` 相等；`typ` 非 Sum 保守报 `Undecided` | `review_sumcase_vsub_does_not_equate_distinct_constructors` |
| C4 | 特化模式 occurs 漏检闭包 env：`val_mentions_lvl` 跳过 `Lam`/`Pi` 闭包，且 `check_transitive_occurs` 前置条件只查 `mentions_any_solved`（首次解 x 时 x 尚不在 acc） | 直接构造 `x := Lam(env=[Rigid(x)], body=Var(1))`：返回 `Ok(())` 且 `spec.acc` 写入自引用解 | `val_mentions_lvl` 遍历 `Lam`/`Pi` 的 env（及 `Pi` domain）；`check_transitive_occurs` 前置条件加 `!val_mentions_lvl(v, x)`。孪生同步：`occurs_transitive` 预算 2048→65536、耗尽改为 fail-closed（拒绝解而非放行环），`val_mentions_lvl` 扫闭包 env | `review_occurs_closure_env_captures_target_rigid` |
| C5 | `binding_name` 在 `check` 的 `Raw::Let` 中 `?` 早退时泄漏，污染后续隐式 `BindingName` 合成（直接生成字符串字面量，不进 unsolved meta 检查） | 外层 `binding_name = Some("outer")`，检查一个体含未定义变量的 `let leaky` 失败后，`binding_name` 残留 `"leaky"` | RAII `BnRestore` guard 在所有退出路径（含 panic/`?`）恢复旧值 | `review_binding_name_restored_after_failed_let` |
| C6 | `TraitDecl`/`ImplDecl` 在检查字典 def 前写 `trait_solver.class_instances` 与 trait 表，失败后 LSP 多错继续模式留下幽灵实例/半个 trait | 失败的 `impl Greet2 for Boolean { def greet2: Nat = true }` 后，`Greet2` 实例数从 0 变 1，但字典 def 未登记进 decl 表 | `TraitSideSnapshot` 在 `infer_owned` 捕获相关键，`TraitDecl`/`ImplDecl` 失败时精确回滚 `class_instances`、实例键与四张 trait 表 | `review_failed_impl_does_not_register_ghost_instance` |
| C7 | 失败 `match` 分支体检查后保留其部分 meta 解（失败臂 Tm 已丢弃）与 enum 宇宙估值预扫描失败残留部分 meta | 机制追踪：后续臂/后续 decl 共享的隐参 meta 可能被前序失败尝试写脏 | 失败分支体（Tm 已丢弃）与 enum 宇宙预扫描用 `meta_snapshot`/`meta_restore` 包裹（保留 `unify_kind`）；注意：模式走查/可达性探测本身有意保留部分 meta 解（见 §3 未采纳项） | 由全套 pattern/coverage 测试守住 |
| C8 | `comb_cycles` 只枚举经过最小下标节点的环：若该节点的环被豁免，同一 SCC 内不经过该节点的真实组合环被漏报；兜底 `reported.is_empty() && (cycles.is_empty() || cut_short)` 也不触发 | 边表 `A\|B\|\|c`、`B\|A\|\|!c`、`C\|B\|\|x`、`B\|C\|\|y`（`A` 为下标 0）：`A→B→A` 因 `c`/`!c` 豁免，`B→C→B` 被静默漏掉，零告警 | SCC 内按节点顺序、仅从 `w >= start` 的子图出发枚举（每个环锚定其最小下标节点，既去重又覆盖不经过全局最小节点的环）；兜底条件改为 `reported.is_empty()` | `review_comb_cycles_exempt_start_ring_does_not_hide_other_ring`（命令行复现修前无告警、修后输出 HDL030 `B -> C -> B`） |
| C9 | LSP `l13a_macros` 全局宏表跨文件泄漏：未导入文件 A 的导出宏可在 B 使用；A 删除/改名/关闭/parse 失败后旧宏永不清理；`l13a_macros` 在检查 `parsed` 之前合入导出 | `Backend` L13a 测试：A 写 `#[macro_export] macro_rules leakM ...`，B 未 import 却直接使用 `leakM` —— B 的 `diags = []`（无报错） | L13a 不支持跨文件 import，LSP 解析用户文件的宏可见域对齐 CLI `run_with_list`：**仅 prelude 宏 + 当前文件自身宏**；不再把用户文件 export 合进全进程 `l13a_macros` | `l13a_engine_macro_exports_do_not_leak_to_unrelated_or_closed_files` |
| C10 | `splice_transcriber` `Group` 用 `max(len)` 算重复次数，与 `MacroTranscriber::replace` Group 的「任一引用元变量零捕获则 0 次」规则不一致 | 混合 `$e`（1 次）与零匹配 `$v`（0 次）时报「捕获数不一致」错误 | `splice_transcriber` 采用与 `replace` 相同的零捕获判据（核对 `used` 名字数与捕获表项数） | 由 `calc`/HDL 宏测试覆盖 |
| C11 | 无界递归渲染栈溢出风险（`raw_pretty::go`、`sum_head_name`、`pretty_pattern`、`prepend_pattern_ns`） | 超深 `Pi`/`App`/嵌套 pattern 源码在错误渲染/hover 时爆栈（渲染路径部分不在 `catch_unwind` 内） | 加上有界深度上限（raw 2048 / pattern 1024 / App 链 4096），超限输出省略标记而非递归至栈溢出 | 由既有 pretty 测试 + 代码审查保证 |

## 2. 验证结果

- 全量 lib 测试（`cargo test --lib --features l13a`）：见最终复测数字（正确性修复完成后 1088 passed / 0 failed）。
- `cargo check --lib --features l12-twin`：通过（孪生同步 occurs 修复后验证）。
- 全量 A 组示例（`probe_all_examples_full_prelude`）：32/32 passed。
- release 二进制对 31 个代表 HDL/证明示例的 stdout 逐字节对比：正确性修复后 **31/31 完全一致**。

## 3. 尝试过但未采纳的正确性改动（诚实记录，含实测原因）

1. **全局原子化 `unify`（失败一律 `meta_restore` 回滚部分 meta 解）——未采纳**：
   改动后全部 1088 条 lib 单测虽然全绿，但 release 下 6 个 HDL 示例（`02-arithmetic`、`06-select-cat`、`16-counter`、
   `22-widthadapter`、`24-verilog-practice`、`28-hdl-completion`）输出从干净 Verilog 退化为 >110 KB 含未解 `?w`/`BindingName` meta 的未归约串。
   用临时 trace 定位到：Flex 解出 `?m` 后 `solve_multi_trait` 返回 Err，以及 `Sum` 参数槽先解出宽度 meta（`UInt[16]`）再在后续槽失败——
   L13a 现有的 `solve_trait` best-effort pin-unify（`unification.rs:1042` 注释明写重求值依赖本轮解出的宽度 meta）与部分模式/插入路径**语义上依赖失败 unify 留下的部分解**。
   因此只保留作用域明确、已验证 31/31 示例输出逐字节不变的局部回滚（`.apply` 兜底、宇宙预扫描、失败分支体、trait 声明失败），不强行改全局合一语义。
2. **`typeclass` out-hint 过滤空集后不保留未过滤实例——未采纳**：改为严格保留空集后立即导致 prelude `hdl-misc-io` 装载失败
   （`decoderValueUInt`: `priorityMux ... has no object into`）。回退为原行为，仅把 `trait_wrap` 的候选遍历从 `FxHashMap` 随机哈希序改为按 trait 名排序的确定顺序（消除同方法名多 trait 派发随哈希种子漂移的不确定性，示例输出不变）。
3. **`get_global` 未知 key 的 String 宽松合一（L06 沿袭的动态逃逸舱口）——保留原状**：`get_global "K"` 在 decl 表无同名登记时返回卡住的 `Val::Prim`，
   `loose_string` 允许其与 `String` 合一。属历史显式设计，未改动；在此记录其边界：类型写 `String` 时若全局键尚未 `create_global`，运行时会打印卡住的 `get_global K` 而非字符串值。
## 4. 性能与内存实测（Release A/B）

### 4.1 口径

- 工具链：`1.98.1` MSVC；release profile 为仓库默认（`opt-level=3`、`lto=true`、`codegen-units=1`）。
- 基准二进制（在正确性修复完成后、任何性能改动前冻结）：`l13a_cfix.exe`（其相对原始 HEAD 的额外开销已单独测过，仅 +1%~2%）。
- 对比方法：Python `subprocess` 独立进程逐次启动；每轮对同一负载先后运行 A、B，奇偶轮交换先后手（消除缓存预热/系统漂移偏置）；
  峰值内存用 `psapi.GetProcessMemoryInfo(PeakWorkingSetSize)`（进程句柄在 `WaitForExit` 后仍有效读取峰值工作集）。
- 校验：所有配对运行的 stdout SHA-256 全同（`sha_eq=True`），exit code 两侧一致。
- 抗干扰说明：测试期间主线也在持续跑它的 `cargo test --tests` / 重负载测试进程，若被调度抢占，整批 wall 时间会同时抬高 3–5×。
  因此下表主表采用**无主线抢占窗口**的交错 min/median（P1–P5 逐批对比中受背景负载影响的已如实标注）；有背景负载时对比方向相同，仅绝对值同时放大。

### 4.2 每个性能修复批次的前后对比（各自对照上一批次二进制，交错 9 轮 min-of-9 / min RSS）

| 批次 | 改动内容（提交） | 关键指标（修前 → 修后） |
|---|---|---|
| P1 | `infer_owned` 的入口快照改为不持有源 `decl` Rc（`scope_clone_detached_decl`），消除 `decl_insert_mut` 每次 `Rc::make_mut` 的全表 COW（`edd543a4`） | 全量 prelude 空文件 756.6 → **708.0 ms**（−6.4%）；01-basics 821.8 → 767.3 ms；adder_proof 971.7 → 908.6 ms（RSS 308.8 → 309.3 MB） |
| P2 | `DeclEntry` 增加 `OnceCell<bool>` 自引用缓存（`force`/`simpl_decl`/`unify` 不再每次展开全树扫 `Tm`）；`simpl_decl` 共享未冻结条目的原 `Rc<DeclEntry>`，`simpl_cache` 用 `Rc` 跨克隆共享并限长 8（`a02493a4`） | 全量 prelude 714.8 → **621.9 ms**（−13.0%）；adder_proof 898.8 → **756.2 ms**（−15.9%，峰值 RSS 309.3 → **293.7 MB**，−15.6 MB）；`hdl_printer_subset_proof` 7129 → **5949 ms**（−16.5%），峰值 RSS **3172 → 2954 MB**（−218 MB） |
| P3 | `Subst::lookup_hit`/`has` 引用遍历去掉逐节点 Rc clone；`frcs` 裸 Rigid 空 spine 提前返回；prim 元数预判跳过未够元数的 `Vec` 构建；`L13A_UNIFY_DBG` LazyLock；`meta_expanding` O(1) LIFO pop（`ac5ef18e`） | 18-utils 1226.2 → **1203.5 ms**（−1.8%）；20-misc 1149.2 → 1136.4 ms；其余负载持平或略好（全在 1% 噪声级），stdout SHA 全同，RSS 不变 |
| P4 | `close_meta_ty` 改为 `&Tm` 借用 + 预计算 `kept_before` 前缀和（去掉 `quoted.clone()` 深拷贝与 Var 的 O(L) 计数）；`subst_cxt` 跳过宇宙 `Type n` 绑定（`a09e1638`） | 全量 prelude 617.4 → **608.7 ms**；adder_proof 754.2 → 741.8 ms；theorem_proving 635.1 → 623.3 ms；typeclass_complex 625.5 → 618.9 ms；大证明负载持平 |
| P5 | typeclass 实例匹配 `SmallSubst`（8 槽内联无堆分配，替代每候选 `FxHashMap<u32, Val>` 堆分配）；`Synth` 自定义 `Clone` 不再深拷瞬态求解栈；`CheckIssues` 原地查重/追加 + `drain_check_issues` 只切后缀不整串 clone（`e0a0d6af`） | 主线当时正跑满核测试（background load 100%），单轮波动大；min-of-9 下 `printer_subset_proof` 6451 → 6256 ms，typeclass_complex 637 → 631 ms，内存持平（−0.2~−0.5 MB），stdout SHA 全同 |
| P6/P7 | `trait_definition`/`trait_out_param`/`trait_assoc`/`trait_supertraits` 用 `Rc<FxHashMap>` 包裹（`Infer::clone` 共享 prelude 表而非深拷全部 `Raw` AST）；def 收尾清理已解洞的 `meta_search` 名字表快照；LSP 用 `take_lsp_surface` move 出快照 Vec 并把 prelude 定义名旁表提取为全进程共享一份 `l13a_prelude_defs`（消除每文件每次按键重复拷贝几千条 prelude 名字符串） | 进程内 LSP `Backend::process_file` 反复触发同一文件分析（`src/bin/l13a-lsp-bench.rs`，n=20~30）：峰值 RSS 在 `adder_proof` 347 → **342 MB**（−5 MB），`07-registers` 311 → **309 MB**（−2 MB）；per-kick min 在干净交替轮为 `07-registers` 676/633/645 ms、`adder_proof` 1094/1054/1032 ms（与 P4 基线同量级或略好） |

### 4.3 端到端总账（原始 HEAD `11187c94` 二进制 vs 全部性能修复后二进制，干净窗口交错 9 轮）

统一用**全部改动前**的原始基线 `l13a_base.exe` 与最终 `l13a_p7.exe` 交错对比（min-of-9 / median-of-9 ms，峰值 RSS MB）：

| 负载（全量 prelude） | 修前 min / med (ms) | 修后 min / med (ms) | min 时间变化 | 峰值 RSS (MB) 前 → 后 | stdout 一致性 |
|---|---:|---:|---:|---:|---|
| 最小合法文件 `println 1`（全量 prelude 装载，exit 0） | 721.4 / 736.4 | **607.1 / 613.4** | **−15.8%** | 261.8 → 261.2 | 一致 |
| 最小合法文件 `println 1`（core prelude，exit 0） | 41.9 / 42.5 | **40.1 / 40.5** | **−4.3%** | 17.7 → 17.4 | 一致 |
| `hdl/01-basics` | 789.3 / 798.6 | **669.8 / 674.3** | **−15.2%** | 265.0 → 264.8 | 一致 |
| `hdl/18-utils` | 1314.9 / 1324.0 | **1185.1 / 1190.3** | **−9.9%** | 275.8 → 276.0 | 一致 |
| `hdl/20-misc` | 1257.8 / 1266.2 | **1115.9 / 1121.4** | **−11.3%** | 276.5 → 278.3（+0.6%，波动内） | 一致 |
| `theorem_proving` | 758.1 / 765.1 | **622.0 / 629.4** | **−17.9%** | 269.3 → **265.4** | 一致 |
| `adder_proof` | 909.5 / 924.5 | **741.6 / 745.1** | **−18.4%** | 309.2 → **293.9**（−15.3 MB） | 一致 |
| `typeclass_complex` | 727.3 / 734.8 | **614.9 / 618.8** | **−15.4%** | 263.0 → 262.8 | 一致 |
| `hdl_printer_subset_proof`（重证明负载，5 轮交错） | 6973.5 / 7040.4 | **5911.7 / 5963.8** | **−15.2%** | 3174.8 → **2953.9**（**−220.9 MB**） | 一致（SHA `3a1ecc72cd17310e`） |

补充说明：早期发现 `hdl_ripple_adder.typort` 在原始 HEAD 基线二进制上就是 `exit=1`（对照组与实验组 exit/stdout 逐字节一致），性能对比以同代码负载为准，不把它列为通过用例。

## 5. 复现与合并信息

- 分支：`fix/l13a-review`（worktree 路径 `C:\ezl-wt-review`）。
- 基于主线提交 `11187c94` 切出；主线此后新增提交只改了 `src/prelude` / `examples` / `docs` 等，未触碰 `src/L13a_hybrid` 与 `src/lib.rs`（`git diff --stat 11187c94 master -- src/L13a_hybrid src/lib.rs` 为空），合回主线无文件级冲突。
- 复测命令：
  ```powershell
  $env:CARGO_TARGET_DIR='C:\ezl-target-review'   # 独立 target 目录，避免碰主仓 target 锁
  cargo test --lib --features l13a -- --test-threads=10   # 1088 passed / 0 failed / 13 ignored
  cargo test --lib --features l13a probe_all_examples_full_prelude -- --ignored  # 32/32
  cargo check --lib --features l12-twin                       # 孪生编译检查
  cargo build --release --features l13a --bin l13a --bin l13a-lsp-bench
  ```
## 5. merge 后主线复核（2026-12-26，main 上实测）

合并到主线（HEAD 含 `0fd8c389`）后，在主线工作树复跑全量门禁，发现**一处真实回归**并已回退：

| 项 | 结论 |
|---|---|
| 现象 | `cargo test --tests` 在 `hdl_l13a_examples_gate` 失败：`examples/hdl_ripple_adder.typort` 报 `can't unify Bool == Boolean`（其后 20+ 条 `name not in scope` 是级联）；3/3 可复现 |
| 定位 | 二分到本分支的 `ece503ff`；再按 hunk 回退，命中 `elaboration.rs` 中「`trait_wrap` 候选遍历改为按 trait 名排序」这一处（回退该处后例子恢复 Ok） |
| 机制 | 该循环把所有声明了同名方法的 trait 收集到 `traits`，后续按收集顺序取第一个可解候选；**候选是否与接收者类型相符没有被逐一验证**。哈希序下 ripple_adder 恰好先取到可用候选；按 trait 名排序后先取到不适用候选，最终在隐式 `Into`/`And` 解析处爆发 `Bool == Boolean`。这不是排序本身错，而是「首个候选直接用」的既存缺陷被确定性顺序暴露 |
| 处置 | 暂**回退排序**（保留原哈希序），使主线恢复绿；**确定性顺序必须与「逐候选验证/回溯」一起做**，单改顺序不安全。已在 `elaboration.rs` 该处写明原因，回归由 `hdl_l13a_examples_gate`（含 ripple_adder）钉住 |
| 复核口径 | 回退后：examples gate 49/49 Ok；`cargo test --lib` 1088 passed / 0 failed / 13 ignored；HDL 侧 `l13a_param_width_tests` 3/3、`hdl_core_coverage_tests` CORE 25 / FALLBACK 0 / SKIP 3 不受影响 |


### 5.1 修法（已落地，替换上面的临时回退）

根因不是「排序错」，而是「候选顺序被当成语义」：`trait_wrap` 收集所有声明了同名方法的
trait 之后取收集到的第一个。修复分两层（`elaboration.rs`）：

1. **候选选择**：接收者类型**可判定**（`Val::Sum` / `SumCase`）且多候选时，先按 trait 名排序
   （消除顺序漂移），再取第一个 `trait_solver.receiver_match_count > 0` 的候选（与观察面补全
   同一实例匹配谓词）。
2. **未判定接收者（`Flex`/`Pi`）保持原收集顺序**：实测 `||` 的 Flex 接收者在
   `$inherent Bool` 与 `$inherent$Boolean#0` 上**都报匹配 1**，实例匹配对未解 meta 没有区分力；
   此时按名排序会强制先选 `$inherent Bool`，把「等元随后才解成 `Boolean`」的程序判死
   （`examples/hdl_ripple_adder.typort` 的 `can't unify Bool == Boolean` 就是这一支）。
   未判定情形必须保留旧的「先留一个、后续合一钉住」行为，确定性排序只对可判定接收者生效。

回归钉：`hdl_l13a_examples_gate`（含 ripple_adder）连跑两次 Ok；另配 `cargo test --lib` 的
`review_binding_name_restored_after_failed_let`（`let` 绑定名恢复）。

> **遗留（已单独记录）**：§5.1 第 2 条的「未判定接收者保留原顺序」是**妥协**而非根治。
> `$inherent` 实例匹配对未解 meta 没有区分力（实测两个候选都报 1），候选选择的正确性取决于
> 之后才解出的类型；要全场景确定性必须先做 **deferred dispatch**。设计、证据与建议顺序见
> `docs/l13a-deferred-dispatch.md`。

### 5.2 `binding_name` 的恢复改为安全写法


C5 用 `struct BnRestore(*mut Option<SmolStr>, …)` + `Drop` 里 `unsafe { *ptr = … }` 恢复
`binding_name`（为了在体内调用 `&mut self` 又不触发借用冲突）。对 `&mut self` 的别名写指针是
UB 边缘写法；改为把 `Raw::Let` 的检查体整体抽成 `Infer::check_let`：

```rust
(Raw::Let(x, a, t, u), a_prime) => {
    let saved_bn = self.binding_name.replace(x.data.clone());
    let res = self.check_let(cxt, x, a, t, u, a_prime);
    self.binding_name = saved_bn;
    res
}
```

借用天然结束，无 `unsafe`。panic 路径不再恢复（infer 每文件一份，panic 已终止该文件
elaboration，不污染后续声明）；正常路径语义与旧 guard 完全一致。
> 教训（与本次分支自己的 §9.7a 同源）：**只跑 lib 与自选示例不足以判绿**——integration 的
> `hdl_l13a_examples_gate` 覆盖 49 个示例，是这类跨文件/跨引擎口径回归的第一道闸。
