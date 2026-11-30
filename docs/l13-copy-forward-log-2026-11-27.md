# L13 复制前移移植日志（2026-11-27）

> 口径与作业书见 [l13-copy-forward-plan-2026-11-27.md](l13-copy-forward-plan-2026-11-27.md)。
> 本文件按阶段（P0–P6）记录**每一批实际改动**、判定分类（C1–C4）、实测门禁数字，
> 以及「为什么某块没按 L12 文本改」。数字全部实测，不做计划值。

## P0 · 基线（实测）

| 项 | 命令 | 结果 |
|---|---|---|
| L13 层内 lib | `cargo test --release --lib L13_namespace::` | **625 passed / 13 ignored** |
| 继承账本（基线，未改动时） | `tools/inherit_audit.py` | 921 条目 / identical 185 / changed 370 / missing 366 / `line_keep = 0.5312` |
| 逐文件三向合并 | `tmp/l13_measure_merge.py` | 20 个核心文件、666 冲突块；载体 hunk **143 块 / 7,083 行** |
| 跨层门禁 | `gadt_refine_cross_layer_tests` / `prim_identity_cross_layer` | 265 / 258 |
| examples | `typort check examples/*.typort` | **5/5 exit=0**（逐字节，归一化后全等） |
| 官方 L13 门禁 | `tools/gate_l13.ps1 -Suites parity,twin,hdl042` | **fail=0** |

> 注 1：`typort check` 用 `$env:TYPORT_STACK_MB='1024'`（默认 64 MiB 在 `alu`/`hdl_ops` 会爆栈）。
> 注 2：examples 逐字节比对先归一化 ① `parser/infer/change` 计时行 ② PowerShell `字符: <数字>` 偏移。
> 注 3：`l13_rebase_baseline.ps1 -RefOnly` 的判定行带 `(ref-only)`，复跑必须同一 flag。

## P1 · 低冲突文件（机械继承 + 增量）

| 文件 | L12 → L13 | 判定 | 账本 |
|---|---|---|---|
| `syntax.rs` | 37 → 85 行 | `close_ty` **C1**；`update_at`/`update_by_cxt` **C2** | `close_ty` **identical** |
| `bump_spine_iter/env.rs` | 132 → 147 | 主体 **C1**；`env_collect` **C4** | 文件级 **identical** |
| `bump_spine_iter/spine.rs` | 199 → 245 | 主体 **C1**；`HK_FLEX`/`MetaSnap`/`journal_meta` **C2** | — |
| `bump_spine_iter/unify.rs` | 局部 | `is_prim_application` 走 L12 命名访问点 | — |

**spine.rs 的关键取舍**：L12 的 `HK_PRIM=2` 与 L13 已有的 `HK_FLEX=1` 编号冲突。把 `HK_FLEX` 挪到 **4**
（L13 prim 挂 decl 表、无 `XCell::Prim` 单元），保留 `HK_PRIM` 常量守 L12 常量面。
连带修 `rigid_lvl` 的 `HK_OTHER ⇒ Rigid` 旧口径。

## P2 · 孪生核心回填

### P2-a `bump_spine_iter/struct_eq.rs`（新增文件，L12 274 → L13 316 行）

L12 有、L13 整文件缺失（5 条 `missing-file`）。参考版早有（cherry-pick），孪生侧一份没有 ——
而 L13 孪生是 LSP 默认引擎。L12 全文 + 只改本层值/项表示：

| L12 | L13 | 处置 |
|---|---|---|
| `XCell::VSub` 两臂 | 无 | 删（参考版同款） |
| `XCell::Prim` | 无 | 删 |
| `Match { .., pending }` | 无 pending | 去该比较 |
| `Tm::Sum(..)` 三元 | 四元（+is_trait） | 比 is_trait |
| `SumCase { case_name }` | `{ index, is_trait }` | 比 index + is_trait |
| 无 | `XCell::Nat` / `Call` / `Tm::Call` | 新增三臂 |

接线：`unify.rs` 的 Match/Match 臂按 L12 位置插快路径（**先于**消耗 `match_cmp_budget` 的慢路径）。
账本：`EqBudget`/`struct_{val,tm,env}_eq`/`struct_env_eq_go` **identical**。

## P6 · 门禁口径（本轮 R4 的实质工作）

### 6.1 `gen_allow.py` 的三个口径 bug（逐个实测修掉）

R2 已修「孪生活性」（L13 孪生不是封印镜像）。R4 又挖出三个：

| # | bug | 症状 | 修法 |
|---|---|---|---|
| 1 | `twin_alive` 用 `next_.split("_")[0]` 取章号 | `next_` 是**路径** `src/L13_namespace` → 得到 `"src/L13"`，永远不匹配 `{"L13"}`，L13 全部条目又落回 FROZEN | 新增 `_chapter()` 按最后一段目录名取 |
| 2 | `relocated_to` 把章名当目录 `os.walk(next_)` | 走不到任何文件 → 所有条目都判"本层找不到" | 章名补 `src/` 前缀成路径 |
| 3 | 分类不考虑账本的 `status` 列 | `changed`（条目**存在**、只是改写）与 `missing`（真找不到）同判，把 108 条形态改写全打成"缺口" | `status == "changed"` → **MORPHOSIS** |

修前 / 修后的 `allow-L13.tsv` 分类：

| 结论 | R2 | R3 | R4 |
|---|---:|---:|---:|
| FROZEN | 0 | 0 | **0** |
| REPLACED | 0 | 0 | **4** |
| MORPHOSIS | 0 | 0 | **148** |
| ARCH-DIVERGED | 202 | 192 | **40** |
| FEATURE | 519 | 519 | 519 |

**R4 的 148 MORPHOSIS = 138 换文件 + 10 形态改写**（都实测：`relocated_to` 命中其它文件，
或条目就在本文件里、只是按本层值表示改写）。**40 ARCH-DIVERGED = 真缺口**（同名在本层
任何文件都找不到）。

### 6.3 回归钉：`tests/chain_inheritance.rs::l13_twin_is_not_blanket_frozen`

分类口径连出三个 bug，说明它需要一条**会红的钉子**而不是只靠人眼复核。新增的测试断言
`allow-L13.tsv` 里孪生条目 **一条 FROZEN 都不许有**（且必须有非 FROZEN 分类）。

**负向对照（已实测）**：把 `allow-L13.tsv` 里所有 `ARCH-DIVERGED`/`MORPHOSIS`/`REPLACED`
批量替换成 `FROZEN` 后重跑：

     test l13_twin_is_not_blanket_frozen ... FAILED   ← 钉子按预期变红
     test chain_inheritance_ledgers_hold ... ok
     test allow_lists_are_live_and_justified ... ok

恢复后 3 passed。⇒ 这条钉是**真钉子**，不是"跟着现状一起绿"的装饰。

### 6.2 单列一张「L12 独有机制，不算缺口」的 REPLACED 表（4 条）

`shift_tm_bump` / `prim_eta_quote` / `quote_arg` / `QNoEta` —— 这批是 **L12 的 builtin η 展开**，
依赖 `DeclEntryF::prim_names`（builtin 参数名表）。L13 的 `DeclEntry` **没有该数据面**
（prim 是 `PrimId` 枚举，25 个变体）。

**实测证据**（本轮跑的探针）：

    def f : String -> String -> String = string_concat     → 两引擎都打  string_concat
    def g : String -> String = string_concat "a"           → 两引擎都打  string_concat a

`TYPORT_LSP_ENGINE=reference` 与 `twin` **逐字节一致**。L13 参考版 `quote_inner` 的 `Val::Decl` 臂
不做 η 展开（`quote_sp` 只是结构性 App 拼接）；L12 的 `quote_arm` 才有那段 `prim_names` 分支
（`src/L12_canonical/mod.rs:2043-2062`）。

⇒ 这四条标 **REPLACED**（附证据），而不是留成"待回填的缺口"。

## R5 · 孪生缺口的逐条判定（202 条 → 0 条含糊）

R4 把含糊的 202 条压到 40 条，R5 把剩余 40 条**逐条查过**，全部落到明确口径。
最终 190 条孪生 non-identical 的分布：

| 结论 | 条数 | 含义 |
|---|---:|---|
| FEATURE | 519 | 参考版（非孪生）新增面，与孪生无关 |
| **MORPHOSIS** | **130** | 同名不同形（Span<SmolStr>/4 元 Sum/Nat/Call/index SumCase 的形态改写；条目存在） |
| **RENAMED** | **30** | 改了名：walk_con→walk_pat、prim_reduce→prim_exec、v_to_val→v_to_ref_val…（每条附对应名） |
| **CARRIER** | **26** | σ 载体本身（SubstV/frcs/wrap_sub/…）；移植 = B 档换内核 |
| **REPLACED** | **4** | L12 独有的 builtin η 展开，实测两引擎输出一致 |
| **ARCH-DIVERGED** | **0** | 已经没有「含糊的真缺口」 |
| PATH / RENAME | 6 / 1 | 路径、章名 |

### R5 的做法（为什么能收到 0）

1. **按 status 分档**（R4 已有）：changed = 条目存在 = MORPHOSIS，不进缺口。
2. **加一张 RENAMED_TWINS 表**（30 条，每条都看过两端实现才写）：同名搜索找不到时先查它。
3. **加一张 CARRIER_ITEMS 表**（26 条）：σ 家族单列，与「待办」分开数。
4. **加一张 L12_ONLY_MECHANISMS 表**（4 条，附实测证据）：不是本层要的东西。

### 又修了分类器的两个 bug（都有实测触发）

| # | bug | 触发 | 修法 |
|---|---|---|---|
| 4 | 标识符守卫放在 CARRIER 之前 | Drop for SubEntryV 被剥成 SubEntryV 之前先被非标识符判掉 → 26 条载体全被吞成 MORPHOSIS | 候选名列表按「原样 → <..> for Name → for Name」逐个试，先查 L12_ONLY/CARRIER 再退到标识符判定 |
| 5 | RENAMED 只在名字不同时命中 | 同名但换文件（trait_wrap）走不到 RENAMED | 改成 rn and (rn[0] != base or rn[1])，同名也算（附理由） |

### 本轮唯一的源码改动：globals_src（8 行，L12 → L13）

bump_spine_iter/bench_src.rs 补上 L12 的 globals_src（create_global/change_mutable 重入 prim 负载），
并在 bump_spine_iter.rs 的 pub(crate) use 面加进 globals_src。判定 **C1 继承**；
账本该条目 → identical（identical 205 / missing 349，keep 0.5408）。


## R6 · L12 tests.rs 回灌第二批（P4）

第一批（R0 之前）回灌 22 例（tests/l13_inherited_from_l12.rs）。本轮补第二批：
**tests/l13_inherited_from_l12_b.rs** —— 5 passed / 4 ignored。

### 收件标准（为什么只收 9 条）

L12 tests.rs 的 83 个 #[test] 里，剩下未回灌的 51 条按断言形态分三类：

| 类 | 数量 | 处置 |
|---|---:|---|
| 断言含 Nat::succ(...) / Nat::zero 渲染 | 多数 | **不收**：L13 打 2（known-diff #2），改断言就是掩盖分叉 |
| 断言只查 contains(...) / assert! | 21 | 收下逐条测 |
| 依赖内部表示（Val::/Rc::new/Lvl(） | 少数 | 留作 lib 单测素材，需按 L13 载体重写 |

### 收下的 5 条（全绿）

| L12 用例 | L13 处置 |
|---|---|
| test_ctor_wf_external_ret | 断言原样可用（L13 文案同样含 不是 Foo） |
| test_ctor_wf_param_specialized | 断言改按 L13 措辞（Foo + 参数），验证同一拒绝 |
| test_product_field_err | L13 是 has no object（L12 has no field），断言放宽到 字段名 + 类型名 |
| test_product_vs_plain_enum | 同上 |
| test_shadowed_arm_err | L13 用 unreachable pattern（known-diff #5），按 L13 措辞 |

### 本轮最有价值的产物：4 条 #[ignore] 变成新 known-diff

回灌的价值不只是多几条绿测试 —— **把 L12 当年为具体 bug 写的用例搬到 L13 上跑，于是那些 bug 现形**：

| # | 用例 | L13 实测 | 性质 |
|---|---|---|---|
| 17 | test_get_global_missing_stays_stuck | 报 can't unify（expected: String / find: missing） | **判定层**：L12 保持卡住、L13 当类型错误 |
| 18 | test_occurs_check_transitive_chain | **接受**（L12 报非穷尽） | **判定层**：孪生侧无 occurs_transitive（CARRIER 档） |
| 19 | test_stuck_match_applied_with_outer_binder | **panic**：lvl2ix out of scope（mod.rs:1676） | **崩溃**（LSP 可触发） |
| 20 | test_absurd_nested_pattern_not_missing_coverage | Error 空文案 | **诊断质量**（判定方向一致） |

这四条全部登记进 docs/l07-l13-known-diff.md §2（编号 17–20），并保持 #[ignore] + 显式理由字符串
—— **不删测试、不改 L13 行为**（改 #17/#18 动判定语义，改 #19 要定位层级越界，改 #20 是诊断修复）。

其中 **#19 值得单独立项**：L12 有这个用例这一事实本身说明该 bug在有 L12 血统的版本上已修过，
而 L13（独立血统）仍然 panic。它是本轮唯一一条 **crash 级** 的跨层差异。


## R7 · known-diff #19 定位（P4 回灌暴露的 crash）

R6 的回灌把 L12 的一条用例搬过来直接 panic。本轮把它二分定位到根因，
并写成报告 + 探测器测试（不是记一条 known-diff 就完事）。

### 二分表（全部实测，run(&src, 0) 无 prelude 口径）

| 变体 | 程序要点 | 结果 |
|---|---|---|
| A | pick m（部分应用） | **Ok** |
| B | let p = pick m; p | **Ok** |
| **C** | (pick m) j（完全应用，实参是**变量**） | **panic** |
| D | 单臂 match + 完全应用 | Err（非穷尽，另一条信息） |
| E | 完全应用且分支体**不用** binder | **panic**（⇒ 与用不用 k 无关） |
| F | 完全应用，实参是**常量** (pick m) zero | **Ok** |
| G | 三层应用 ((pick m) j) h | **panic** |

⇒ 触发条件 = **卡住 match（来自参数化 def）被外层以变量实参完全应用**。

### 根因：机制差异，不是忘了修某个小 bug

| | L12 | L13 |
|---|---|---|
| 值层表示 | Val::Match(Rc<Val>, Env, cases, **pending: Vec<(Val,Icit)>**) | Val::Match(_, _, _) —— **无 pending** |
| 应用时 | v_app 先累积进 pending，分支选中后在值层逐个应用 | 项层 splice：App(body, quote_l(u), i) 拼进每个分支体 |
| 后果 | 实参的自由变量保持在调用方上下文 | **实参被引到分支体上下文** → quote 越界 → lvl2ix panic |

L12 该字段的注释原文就写着这个警告：「项层 splice 会把实参自由变量引到错误上下文」。
L13 走的正是那条路。孪生 XCell::Match 同样没有 pending（两版一致地少）。

### 证据：L12 今天仍通过

    cargo test --release --lib L12_canonical::tests::test_stuck_match_applied_with_outer_binder
    → test result: ok. 1 passed

⇒ 这是 **L13 独有的真回归**（有 L12 血统的版本修过，L13 没有）。

### 产出物

| 文件 | 内容 |
|---|---|
| l13-known19-dangling-level-investigation.md | 完整定位报告：症状 / 二分表 / 与 L12 对照 / 三个修法方案与风险 |
| tests/l13_probe_known19.rs | **探测器**：A/F 现在就该绿（证明路径本身没问题）；C/E/G 三条 #[ignore] —— 修好后会自动转绿，不是垃圾桶 |
| docs/l07-l13-known-diff.md #19 行 | 从「待修（产品缺陷）」升级为带根因的「待修（B 级）」 |

### 为什么本轮不修

补 pending 要动 Val::Match 的**形状**：全仓约 14 个构造点 + 所有模式匹配点 + 孪生
XCell::Match 同步。它改的是值表示（B 级），必然改 normalize 的中间形态。
当前 625 个 lib 用例与 5/5 examples 都不触发该形态。
报告 §5 列了三个方案，其中「压掉 panic」被明确标为不建议：lvl2ix 越界 = 悬空变量，压掉等于掩盖。


## R8 · 把「分类说实话」推到参考版侧（L13 的 436 条 non-identical）

前几轮只管孪生（190 条）。参考版侧还有 436 条，一直是笼统的 FEATURE/changed。
本轮把同样的口径搬过去（**只对正在重构的层生效**，见下）。

### 分布变化

| 结论 | 修前 | 修后 | 变化说明 |
|---|---:|---:|---|
| FEATURE | 519 | **459** | 其中 55 条实为「搬家」，5 条实为「L12 有、L13 换套 API」 |
| MORPHOSIS | 132 | **185** | +55 参考版侧搬家（`observe.rs` 整文件的函数内联在 `elaboration.rs`） |
| REPLACED | 4 | **9** | +5 参考版侧 API 替换（`check_with_surface`/`run_surface_impl`/`DEMO_SRC`/`quote_deep`/`infer_owned`） |
| CARRIER / RENAMED | 26 / 30 | 26 / 30 | 不变（孪生侧，R5 已定） |
| ARCH-DIVERGED | 0 | **0** | 仍为 0 |

### 参考版侧搬家的典型：`observe.rs` 整文件

L12 有 `observe.rs`（302 行，21 条）。L13 **没有这个文件**，但能力在：

| L12 `observe.rs` | L13 落点 |
|---|---|
| `push_hover` / `push_hover_decl` / `push_ctor_hover` | `elaboration.rs:2947/2966/3029` |
| `push_inlay_hint` | `elaboration.rs:481` |
| `render_by_shape` / `render_typ_pretty` | `elaboration.rs:2982` |
| `surface()` / `hover_entry_at` | `surface.rs` 的 `LspSurface` + `Infer` 直读 |

这正是 [L13-triage.md](inheritance/L13-triage.md) §5.1 早就记录过的判断（「L13 的观察面是**另一套实现**，不是缺 8 个函数」）。
本轮把它从**文档里的定性**变成**账本里的分类**——不再让 21 条挂在「本章新特性」下。

### 参考版侧 API 替换（新表 `REF_API_REPLACED`，5 条）

| 条目 | L12 | L13 |
|---|---|---|
| `check_with_surface` | `(Option<Error>, LspSurface)` 便捷包装 | 观察面是 **Infer 级**五表 + `surface::LspSurface` 快照，经 `lib.rs` LSP 层消费 |
| `run_surface_impl` | 带 `surface::SurfaceQuery` 的内实现 | L13 无该 query 结构，过滤走 `hover_query`/`inlay_query` |
| `DEMO_SRC` | 内置演示源常量 | demo 负载是 `legacy_tests::test_demo` 的内联串 |
| `quote_deep` | 深项 quote 迭代化入口 | L13 的防栈溢出手段不同（`pretty` 的 MAX_DEPTH + 迭代式 `quote_inner`） |
| `infer_owned` | owned-form decl 推断 | `infer`/`infer_in_place`/`infer_after_prefix` 家族 |

### 一条重要的纪律：改动**不许外溢到别的层**

第一版把「参考版侧搬家判定」写进了公共路径，结果 `allow-L12.tsv` 从 25 FEATURE 变成 21 FEATURE + 4 MORPHOSIS
——那是**替别的层改门禁口径**。已加 `REF_SIDE_SCOPED_LAYERS = {"L13"}` 把它限制在目标层，
重跑后 L08–L12 的 allow 文件逐字节回到原值（已核对）。


## R9 · 账本 keep 的结构上限（实测）与一个正交的下行保护

plan §7.2 原来写「line_keep ≥ 0.70（初稿 0.95）」。本轮把它测清楚了：这个目标在 L13 上不可达。

### 推导（全部实测，见 l13-line-keep-ceiling-2026-11-27.md）

keep = 1 - sum(deleted) / sum(item_lines)，现状 1 - 14392/31340 = 0.5408。
deleted 有两个来源，性质完全不同：

| 来源 | 行数 | 能否归零 |
|---|---:|---|
| missing / missing-file（条目不在本层） | **7,483** | 理论上能（回填） |
| changed（条目**存在**、只是被改写） | **6,909** | **不能** —— 那就是形态改写 |

⇒ 即使把全部 missing 完美回填，keep 上限也只有 1 - 6909/31340 = **0.7795**。

| 目标 | 允许 deleted | 现状还差 |
|---|---:|---:|
| 0.70 | ≤ 9,402 | 4,990 行 |
| **0.78（上限）** | ≤ 6,895 | 7,497 行 |
| 0.95 | ≤ 1,567 | **12,825 行** |

### 为什么 changed 的删除消不掉

L13 的共享文件从 20,587 行长到 42,941 行（32 个同名文件）。新增行几乎都落在已有条目内部
（Val 多变体、decl 登记多三列、Cxt 多字段……）。而 inherit_audit.py 只要条目内有删除行就记
changed，**不看新增行** —— 于是「删 3 行 + 加 200 行」与「删 3 行」在账本里一模一样。

⇒ line_keep 与「本章新增了多少产品面」反向耦合。用它衡量继承好坏是选错了指标。

### 本轮加的：正交下行保护（不改任何现有阈值）

新增 tests/chain_inheritance.rs::l13_item_coverage_is_not_regressing：

    coverage = (items - missing) / items >= 0.62     （现状 0.620，钉在实测下限，只许升）

它只问「上一章的条目还在不在」，与新增量无关。

**负向对照（已实测）**：把账本里 300 条 changed 人为改成 missing 后重跑：

    L13 条目覆盖率 0.2953 低于下限 0.62（649/921 条被判 missing） → FAILED

恢复后 4 passed。⇒ 这条钉是真钉子。

**没有改 min_keep**：改验收口径要评审。本轮只是把「为什么够不到 0.70/0.95」测成可引用的结论。


## R10 · hdl/core 语料基线补齐 + struct_eq 的 Call 臂钉子

### 10.1 32 例基线全部用当前代码复采（P0 最后一个未完成项）

tools/l13_baseline_2026-11-17.tsv 原来是改动前采的。本轮用**当前代码**（含 R1–R9 全部改动）
按同一套 flag（-RefOnly）重采 32 例（27 hdl + 5 core）：

| 项 | 结果 |
|---|---|
| hdl 27 例判定行 | **27/27 与旧基线逐字符相同** |
| core 5 例判定行 | 30/32 相同；2 例是 flag 产物（见下） |

**唯一的 2 处差异是 flag 产物，不是行为变化**：

| 例子 | 旧（无 -RefOnly） | 新（-RefOnly） |
|---|---|---|
| alu.typort | BOTH-FAILED（两版都未跑完） | REF-FAILED（参考版未跑完） |
| hdl_ops.typort | 同上 | 同上 |

两行语义相同（都是参考版没跑完），只是判定文案由「是否两版都跑」变成「只跑参考版」。
这是 R3 记过的坑（复跑基线必须同一个 flag）。本轮统一成 -RefOnly，表内 32 行现在同一口径。

⇒ P0 的「抓 examples 与 hdl 语料基线」到此闭环：表里既有逐字节的 examples（5/5，每轮校准），
也有 32 例判定行基线（本轮复采，全等）。

### 10.2 struct_eq 的 Call 臂补钉子

R2 回填 bump_spine_iter/struct_eq.rs 时新增了三条 L13 形态臂（XCell::Nat / Call / Tm::Call）。
Nat 由既有两个测试覆盖（twice zero 走原生 Nat），但 Call 臂没有测试。

本轮补 tests/l13_struct_eq_fastpath.rs :: call_shaped_values_compare_structurally：
同一个「体是卡住 match 的 def」在方程两侧各调用一次 ⇒ 两侧都是 XCell::Call 外壳。

**先验证了 Call 形态真的会产生**（不是臆测）：孪生引擎对 def stuck = twice + println stuck
打出 note: n => twice(n) —— 即 Val::Call 被 quote 回调用形态，说明外壳存在、该臂可达。

测试结果：l13_struct_eq_fastpath **3 passed**（原 2 + 新 1）。


## R11 · 分类器最后一处不诚实：把「载体差异」误标成「改名」

### 11.1 触发

R8 之后 `walk_con` 在参考版侧仍标 FEATURE（= 「本章新特性」），显然是错的：

| | L12 `pattern_match::walk_con` | L13 `walk_pat` |
|---|---|---|
| σ 相关调用 | **32 处**（`wrap_sub` / `refine_acc` / `self.sub` / `SpecSolve`） | **13 处**（`update_cxt`） |
| 职责 | 单臂构造子走查 | 同 |
| 载体 | σ 显式替换，**逐列下传** | `update_cxt`，改 env 槽 |

⇒ 这是**同一职责、不同精化载体**，不是改名。R5 时我把它写进 `RENAMED_TWINS` 是错的
（当时的理由「L13 按 L07 口径重写」只说明了形态，没说明载体）。

### 11.2 修掉的三个问题

| # | 问题 | 修法 |
|---|---|---|
| 1 | `walk_con` 被当改名（两侧都错） | 从 `RENAMED_TWINS` 移入 `CARRIER_ITEMS`；改名表保留一条**空理由**条目，让 `rn[1]` 为假的路径不再走 RENAMED |
| 2 | 参考版侧**根本没查 CARRIER 表** | 参考版分支补上 `L12_ONLY_MECHANISMS` / `CARRIER_ITEMS` 判定 |
| 3 | 条目名剥离逻辑在两处重复 | 抽 `_candidate_names(item)`（原样 → `<..> for Name` → `for Name`），两侧共用 |

### 11.3 分类变化

| 结论 | R10 | R11 |
|---|---:|---:|
| CARRIER | 27 | **31** |
| RENAMED | 37 | 37 |
| FEATURE | 451 | **447** |
| MORPHOSIS / REPLACED / PATH / RENAME | 185 / 9 / 6 / 1 | 不变 |

`walk_con` 现在在**两侧**都是 CARRIER（`pattern_match.rs` 参考版 + `bump_spine_iter/compiler.rs` 孪生）。

### 11.4 CARRIER 31 条的构成（全部是 σ 家族）

    walk_con(×2)  frcs  force_deep(×2)  force_arg(×2)  frcs_env  vapp_ok
    occurs_transitive  SubstV(×2)  mentions_level  compose  lookup_hit
    cons_all  env_slots(×2)  wrap_sub  simpl_decl  extend  has  push_env
    vsub_reclaim  SubEntryV  Drop for SubEntryV  SpecSolve  is_empty
    visit_rigid  VSUB_REGS  SUBSTV_ALIVE

⇒ A 档到此**再没有可做的条目级工作**：447 FEATURE 是真产品面，185 MORPHOSIS 是形态改写
（条目都在），31 CARRIER 是 B 档载体迁移（需批准）。


## R12 · 分类器又两个「假搬家」与「载体被当特性」

### 12.1 假搬家：子串匹配把无关代码当成了同名条目

`relocated_to` 原用 `\bname\b` 全文搜索。R12 抽检发现：`frame_new` 命中的是
`cxt.rs` 里 Tarjan SCC 循环的局部变量 `frame`；`eq`/`span`/`name` 这类短名更是一片噪声。

⇒ 改成**只认定义形态**：

    fn name / struct|enum|trait|type|const|static|union name
    impl ... for name / name: / name =

效果：参考版侧 MORPHOSIS 55 → **50**（7 条假搬家现形，其中 2 条是真缺口、4 条转 CARRIER/RENAMED、
1 条落回 FEATURE）。

### 12.2 现形的两个真缺口（本轮已各自定性，都不是缺口）

| 条目 | 实测 | 处置 |
|---|---|---|
| `val_mentions_lvl`（孪生 force.rs） | L13 孪生**确实没有**（只有 `env.rs` 注释提到它） | 它是 `walk_con` 的 occurs 守卫，随 `walk_con` 一起消失 ⇒ 归 **CARRIER** |
| `MutableMap`（孪生 prim.rs） | L13 用结构体 `Mutable` 而非类型别名 | **RENAMED**（附理由） |

### 12.3 通向根因：`changed` 的载体条目被标成「本章新特性」

抽检参考版侧 FEATURE 时发现 `frcs`（σ 的 force-with-σ）标着 FEATURE —— 与孪生侧
`changed → MORPHOSIS` 的短接不同，**参考版分支没有这个短接**，于是：

| 条目 | 账本 status | 修前 | 修后 |
|---|---|---|---|
| `frcs` | changed(118) | FEATURE | **CARRIER** |
| `mentions_level` | changed(28) | FEATURE | **CARRIER** |
| `simpl_decl` | changed(17) | FEATURE | **CARRIER** |
| `wrap_sub` / `compose` / `has` / `extend` / `env_slots` / `cons_all` / `lookup_hit` / `frcs_env` / `wrap_sp` / `occurs_transitive` | changed/missing | FEATURE | **CARRIER** |

修法：载体判据**提到 FEATURE 之前**（且**只对目标层**生效——第一版把 L09 的 2 条也改了，已加
`REF_SIDE_SCOPED_LAYERS` 守卫，L08–L12 逐字节回到原值）。

### 12.4 分类现状（第 12 轮）

| 结论 | R11 | R12 |
|---|---:|---:|
| CARRIER | 31 | **48** |
| RENAMED | 38 | 38 |
| FEATURE | 451 | **436** |
| MORPHOSIS | 178 | 178 |
| REPLACED / PATH / RENAME | 9 / 6 / 1 | 不变 |
| **ARCH-DIVERGED** | 0 | **0** |

CARRIER 48 = σ 载体家族在**两侧**的全部落点（`frcs`/`wrap_sub`/`SubstV`/`occurs_transitive`/
`walk_con`/`val_mentions_lvl` …）。这批**移植即换内核**（plan §6.1 的 B 档）。


## R13 · P6/D4：把 L13 README 重写成「L12 为底 + 本章增量」

plan §1.1 的 D4 口径要求「L13 README = L12 README 为底 + 本章增量节」。原 README 开头是
一段 2026-11-19 的「链定位」说明 + 散落的增量叙述，**没有**一份可核对的增量清单。

### 改了什么

| 项 | 修前 | 修后 |
|---|---|---|
| 开头 | 2026-11-19 旧链定位 + 段落式叙述 | **继承面清单**（逐项列出 L12 继承来的机制）+ **两处机制分叉**（载体 / 名字世界）+ 历史文档链接 |
| 增量 | 散在 §1–§7 各节 | 新增 **§0「相对 L12 的增量（逐项）」**：13 条表格，每条给出落点文件 |
| 文件头 | 有重复标题块 | 删掉（511 → 483 行） |

### §0 的 13 条增量（每条都可核对）

| # | 增量 | 落点 |
|---|---|---|
| 1 | 全限定 decl 键的命名空间 | `elaboration.rs`、`cxt.rs` |
| 2 | 原生 Nat（`Val::Nat(u64)`） | `mod.rs`、孪生 `syntax.rs` |
| 3 | prim 挂 decl 表 | `cxt.rs` 的 `PrimFunc`、孪生 `prim.rs` 的 `PrimId` |
| 4 | `SumCase` 按构造子下标 | 项层/值层两侧 |
| 5 | `Call`/`OpCall` 内联节点 | `mod.rs`、`elaboration.rs` |
| 6 | class 两阶段 | `elaboration.rs` |
| 7 | BindingName 隐参 | `cxt.rs`、`elaboration.rs` |
| 8 | def replay | `mod.rs`、孪生 `eval.rs` |
| 9 | LSP 观察面五表 + `LspSurface` | `elaboration.rs`、`surface.rs` |
| 10 | eval budget / termination | `eval_budget.rs`、孪生 `termination.rs` |
| 11 | canonical 搜索 | `canonical.rs` |
| 12 | HDL 语法面消费 | `parser/derive.rs` |
| 13 | 常驻检查点 / arena 压实 | 孪生 `compact.rs`、`entry.rs` |

### 继承面清单里的每一项都实测在位（不是照抄 L12 README）

| 声明继承的机制 | L13 实测落点 |
|---|---|
| `InlineStack` | `mod.rs:29/31/37` |
| `TYPORT_UNIFY_FUEL` 覆盖 | `mod.rs:1930/1939` |
| pretty 定深 `MAX_DEPTH` | `pretty.rs:221/232/235` |
| `struct_eq` 结构快路径 | 参考版 `struct_eq.rs` + 孪生 `bump_spine_iter/struct_eq.rs`（**R2 回填**） |
| 形状认回（`MatchShape`） | `debug_test.rs:736` 起的测试 |

### 为什么这轮不改代码

前面 12 轮的账本已经把条目级工作收口（436 FEATURE / 178 MORPHOSIS / 48 CARRIER / **0 ARCH-DIVERGED**）。
README 是 D4 口径里**唯一还欠**的一项，且它直接影响「读者能不能看出哪些是继承来的」——
这正是用户口径「先从 L12 复制、再添加新特性」的**文档面兑现**。


## R14 · 孪生 parity 复查 + known-diff #16 的负向试验

### 14.1 全量 parity 在 R1–R13 之后仍与基线逐位相同

`cargo test --release --features l13-twin --test l13_fast_parity`：

| 项 | R3（改动前） | R14（改动后） |
|---|---:|---:|
| 编译用例 | 654 | 654 |
| passed | **640** | **640** |
| failed | 1（#16） | **1（#16）** |
| ignored | 13 | 13 |

⇒ 前面 13 轮的全部改动（`struct_eq` 回填、`spine`/`unify`/`env`/`syntax` 移植、`globals_src`）
**没有引入任何 parity 回归**。这是本轮最有分量的一条证据。

### 14.2 known-diff #16 的负向试验（实跑，已排除一个假设）

**假设**：孪生 `types_names_list` 把 `source: false` 的合成 binder 也拼进 `names`，
多余的同名触发 `pretty::fresh` 加撇号（`n'`）。

**做法**：`types_names_list` 改为只取 `tc.source == true`。

**结果**：**无效**——仍以完全相同的差异失败（同一对 span `188..192 -> 612..616`）。

⇒ 撇号不来自 TCons 的合成 binder。改动已还原（只在函数里留负结果注释，防止下次重演）。
下一轮若继续查，应从「两侧给 `pretty` 的 names 列表**长度**不同」入手（不只是内容）。

产出：[l13-known16-binder-name-review-2026-11-27.md](l13-known16-binder-name-review-2026-11-27.md)
（含 §4 三个修法方案的取舍 + §4.1 这次的负结果）。

### 14.3 为什么本轮不修 #16

`gate_l13.ps1` 的默认 parity 带 `--skip L13_namespace::`，**不受 #16 影响**（门禁实测 fail=0）。
而修它要么改孪生名字表形态（影响全部 hover 条，需全表互检），要么改上下文表示（中风险）。
在没有消费方证据的情况下动它，风险大于收益。


## R15 · 发现 objective 门禁的一个覆盖漏洞：examples 从未验证过孪生引擎

### 15.1 漏洞

objective 的硬门禁写「examples 5/5 逐字节」。但 `typort check` **只走参考版**：

    src/bin/cli.rs:736   let backend = Backend::new_with_engine(cli_client, Engine::Reference);
    // 注释: 否则 TYPORT_LSP_ENGINE=twin 会让行为漂移

而孪生才是 **LSP 默认引擎**（`src/lib.rs` 的 `Engine::lsp_default()` 默认 `Engine::Twin`）。
⇒ **那条门禁从未验证过孪生**，13 轮里我一直在跑它，它证明的是参考版没变——有用，但不覆盖孪生。

### 15.2 补测（现成的、之前没人跑）

```powershell
$env:ENGINE_PARITY_MODES='core'; $env:ENGINE_PARITY_ONLY='examples/'
cargo test --release --test engine_parity_report -- --ignored --nocapture
```

| 项 | 实测 |
|---|---:|
| corpus | 3（adder_proof / theorem_proving / typeclass_complex） |
| **verdict_equal** | **3 / 3** |
| diagnostics_exact_equal | 2 / 3 |
| divergent_files | **1** |
| panics | 0 |

唯一分叉是 `examples/typeclass_complex.typort` 的**系统诊断 #0**（INFORMATION）：

```
参考版: ...Sum("Nat" @ 549,552, [], ["zero" @ 573,577, "succ" @ 612,616], false)...
孪生:   ...Sum("Nat" @ 0,0,   [], ["zero" @ 0,0,   "succ" @ 0,0,  ], false)...
```

**只有 span 数字不同**（其余逐字节相同）。这是 `bump_spine_iter.rs` 模块头「已知偏差 3」那条
（孪生值层 Span 全零）**泄漏进了用户可见输出** —— 那条注释原本写的是「不影响判定与 Ok 输出」，
而这条 INFORMATION **就是输出**。

### 15.3 产出物

| 文件 | 内容 |
|---|---|
| [l13-twin-example-diag-divergence-2026-11-27.md](l13-twin-example-diag-divergence-2026-11-27.md) | 分叉明细 + 三个方案取舍（选 C：不动） |
| **`tests/l13_twin_examples_gate.rs`（新增门禁）** | 用 `Backend` 以**两个引擎**各跑 examples，断言 **error 级诊断数**一致 |

新门禁的**负向对照（实跑）**：把断言从 `r, t` 改成 `r, r + 1` 后重跑：

    assertion `left == right` failed: adder_proof.typort: 参考版 0 条 error 级诊断 vs 孪生 0 条
      left: 0   right: 1
    → FAILED；还原后 → ok（1 passed）

⇒ 门禁有牙，且它**真的逐文件比较**（消息里带文件名与两侧计数）。

### 15.4 为什么分叉不修（选 C）

| 方案 | 代价 | 收益 |
|---|---|---|
| A：孪生渲染诊断前把 Span 归一化（需值层携带 span，动 `export`/`v_to_ref_val`） | 高 | 根治 |
| B：渲染时把 `@ 0,0` 摘掉（显示层兜底） | 低 | 用户不再看到垃圾，但**掩盖**了值层缺 span |
| **C：登记不动**（本轮） | 0 | 一条 INFORMATION 带占位 span；判定 3/3 全等 |

选 C 的理由与 known-diff #19 报告里「压掉 panic 等于掩盖」同一条纪律：B 是掩盖。


## R16 · 把孪生 examples 门禁从 3 个扩到 27 个（HDL 产品面首次覆盖）

### 16.1 扩了什么

R15 建的门禁只覆盖 **3 个 core examples**。本轮补上 **HDL 组**：`examples/hdl/*` 里
参考版能跑完的 24 个（1–22、26、27；23–25 是 baseline 记的 REF-FAILED，跳过）。

| 组 | 文件数 | prelude | 用时 |
|---|---:|---|---:|
| core | 3 | `load_prelude_skip_hdl()` | ~1s |
| **hdl** | **24** | `load_prelude()`（全量 HDL） | **51s** |

断言口径：**error 级诊断数**一致（文本允许不同，原因见 §16.3）。

### 16.2 结果：全等

    test result: ok. 2 passed; ... finished in 52.18s

⇒ 孪生在 **27 个 examples**（3 core + 24 hdl）上与参考版**判定一致**。
这是此前**完全没有**的覆盖：HDL 是 L13 的产品面主体（moduletree codegen / verilog 兼容 /
FSM / 跨时钟），而 examples 门禁一直只走参考版。

### 16.3 顺手把 R15 的分叉根因定死了（不是「漏填」）

`examples/typeclass_complex.typort` 那条 `@ 0,0` 的诊断分叉，根因在**值表示**：

| | 参考版 | 孪生 |
|---|---|---|
| `Val::Sum` | `Sum(Span<SmolStr>, TmSumParams, TmSumCases, bool)` —— **名字 span + 构造子 span 表** | `XCell::Sum { name: &'a str, params, cases: &'a [&'a str], is_trait }` —— **只有名字** |
| `Val::SumCase` | `{ typ: Rc<Tm>, index, datas, is_trait }` | `{ typ: V, index, datas, is_trait }` —— 无 span |

扳手是 packed-word 载体（`ptr|7`），每加一个 `Span` 字段都要占更多字节，且 span 数据必须
从源码期跨轮存活。⇒ **`@ 0,0` 是该表示的必然结果，不是补丁能修的**。
修它 = 给 `XCell::Sum` 加两个 span 字段 + 全仓 `export`/`v_to_ref_val` 同步（B 级值表示改动）。

### 16.4 为什么这条覆盖重要

objective 的硬门禁原文是「examples 5/5 逐字节」。R15 发现它**只验证参考版**，
R16 把孪生侧补到 27 个文件。现在两句话都成立：

- 参考版：`typort check examples/*.typort` 5/5 逐字节（每轮校准）；
- **孪生：27 个 examples 判定全等**（新门禁 `tests/l13_twin_examples_gate.rs`）。


## R17 · 分类器：三个被误标 CARRIER 的通用工具 + 泛用名不能判搬家

### 17.1 三个通用工具被误标成载体（逐个核对实现后的结论）

| 条目 | L12 实际职责 | L13 对应 | 修前 | 修后 |
|---|---|---|---|---|
| `simpl_decl` | 造「Decl 占位 + Sum 保留」的简化 decl 表（供卡住 match 的分支体中性重求值） | `declb_of`（同一职责 + Rc 缓存 `TWIN_DECLB_CACHE`） | CARRIER | **RENAMED** |
| `vapp_ok` | 判「这个值能否安全应用」（λ/Flex/Rigid 可，Lit/Sum/SumCase 不可） | `is_appliable`（与参考版同名） | CARRIER | **RENAMED** |
| `force_deep` | `force` 到 WHNF + 递归 force 结构字段 | 字段 force **内联在** `force` 的 Sum/SumCase 臂 | CARRIER | **RENAMED** |

判定依据是读了两端实现，不是按名字猜：三者都**与 σ 无关**，属通用工具。

### 17.2 修掉的口径 bug：`changed` 时不查改名表

参考版分支的改名判定被 `status != "changed"` 挡住 —— 而 `simpl_decl` 在 L13 `mod.rs` 里是
`changed`（**存在**但被改写），于是落到 FEATURE（= 「本章新特性」）。与 R12 修的载体口子
同属一类：**改名对与载体表对 `changed` 同样适用**。

### 17.3 连带发现：泛用名不能判「搬家」

放开 `changed` 后，MORPHOSIS 从 178 暴涨到 **294** —— 因为 `relocated_to` 对 `go`/`new`/`Val`/
`Tm`/`Infer` 这种名字必然在任意文件里命中。加了两道闸：

| 闸 | 规则 | 依据 |
|---|---|---|
| 1 | 搬家判定只对有**辨识度**的名字（长度 ≥7 或含下划线） | `go`/`new`/`eq`/`Val`/`Tm`/`Infer` 在任何一个 `.rs` 里都有定义 |
| 2 | 长度 <7 且无下划线的条目 → **`GENERIC-NAME`** 档 | 自动判定不可靠，既不判缺口也不判搬家，列人工复核候选 |

### 17.4 分类现状（第 17 轮）

| 结论 | R16 | R17 |
|---|---:|---:|
| CARRIER | 43 | **43** |
| RENAMED | 44 | **44** |
| REPLACED | 9 | 9 |
| MORPHOSIS | 178 | **191** |
| **GENERIC-NAME（新档）** | — | **9** |
| FEATURE | 437 | **413** |
| PATH / RENAME | 6 / 1 | 6 / 1 |
| ARCH-DIVERGED | 0 | **0** |

9 条 `GENERIC-NAME`：`walk` / `Walk` / `drop`×2 / `subst` / `BUDGET`×2 / `Fuel` / `std`。
它们**不是新发现的缺口**，只是「自动工具判不了、留给人工」的诚实标注。


## R18 · 9 条 GENERIC-NAME 全部人工裁定 → 账本 716 行零含糊

R17 把 9 条泛用名标成 GENERIC-NAME（自动工具判不了）。本轮逐条读过 L12 实现后给出结论：

| 文件 | 条目 | 裁定 | 理由（读实现得出） |
|---|---|---|---|
| bump_spine_iter/compiler.rs | walk | **CARRIER** | Compiler::walk 是 walk_con 的子走查入口（σ 逐列下传家族） |
| bump_spine_iter/compiler.rs | Walk | **CARRIER** | enum Walk 是 walk_con/walk 的返回值类型，随该族换载体 |
| bump_spine_iter/subst.rs | drop | **CARRIER** | impl Drop for SubEntryV —— 递减 SUBSTV_ALIVE 的 RAII 钩子 |
| bump_spine_iter/entry.rs | drop | **CARRIER** | impl Drop for ReclaimOnExit —— 作用域结束调 vsub_reclaim() |
| bump_spine_iter.rs | subst | **CARRIER** | mod subst; 声明本身：L13 根本没有该模块 |
| bump_spine_iter/prim.rs | BUDGET | **REPLACED** | OnceLock 缓存 TYPORT_UNIFY_FUEL；L13 无共享燃料池 |
| bump_spine_iter/prim.rs | Fuel | **REPLACED** | type Fuel = Cell<u32>；L13 的燃料随对携带 |
| bump_spine_iter/subst.rs | BUDGET | **CARRIER** | σ 链深度预算（VSUB_REGS 同族的回收阈值） |
| bump_spine_iter/subst.rs | std | **MORPHOSIS** | use std::sync::atomic 的导入噪声，解析器把 std 当条目名 |

实现方式：tools/gen_allow.py 加 HAND_RESOLVED 表（键 = (文件, 条目)），在泛用名兜底**之前**查。

### 账本终态（716 行，**零 GENERIC-NAME / 零 ARCH-DIVERGED**）

| 结论 | 条数 | 含义 |
|---|---:|---|
| FEATURE | **413** | 本章真产品面（L12 侧没有） |
| MORPHOSIS | **192** | 同名不同形 / 换文件（条目存在） |
| CARRIER | **49** | σ 载体家族（B 档，需批准） |
| RENAMED | **44** | 改了名（每条附对应名） |
| REPLACED | **11** | L12 独有机制 / 换套 API |
| PATH / RENAME | 6 / 1 | 路径、章名 |

⇒ **每一行都有明确结论与理由**。这是「A 档收敛」的完成条件：不是「没有差异」，
而是「每一条差异都被定性、都有证据、都能被门禁逐条查」。


## R19 · 把「49 条 CARRIER 到底意味着什么」写成可引用的事实

前面 18 轮一直在*分类*载体分叉，但从没把「它的实际后果」摆出来。本轮做了这件事，
并**当场推翻了自己写的一条**。

### 19.1 L13 为 update_cxt 付出的显式代价（代码里自己写的）

| 位置 | 原话 | 含义 |
|---|---|---|
| pattern_match.rs:185-186 | 「L13 的 unify_pm 走 update_cxt（lvl2ix），层超出上下文会**直接 panic**（L12 的 σ 口径无此约束）」 | 探测期必须把 binder 绑进探测器自己的 cxt |
| pattern_match.rs:19-21 | 「只有 Matched 要求覆盖，Unreachable 与 Undecided 都不产生覆盖义务」 | 覆盖检查第三态的存在理由就是载体 |
| pattern_match.rs:73-76 | 「L13 的精化载体是 update_cxt（解进臂 Cxt 的 env 槽，不是 σ）」 | 两段式嵌套记账由载体决定 |
| cxt.rs:1471-1474 | 「σ 不随 update_cxt 累积…」 | 见 §19.2 的更正 |

### 19.2 推翻自己：那条「frcs 是无调用者的死代码」是错的

我先照着 cxt.rs 的注释写成「σ 的两条路径是死代码」。实测后被打脸：

| 实测项 | 读数 |
|---|---:|
| frcs( 引用 | **7**（含 force 的 Val::VSub 臂） |
| Val::VSub( 构造 | **20** |
| subst_cxt( 调用者 | **1**（elaboration.rs:811 的 check_pm） |

⇒ **准确说法**：σ **只在 check_pm 的臂边界生效，不随 update_cxt 累积**；不是死代码。
注释里「无调用者」的措辞不准确，我已在文档里改正并标注「注释与代码不符」。

（这类更正比结论本身更重要：如果我把死代码写进文档而不实测，下一个人会照着它删代码。）

### 19.3 #19 的**精确 panic 行**（本轮定位到具体一行）

mod.rs:4437 的 quote_inner，Val::Rigid 臂：

    Val::Rigid(x, sp) => self.quote_sp(decl, l, Tm::Var(lvl2ix(l, *x)).into(), sp, nat_dec),

即「深层上下文的变量出现在浅层 quote 里」。splice 把外层实参（l+1 层）塞进分支体（l 层），
于是分支体里那个变量被当作 l 层引读，lvl2ix 下溢。**不是 lvl2ix 判断错，是值层上下文错位**。

⇒ **#19 不是独立 bug，是载体分叉在 Val::Match 形状差异上的一个具体表现。**

### 19.4 修 #19 的实测改动面（供决策）

| 项 | 数量 |
|---|---:|
| Val::Match( 出现处 | 35 |
| XCell::Match { 出现处 | 22 |
| 合计 | **57** |

产出：[l13-carrier-consequences-2026-11-27.md](l13-carrier-consequences-2026-11-27.md)。


## R20 · known-diff #16 的根因实测定位（探针法，不是猜）

前 19 轮对 #16 只有「binder 命名漂移」的定性。本轮加了两个临时探针（L13_PROBE_16 环境变量），
把两侧的**实际输入**打出来对比。

### 20.1 探针读数（同一 span 188..192）

| 侧 | 走的 push 点 | 提交给 pretty 的输入 | 结果串 |
|---|---|---|---|
| 参考版 | push_hover_decl（key=succ） | **decl 表里的缓存串 typ_pretty**（非空） | (n: Nat) → Nat |
| 孪生 | push_hover_cached → 回落到 push_hover | **实时渲染**，lvl=1、names=["n"] | (n': Nat) → Nat |

⇒ 差异不在渲染逻辑，而在**渲染时机**：

- 参考版的 typ_pretty 在 **decl 登记期**算（那时 names 里还没有该 def 的 binder，fresh("n") 得 n）；
- 孪生的 typ_pretty 是 **None**（探测实测 typ_pretty=None, final=false），于是回落实时渲染，
  那时 names 已含 n，fresh 得 n'。

### 20.2 孪生的 typ_pretty 为什么是 None

machine.rs:1142：`let (typ_pretty, typ_pretty_final) = if self.observe { … } else { (None, false) }`
—— prelude 装载段 observe=false（**性能优化**：那时渲染是纯死工作），于是这些 decl 条目
永远没有缓存串。参考版**无此优化**（elaboration.rs 无条件算 vtyp_pretty）。

### 20.3 试修与结论

**改动**：孪生 push_hover_cached 从「只在 typ_pretty_final 时用缓存」改为
「只要 typ_pretty 非空就用」——与参考版 push_hover_decl 的条件（!typ_pretty.is_empty()）对齐。

**结果**：**#16 仍红**。原因很清楚：孪生那条目的 typ_pretty 是 None，条件再宽也取不到。

⇒ 真正的修法有两条，都超出 A 档：

| 方案 | 内容 | 代价 |
|---|---|---|
| A1 | 孪生 prelude 段也渲染 typ_pretty（去掉 observe 优化） | **prelude 装载变慢**，且与「prelude 表末即清」优化冲突 |
| A2 | 孪生实时渲染时用 decl 登记期的 decl/names 快照（而非调用方 cxt） | 要给每个 decl 条目存 decl 快照（新字段 + 全仓同步） |

**本轮保留已做的条件对齐**（它本身是对的：与参考版同口径），并**不改行为**，#16 仍登记在案。

### 20.4 这条探针法的价值

前两次（R7、R14）都是「提假设 → 试 → 失败」。这次是**先打输入再判断**：
直接看到「孪生提交给 pretty 的是实时 names=[n]、参考版提交的是登记期缓存串」，
一次就把范围从「渲染逻辑」缩到「渲染时机」。以后查这类分叉都该先打输入。


## R21 · **known-diff #16 修好了** —— `-Full` parity 首次全绿（641/641）

这是本轮最大的成果：从 R3 起一直是 640/641 的那唯一一条红灯，本轮修掉了。

### 21.1 根因（R20 探针定位，R21 验证）

| 侧 | 走哪条路径 | typ_pretty | 渲染时机 |
|---|---|---|---|
| 参考版 | `push_hover_decl` | **非空**（`elaboration.rs` 的 `vtyp_pretty` **无条件算**） | decl 登记期（names 里还没该 binder） |
| 孪生（修前） | `push_hover_cached` → 回落实时渲染 | **None**（`render_typ_pretty` 里 `if !self.observe { return None }`） | 使用处（names 已含该 binder）→ `fresh` 加撇号 |

**修法**：删掉孪生 `render_typ_pretty` 的 `observe` 闸，与参考版同口径无条件渲染。

### 21.2 修前先量了代价（这是关键）

| 口径 | 修前 | 修后 |
|---|---|---|
| `l13bench --workload prelude-core`（3 次） | 43.4 / 43.7 / 47.4 ms | 44.6 / 45.6 / 43.3 ms |

⇒ **无可测差异**（运行间波动大于改动量）。原因：`decl_reg` 的渲染是**每 decl 一次**，
prelude-core 只有 15 个文件；原先担心的「prelude 段渲染是纯死工作」指的是**表清空**，
不是渲染本身。所以 2026-09-24 加的那个 `observe` 闸，省下的钱远小于它带来的分叉。

**先量再改** 是这轮做对的地方——前 20 轮里我有两次「提假设 → 改 → 失败 → 回退」。

### 21.3 验证（六项）

| 判据 | 结果 |
|---|---|
| **`-Full` parity**（`gate_l13.ps1 -Suites parity -Full`） | **641 passed / 0 failed / 13 ignored**（此前 640/641） |
| 官方 gate `-Full` | **fail=0**（251.8s） |
| lib `L13_namespace::` | 625 / 13 ignored |
| 继承套件（8 个） | 4 / 3 / 2 / 22 / 5+4ignored / 2+3ignored / 3 / 2（twin_gate 52.8s） |
| `typort check examples/*.typort` | 5/5，与 R19 基线**逐字节全等** |
| prelude-core 基准 | 无可测差异 |

### 21.4 连带更新

- `docs/l07-l13-known-diff.md`：**#16 从 §2（已知差异）移入 §3（已修复）**；
- `tools/gate_l13.ps1` 的 `KNOWN RED UNDER -Full` 注释改为 `-Full PARITY IS NOW GREEN`；
- 保留 R20 的探针结论（`l13-known16-binder-name-review-2026-11-27.md` §4.2）作为根因证据。

### 21.5 状态更新

| 项 | R20 | R21 |
|---|---|---|
| `-Full` parity | 640 / **1 failed** | **641 / 0 failed** |
| 已知差异（未修） | #16 #17 #18 #19 #20 | **#17 #18 #19 #20** |


## R22 · 两条「判定层差异」的**根因实测纠正**

R6 把两条回灌用例标成 known-diff #17 / #18，当时的写法是**猜的归因**。本轮逐条实测，两条都写错了。

### 22.1 #18 不是「孪生缺 occurs_transitive」，是 #7 的一个实例

**R6 的错误写法**：「L12 判不可达 / L13 接受——孪生侧无 `occurs_transitive`（见 CARRIER 档）」。

**实测纠正**：

| 检查 | 结果 |
|---|---|
| L13 **参考版**有 `occurs_transitive` 吗 | **有**（`mod.rs:1301`，且被 `elaboration.rs:895` 调用） |
| 两边都在 `spec.solvable.contains(x)` 分支里做传递 occurs 吗 | **都是** |
| L13 的 `run()`（参考版引擎）接受该程序吗 | **接受**（实测 `expected error, got ok`） |
| L12 的同名测试 | **通过**（即 L12 reject） |

⇒ 真正的差异在**覆盖义务方向**：

| | L12 | L13 |
|---|---|---|
| `x ≐ succ x` 这类方程**判不出**时 | 按可达 ⇒ 要求覆盖 ⇒ 报非穷尽 | `Undecided` ⇒ **不计义务** ⇒ 接受 |

这是 L13 的**成文设计选择**：`pattern_match.rs:19-21` 的注释 +
`docs/l13-p1-alignment-2026-11-19.md` §S3「覆盖结论不变」一段写明「update_cxt 精化载体下，
臂上下文可能解出探测期判不出的方程，产品 oracle 一直把这类臂按不可达过滤」。

⇒ **#18 归入 known-diff #7**（原来是「待定（需先有跨层语义用例）」——本轮的用例就是它）。

### 22.2 #17 的机制也写偏了（但不是回归）

**R6 的错误写法**：「把卡住变成类型错误（改它会动 prim 卡住语义）」。

**实测**：

| 检查 | 结果 |
|---|---|
| L13 的 `get_global` 缺名是否保持卡住 | **是**（`cxt.rs:757` 返回 `None`，注释写明「缺名保持卡住」） |
| 两引擎注册的类型 | **完全相同**：`String -> string_to_global_type x`（`cxt.rs:1045`） |
| 差异在哪 | **合一遇到未归约 prim 应用时**：`string_to_global_type "missing"` 与 `String`，L12 放行、L13 拒绝 |
| L13 口径是否更严 | **是**（未归约 ≠ String 更符合直觉） |

⇒ #17 是**更严格**不是回归；但它确是判定层差异（L12 accept / L13 reject），保留登记。

### 22.3 两条 `#[ignore]` 的理由字符串已按实测改写

`tests/l13_inherited_from_l12_b.rs` 里 #18 的 ignore 理由从「孪生侧缺 occurs_transitive」
改成「Undecided 不计覆盖义务，L13 成文产品口径（§S3）」——**避免下一个人照着错因去修错地方**。

### 22.4 本轮没改源码

两条都是**产品口径/合一严格度**的差异，改它们会波及 prelude 全部 `get_global` 使用点与
HDL 全部 GADT 覆盖判定。本轮只做**归因纠正 + 登记**。


## R23 · #19 的可达性**证出来了**：它会打到 LSP

R7 只证明了 #19 在 `run()`（库入口）上 panic。本轮补上的是**产品面**的那一问：
通过 `Backend::process_file`（LSP 的真实入口）会不会也炸？**会。**

### 23.1 证据链

| 位置 | 行为 |
|---|---|
| `lib.rs:2010-2031` | `catch_unwind(infer.infer(..))`；`is_timeout` → 转诊断；**否则 `resume_unwind`** |
| `lib.rs:2645-2651` | 同上（另一条 infer 路径） |
| `lib.rs:1598-1609` | 同上（孪生 observe 路径） |
| `lib.rs:4222` | 顶层 `catch_unwind(main_loop)` —— 只兜整个主循环 |

⇒ 三处 `catch_unwind` **只吞 `eval_budget` 超时**，其它 panic 一律 `resume_unwind`。

### 23.2 实跑证明（新钉 `lsp_process_file_does_not_panic_on_known_diff_19_shape`）

```
thread 'lsp_process_file_does_not_panic_on_known_diff_19_shape' panicked at src\L13_namespace\mod.rs:1676:9:
lvl2ix: level 1 is out of scope for a context of level 1 — a dangling elaboration-time
variable leaked into a quote (see docs/l13-typeclass-instance-nat-param-bug.md)
```

这条钉**建立时就红了**（已登记 `#[ignore]`），跑 `--ignored` 可随时复现。
它把「#19 是理论缺陷」升级成「#19 是**用户可触发的崩溃**」。

### 23.3 为什么没有「窄修」（三条路都堵死）

| 思路 | 为什么不行 |
|---|---|
| 把 `u` 按**调用方层级** quote（而非分支 env 层级） | `Tm::App` 拼进分支体后，那个变量在**分支体上下文**里仍然越界——只是把 panic 位置挪走 |
| 用 `Val::Call` 包住 Match 推迟应用 | `Call` 的 `v_app` 会递归到 `body`；body 是卡住 Match ⇒ **回到同一个 splice**（`mod.rs:3672`） |
| 在 splice 处加「越界就不拼」的守卫 | 拒绝拼装等于丢掉这次应用 ⇒ 静默错答案，比 panic 更糟 |