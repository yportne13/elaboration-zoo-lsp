# E 队 · 基线与验收闸门（L13a mul_distrib_left / 转换机制）

> 状态：2026-12-08，基于 HEAD e48908f5 + lead 的实验开关（默认值 = HEAD 行为）。
> 本文件是**验收闸门**：任何改 force / unify / quote 的修法，改前改后各跑一次
> `tests/team_e_verify.rs`，diff 输出即裁决「变好还是变坏」。

## 1. 一条命令裁决

    # 默认（= HEAD 行为）
    cargo test --features l13a --test team_e_verify -- --nocapture

    # lead 的候选修法口径（force 侧单层组合关掉）
    $env:L13A_FORCE_COMPOSE='off'; cargo test --features l13a --test team_e_verify -- --nocapture

通过 = `test result: ok. 1 passed` 且 `----- summary: 11 rows, 0 failing -----`。
失败时最后一行的 panic 会列出**哪几行**、以及判据名（keep-green / unsound / regressed）。

## 2. 当前基线（实测数字）

### 2.1 全量 `cargo test --lib`（E 队唯一被授权跑全量的队）

| # | 命令 | 结果 | 耗时 | 失败测试 |
|---|------|------|------|----------|
| 1 | `cargo test --lib` | 1279 passed / **1 failed** / 13 ignored | 78.5s | `L13_namespace::legacy_tests::test_stuck_match_application_does_not_panic` |
| 2 | `L13A_FORCE_COMPOSE=off cargo test --lib` | 1279 / 1 / 13（与 #1 完全一致） | 84.3s | 同上 |
| 3 | `cargo test --features l13a --lib` | **1320** passed / 1 failed / 13 ignored | 75.5s | 同上 |
| 4 | `L13A_FORCE_COMPOSE=off cargo test --features l13a --lib` | **1320** / 1 / 13（与 #3 完全一致） | 79.6s | 同上 |

要点：
- L13a 的 41 个单元测试（`--features l13a` 才编译）**全绿**；多出的 41 条正是 1320-1279。
- 行 #2 的 env 是**空操作**（默认构建不编 L13a），实测一致即证据；行 #4 证明
  **候选修法（force 组合关掉）不弄红任何既有测试** —— 这是「候选修法是否安全」的主判据。
- 四个跑法里唯一的红都是同一条，且与本 bug 无关（§4）。

### 2.2 闸门本体的两模式基线

| 模式 | core prelude 失败 | 首个失败 | nat 段失败 | mini-prelude 目标行 | 行数/失败 | 耗时 |
|------|------------------|----------|-----------|--------------------|-----------|------|
| 默认 | 38 | `nat #18 mul_distrib_left` | 3（#18 mul_distrib_left, #19 mul_assoc, #40 pow_add） | Err（复现 #18） | 11 / 0 | 3.0–9.3s |
| `FORCE_COMPOSE=off` | 35 | `bool #6 Boolean` | **0（45/45 绿）** | **Ok（IMPROVED）** | 11 / 0 | 3.2s |

- core prelude 装载：**56–74 ms**（默认）/ 61–74 ms（off）。`prelude_cxt_diag(false, 含 HDL=false)`。
- 三个用户程序每条 ≈ 990 ms（L13a 的 `check_with_prelude(.., include_hdl=true)` 每次重装
  core+Hdl+show 三段 prelude），合计约 3.0s，是本文件 3s 耗时的主要来源。
- 与 lead 独立实测一致：默认 38 败 / nat 3 败 / 首败 #18；off 35 败 / nat 0 败 / 首败 bool #6。

## 3. 判据总表（哪些必须绿、哪些允许变绿、哪些不允许变红）

| 行 | kind | 基线 | 判据 |
|----|------|------|------|
| `prelude-core-no-new-failure` | MustOk | Ok（装载无结构性破坏） | 失败集**只许变少**；出现 (file,index,name) 表外的新失败 = 回归 panic |
| `prelude-nat-fail-count` | MustOk | Ok | 默认 ≤3；`off` 必须 =0（lead 基线 45/45） |
| `user-basic-nat` | MustOk | Ok（打印一元链，不是 5） | **必须保持 Ok**；变红 = 用户可见回归 |
| `user-bool-not` | MustErr | Err `Boolean has no field not` | **必须保持 Err**；变绿 = 投影健全性破了 |
| `user-list-length` | MustErr | Err `List has no field length` | 同上 |
| `target-real-nat-mini-prelude` | Target | Err | **允许变绿**（就是本 bug）；变红 = 回归。真实 op+eq+nat 源码截到 mul_distrib_left 含 |
| `shape-dup-stuck-rfl` | MustOk | Ok | 反射性下限，不得变红 |
| `shape-cong-one-side-stuck` | MustOk | Ok | stuck_match_eq_* 类 1 对照，不得变红 |
| `shape-cong-stuck-hypothesis` | MustOk | Ok | 2026-12-03 修复目标（stuck_match_eq_* 类 2），不得变红 |
| `valve-succ-n-eq-n` | MustErr | Err | `rfl : Eq (succ n) n` 是**假命题**，变绿 = 不健全，立即 panic |
| `valve-mul-vs-add` | MustErr | Err | `nat_mul n m ≡ nat_add (nat_mul n m) m` 假命题，同上 |

额外结构性断言：prelude 失败里出现 `parse error` / `unsupported declaration` /
`semantic loss` / `PANIC` → 直接 panic（不允许把「算不出来」伪装成失败或把崩溃吞掉）。

## 4. `test_stuck_match_application_does_not_panic` 的结论（必答）

**与本 bug 无关，是 R28 留下的陈旧钉子 + 一个真实的 release 静默缺陷。** 证据：

- 该测试在 **L13 参考章**（`src/L13_namespace/legacy_tests.rs:3099`），不是 L13a；
  `git blame`：测试来自 `c199d210b (2026-09-23)`，panic 点
  `src/L13_namespace/mod.rs:4595` 的
  `debug_assert!(pending.is_empty(), "quote of a stuck match with pending args")`
  来自 `02dbbce9 (2026-11-30)` = R28 的 known-diff #19「给 Val::Match 补回 pending，
  v_app 累积而非项层 splice」。
- 即：R28 改了**值表示**（`Val::Match` 多了 `pending`）却漏改 L13 的 **quote**
  路径，于是「卡住 match 被外层实参应用」这一形状在 quote 时撞上 assert。测试本意守的是
  「v_app 不许 panic」，现在 panic 挪到了 quote，测试变成陈旧钉子。
- **release 下确实静默丢 pending 实参**：`debug_assert!` 整体编译掉后，该 match 臂只
  构造 `Tm::Match(scrutinee, cases)`，`pending` 再无人读 → `(match x {..}) 1`
  打印时 `1` 静默丢失（quote 是「值 → 项」的唯一出口，喂给 unify 的回读**也**走它，
  所以这是潜在**不健全**通道，不只是显示问题）。
- 对照：**L13a 的 quote 已经正确** —— `src/L13a_hybrid/mod.rs:2256-2263` 把 pending
  fold 成 `Tm::App` 链（与 rename 侧 `unification.rs:663-668` 一致）。
- 处置建议（**给 lead，不是 E 队改**）：把 L13a 那 5 行 pending-App fold 移植进
  `L13_namespace` 的 quote 臂，红自然消失；**不要**为了变绿放宽 assert——那等于把
  静默丢实参放回来。

## 5. 「改转换机制」会被哪些测试拦住（改完必须跑的清单）

### 5.1 `cargo test --lib` 里（--features l13a 也编）

| 测试 | 钉的是什么 / 为什么不能弄红 |
|------|------------------------------|
| `prelude_stdlib_tests::nat_pow_and_mul_lemmas` | L13 侧直接 `match mul_distrib_left 2 3 4 { case refl(a) => a }`，期望 14。**用户可见的 prelude 语义**：L13 若因改动失去这些引理 → 红 |
| `legacy_tests::test_stuck_match_application_does_not_panic` | 见 §4（当前已红，与本 bug 无关，别把它当成本修法的判据） |
| `eval_budget_tests::*` | fuel/预算边界；改 unify 预算口径会撞 |
| 各章 `tests.rs` 的 `test_stuck_match_equation_bounded` / `test_stuck_match_unify` / `test_stuck_match_splice` | L07–L12 的卡住 match 判等边界（有预算守卫） |

### 5.2 `tests/` 里（按文件）

| 文件 | 关键用例 | 钉的是什么 |
|------|----------|------------|
| `stuck_match_eq_l07..l12.rs`（6 份同构） | `control_one_side_stuck_is_accepted` / `control_self_stuck_is_accepted` / `cong_over_stuck_hypothesis_is_accepted` / `nonrecursive_cong_over_stuck_is_accepted` / `alpha_equivalent_match_binders_are_accepted` + 类 3 安全阀 | 「cong 传卡住假设」在 L07–L12 必须 Ok；**假命题必须 Err**。改 unify 的 Match×Match 臂会同时动到 6 层 |
| `l07_env_gate_soundness.rs` | `distinct_stuck_forms_still_rejected` / `succ_vs_self_still_rejected` / `different_ctors_still_rejected` | **直接钉 `unification.rs:1431` 那个 env 长度门控的健全性**：去掉 env 判据只许增加可判等，不许减少拒绝 |
| `l07_env_blind_unsound.rs` | 同名主题 | 同上（去掉 env 后的不健全反例） |
| `l07_conversion_properties.rs` | `reflexivity_holds_on_nested_stuck_match` / `reflexivity_breaks_on_decl_stuck_value` | 转换关系的自反性 + 边界 |
| `l07_mul_succ_left_repro.rs` | `l13_success_does_not_depend_on_nat_primops` 等 | mul_succ_left 事故的最小复现；**证明 L13 通过不依赖 primop** |
| `l07_nat_without_msl.rs` | `nat_without_mul_succ_left_is_green_on_l07` / `adding_mul_succ_left_back_is_now_green` / `mul_comm_depends_on_mul_succ_left` | MSL（mul_succ_left）开关的判定谱，含「谁依赖谁」 |
| `l07_msl_workarounds.rs` / `l07_msl_minimal_trigger.rs` | 最小触发 | 改动前后这些 workaround 是否还有必要 |
| `l07_fast_parity.rs` 等 L07..L12 的 `*_fast_parity` | `known_split_mul_succ_left_twin_weaker` / `parity_stuck_match_equation_bounded` / `parity_tests_rs_stuck_match` / `parity_stuck_prim_and_match_mix` | 参考版 ↔ 孪生判等一致；改一侧不通知另一侧 → 红 |
| `l07_l13_output_parity.rs` / `l07_l13_known_diff.rs` | `arithmetic_println_uses_each_layer_nat_form` / `stuck_match_display_uses_each_layer_nat_form` / `known_diff_nat_rendering` | **打印形状**：若改 quote 的 pending/组合方式，输出会漂，这些会红（改之前先确认是否需要同步翻转） |
| `l13_inherited_from_l12{,_b,_c}.rs` | `test_stuck_match_applied_with_outer_binder` / `test_stuck_match_equation_bounded` / `test_stuck_match_nonrecursive_still_equal` / `test_stuck_prim_not_unconditionally_equal` / `test_eq_mul_zero_right` / `test_eq_mul_one_right` | R28 pending 载体的回归（applied-with-outer-binder 就是 #19 的正向钉子）+ 乘法引理 |
| `l13_struct_eq_fastpath.rs` | `stuck_match_self_comparison_resolves` | 结构快路径 |
| `twin_engine_tests.rs` / `engine_parity_report.rs` / `l13_fast_parity.rs` | `twin_matches_reference_on_unchecked_stuck_argument_redex` / `twin_unifies_reduced_nat_primop_against_surface_form` / `parity_stuck_call_arg_order` | 孪生（LSP 默认引擎）与参考版一致 |
| `l13_probe_known19.rs` | #19 探测 | pending 相关的历史口子 |
| `prelude_engine_quirks.rs` | 字面量护栏 4 条 | 与转换无关，但同属 prelude 装载面（别顺手弄红） |

**一句话**：改 unify/force/quote 至少要跑
`cargo test --features l13a --lib`（含 `nat_pow_and_mul_lemmas`）+
`--test stuck_match_eq_l07..l12` + `--test l07_env_gate_soundness` +
`--test l13_inherited_from_l12{,_b,_c}` + `--test l07_l13_output_parity`。
最省事、也最不容易漏的做法是跑一次全量（E 队已跑，见 §2.1）——但那要 80s 且会排锁。

## 6. 被证伪 / 被确认的假设（本轮）

1. **被证伪**：「手写一个三层 distrib 形状（`cong (nat_add n) ih`）就是 #18 的最小复现」。
   实测它在 force-off 下**仍然 Err**，而真实源码 mini-prelude 在 force-off 下 **Ok**。
   原因是那个手写证明**本身缺 `add_assoc/add_comm` 链**（不是转换 bug，是证明不完整）。
   ⇒ 已从闸门删除，避免留一行「永远 PASS baseline」的误导行。**目标行必须用真实源码**
   （`target-real-nat-mini-prelude`，op+eq+nat 截到 `def mul_assoc` 之前）。
2. **被确认（独立复现 lead）**：force 侧组合关掉后，真实 nat 源码里 #18 直接变 Ok；
   nat 段 0 败；而两个安全阀（假命题）仍 Err、两个 cong 对照仍 Ok。
   ⇒ 「force 组合是充分原因」在**不经 prelude 装载器、无 primop、无 Val::Nat 压缩**的
   纯源码口径下同样成立（排除了 §「#18 只是 primop/压缩差异」的解释）。
3. **被确认**：三个用户程序在两种模式下判定完全一致（basic nat Ok / bool.not Err /
   list.length Err），即「prelude 里 #18 失败」**不改变**用户可见判定——排除了
   「用户输掉的只是 prelude 内部」这种自我安慰：一旦有程序用 `mul_distrib_left`
   （如 L13 的 `nat_pow_and_mul_lemmas`），用户就真的拿不到结果。

## 7. CLI 复现（三个用户程序，与 §2.2 的 `user-*` 行同路径）

    $dir='tmp\e_user'; New-Item -ItemType Directory -Force $dir | Out-Null
    Set-Content -Path "$dir\basic_nat.typort"  -Value @('def x: Nat = 2 + 3','println x')
    Set-Content -Path "$dir\bool_not.typort"   -Value @('def f(b: Boolean): Boolean = b.not')
    Set-Content -Path "$dir\list_length.typort" -Value @('def f(xs: List[Nat]): Nat = xs.length')
    cargo build --features l13a --bin l13a
    .\target\debug\l13a.exe check --prelude tmp\e_user\basic_nat.typort tmp\e_user\bool_not.typort tmp\e_user\list_length.typort

实测输出（2026-12-08，exit=1 因有两个 Err，属预期）：

    == tmp\e_user\basic_nat.typort
    Ok
      decls parsed=2 bridged=2  parse_errors=0  bridge: clean
    Nat::succ(Nat::succ(Nat::succ(Nat::succ(Nat::succ(Nat::zero)))))
    == tmp\e_user\bool_not.typort
    Err(Boolean has no field not)
      decls parsed=1 bridged=1  parse_errors=0  bridge: clean
    == tmp\e_user\list_length.typort
    Err(List has no field length)
      decls parsed=1 bridged=1  parse_errors=0  bridge: clean

注意：三条各重装一次 prelude（core+HDL+show），整批 **10.6s**；单跑一条约 3.5s。
`2 + 3` 打印成一元链而非 `5` 是**现状**（L13a 没有 decimal 显示），已按现状钉住。

## 8. 已知局限（诚实清单）

- 闸门只覆盖 **core prelude**；HDL 段（`prelude_cxt_diag(_, true)`）只经三个用户程序的
  `include_hdl=true` 间接碰到，没有单独失败集基线。若修法动到 HDL 相关 decl，需补一行。
- `L13A_FORCE_COMPOSE=eager` 模式**未编码**基线：它会让 nat 回退到 #16 mul_succ_left，
  与默认不同；跑闸门时会走 `default` 的期望表并大概率报 REGRESSED。**这是有意为之**
  （eager 不是候选修法）；若要评估 eager，先跑 `E_CALIBRATE=1` 再补 `ALLOWED_EAGER`。
- 闸门的 `(file,index,name)` 键**不含错误文案**：同名同位置的 decl 若改坏成另一种错
  （例如从 unify 错变成 panic），只要 `name` 还在集合里就只看得到 `PRELUDE-FAIL`
  那一行——所以 §3 的结构性断言（禁 parse/panic 等）是必需的，不要删。
- 「失败集只许变少」这个规则允许**假绿**：若某个修法让 #18 因为别的错误提前成功（例如
  `name not in scope` 把依赖它的 #19/#40 也一起「变绿」），计数会下降但语义更糟。
  这类风险由 §3 的 5 条固定形状（2 假命题 + 2 对照 + 目标行）兜住，而不是靠 prelude 计数。
