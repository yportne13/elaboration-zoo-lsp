# L07 ↔ L13 跨层 known-diff 登记表

> 2026-11-24 建立（UPGRADE-L13-PLAN.md P5）。用途：把两版**当前**的行为差显式登记，
> 而不是假装它们该一致。每条形如「差异 / 锚点 / 是否计划修复 / 锁定它的测试」。
> 判定规则：**接受/拒绝判定必须一致**（共有语义内核）；渲染文本**故意不同**；
> L13 明确放宽的少数规则登记为已知分叉。

## 1 已锁定（有测试）

| # | 差异 | L07 | L13 | 测试 |
|---|---|---|---|---|
| 1 | `def` 撞构造子裸名 | 报 `redefine succ` | **接受**（裸名让位给构造子） | `tests/l07_l13_known_diff.rs::known_diff_redefine_ctor_name` |
| 2 | Nat 渲染 | `Nat::succ(Nat::succ(Nat::zero))` | 原生 `2` | `tests/l07_l13_known_diff.rs::known_diff_nat_rendering` |
| 3 | 8 个纯共有 CORE 程序 | 判定一致 | 判定一致 | `tests/l07_l13_known_diff.rs::core_programs_keep_the_same_verdict` |
| 4 | 缺失模式诊断形状 | 单句中文，指向模式 span | 单句中文（本轮由 3116 字符的定长通配见证改为 `match 不完整：缺少构造子 succ`） | `tests/l13_diag_shape.rs` |

## 2 已知但未锁定（需要单独决断）

| # | 差异 | L07 锚点 | L13 锚点 | 影响 | 计划 |
|---|---|---|---|---|---|
| 5 | 不可达臂文案 | `分支不可达：模式 succ(n) 被前面的通配臂遮蔽` `pattern_match.rs:325-330` | `unreachable pattern: n`（指绑定名不指模式） | 用户可见文案退化 | 待定 |
| 6 | 精化载体 | σ 显式替换（`Val::VSub` / `frcs` / `subst_cxt`） | `update_cxt` + `refresh` | 同一 GADT 程序走两条路径 | **不修**（FINAL §7 路线 1：产品层独立维护） |
| 7 | 覆盖义务方向 | Undecided 按可达 ⇒ 要求覆盖 `pattern_match.rs:402-411` | Undecided 不计义务 `:203-214,653-659` | L13 可能静默接受非穷尽 match | **R22：已有具体实例** —— `tests/l13_inherited_from_l12_b.rs::test_occurs_check_transitive_chain`（L12 以 `x ≐ succ x` 判 Absurd→不可达报错；L13 把它归一成 **Undecided**，按产品口径不计义务 ⇒ 静默接受）。同一程序 L12 reject / L13 accept，**判定层差异** |
| 8 | `struct_eq` 结构快路径 | 有（`struct_eq.rs`，Match/Match 先试快路径） | 无 | 卡住 match 自比较成功率不同 | 待定 |
| 9 | 观测面载荷语义 | `check_issues:(decl 下标, 行)` / `println_spans` 真串 / `failed_decls` 有序 Vec | `Vec<String>` / 恒空 / `HashSet` | 消费端契约不同 | 待评审（涉及 LSP 消费方） |

| 10 | 孪生燃料 | `Fuel=Cell<u32>` 共享池，`(fuel exhausted)` 尾注 | force 无 fuel、unify 顶层写死 100、墙钟 `eval_budget` | 终止点确定性不同 | **不修**（产品选择） |
| 18 | 传递 occurs（两跳环 `x ≐ succ x`） | `occurs_transitive` 使该臂判不可达 → 单臂 match 报非穷尽 | **接受**（Ok） | 判定层差异 | `tests/l13_inherited_from_l12_b.rs::test_occurs_check_transitive_chain`（`#[ignore]`） | **归入 #7**（R22 实测：不是孪生缺 `occurs_transitive`——L13 **参考版**也接受；根因是 Undecided 不计覆盖义务，见 #7 行） |
| 21 | 不可达臂诊断的 **span 落点** | 指向被遮蔽的**构造子**（`zero`，`72..76`） | 指向匹配的 **scrutinee**（`n`，`72,73`） | 诊断精度（判定一致，都报不可达） | `tests/l13_inherited_from_l12_d.rs::error_carries_pattern_span`（`#[ignore]`，R34 实测） | **待定**（改它要动 pattern_match 的报错锚点） |
| **17** | **`get_global` 缺名 / 卡住 Decl 与 `String` 的合一**（原 §2 条目） | **R37 修复**：移植 L12 的**宽松合一臂** `String ↔ 卡住 Decl`（`loose_string` 助手，P8 收窄纪律原样：未知名+空 spine 放行 / 已登记名按登记类型递归 / 未知名带实参判 Undecided）。**关键是臂的位置**：R36 把它放在 `LiteralType` 臂旁，而 `(Val::Decl(..), _)` 的通配**在它之前** ⇒ 永远不可达（探针零命中）；R37 移到通配之前，L12 的 DEMO 全串立即通过（`tests/l13_inherited_from_l12_e.rs::test_demo`，已从 `#[ignore]` 转绿）。零回归：lib 625 / parity 641 / examples 5/5 逐字节不变。 |

## 3 本轮已修复（不再是差异）

| # | 项 | 说明 |
|---|---|---|
| 11 | L13 缺失模式诊断 3116 字符 | 改为只打构造子名，1 行 < 200 字符；参考版 + 孪生同步 |
| 12 | L13 缺 `pretty` 深项保护 | 补 `MAX_DEPTH = 1024`（`indent` 计数器，无 thread_local 回退坑） |
| 13 | L13 缺 `TYPORT_UNIFY_FUEL` 环境覆盖 | 补 `unify_fuel_budget()`（OnceLock，缺省 4096，未设置时逐位不变） |
| 14 | L13 ‘MATCH_CMP_BUDGET’ 文档说记 `Undecided`、代码记 `Fuel` | 注释订正为 `Fuel` 分档，与代码一致 |
| 15 | 孪生 parity 被 feature 关成空跑 | `tools/gate_l13.ps1 -TwinParity` 恢复真实运行（`--features l13-twin`） |
| **16** | **孪生 hover 绑定器命名**（原 §2 条目） | **R21 修复**：孪生 `render_typ_pretty` 去掉 `observe` 闸，与参考版 `elaboration.rs` 的 `vtyp_pretty` 同口径（无条件算）。**根因实测**：孪生 prelude 段 `observe=false` → decl 条目 `typ_pretty=None` → 使用处只能实时渲染，那时 `names` 已含该 binder → `pretty::fresh` 加撇号。修复后 **`-Full` parity 641/641 全绿**（此前 640/641）。代价实测：prelude-core 43–47ms → 43–45ms（**无可测差异**） |
| **20** | **荒谬嵌套模式的空诊断**（原 §2 条目） | **R25 修复**：`unify_pm` 的 9 处「索引方程无解」分支原本一律 `Error(span.map(|_| ""))` —— 空文案。现各自给出真实文案（`elaboration.rs` 顶部 `CROSS_TYPE` / `DIFFERENT_CTOR` / `NAT_DISAGREE`）。**判定未变**（仍拒绝）；所有调用点要么丢弃 Err、要么按 `is_err` 分流，无人比对文本。该用例已从 `#[ignore]` 转绿，并加了「诊断不得为空」的反向断言。 |
| **19** | **卡住 match 被外层变量实参应用**（原 §2 条目） | **R28 修复（根因）**：给 `Val::Match` 补回 `pending: Vec<(Rc<Val>, Icit)>`（L12 口径）：`v_app` 累积实参而非 splice 进分支体；`force`/`frcs` 携带并消费 `pending`；`struct_eq` 与 `unify` 的 Match 臂**比较 pending 值**（L12 守卫测试 `test_struct_eq_compares_match_pending_values` 强制这条）。`l13_probe_known19` 的 6 条探测器**全部转绿**（此前 3 红 3 绿）。R24 的 `DanglingLevel` 降级护栏保留为第二道防线。**R38 补记**：`l13_inherited_from_l12_b::test_stuck_match_applied_with_outer_binder` 也从 `#[ignore]` 转绿（该钉原先断言「保持 match 形态」，L13 实际打 η 展开的 `m => j => pick(j, m)` —— 断言已按 L13 口径改写，核心三条保留：不 panic / 实参可见 / 未被 quote 进分支体）。 |

## 4 维护规则

1. 新增已知分叉：先往本表加行，再加测试（列表在前、断言在后）。
2. 修掉一条：从 §2 移到 §3，并在对应测试里把「记录差异」改成「断言一致」。
3. 本表的每条都要能被 `cargo test --release --test l07_l13_known_diff` 或 `--test l13_diag_shape` 覆盖到；
   未锁定的条目要写清楚为什么不能锁（通常是缺跨层语料）。