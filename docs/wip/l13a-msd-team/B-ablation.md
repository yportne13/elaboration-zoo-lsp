# B 队 · L13a 开关消融矩阵（task-3）

日期：2026-12-08（Asia/Shanghai） · 执行：b-ablation · 测试：tests/team_b_ablation.rs
状态：完成。矩阵 17 格、每格独立进程；原始数据在 target/team_b_ablation-report.txt。

## TL;DR（先给结论）

1. **nat 链的首败由 force 侧组合重写单独造成**。`L13A_FORCE_COMPOSE=off` 时 core prelude 的
   nat 失败 3 → 0（#18 mul_distrib_left、#19 mul_assoc、#40 pow_add 全部消失），
   且 **不引入任何新失败**（38 个失败集合严格缩小为 35 个，消除的正好是这 3 条）。
   四格单例（msl/mcomm/mdistrib/massoc）全部 Ok。
2. **unify 侧组合（`L13A_NO_COMPOSE=1`）在 force-off 之后无存在价值**：6 个 off 格
   （READBACK gate 3 档 × NO_COMPOSE 2 档）全部 35 败 / nat 0 败，集合完全相同，没有格变坏。
   但在 force-on 下它有价值：`NO_COMPOSE=1` 让 nat 失败 3 → 7（首败前移到 #14 mul_zero_left）。
   所以「force 与 unify 双关」不是等价配置。
3. **回读门控 `L13A_READBACK_GATE=always|never` 对上述失败集合零影响**：12 个基础格里
   每个 gate 的失败集合与 envlen 逐条相同（不是计数相同，是集合相同）。
4. **fixpoint 不是修复而是新伤害**：`COMPOSE_MODE=fixpoint` 在 on 下多出 nat#45
   factorial_succ（38 → 39），在 off 下把 nat 失败从 0 拉回 4（#18/#19/#40/#45）——
   fixpoint 既救不了 mul_distrib_left，还会破坏 force-off 的全绿。
5. **eager 是死路**：force=eager 首败前移到 nat#16 mul_succ_left（41 败，新增
   #16/#17/#45），fixpoint、NO_COMPOSE 都救不回来。
6. **最小修复候选：删除 force 侧「臂体又是卡住 match → 组合一层」块（mod.rs 1310–1332，
   功能代码 1318–1332），保留 unify 侧组合**。删除后的行为已被第 7–12 格实测：nat 全绿、
   core 38 → 35、首败前移到 bool #6（与 inherent impl 相关的既有失败），无新增失败。
7. **a9410f00 的「同名全局 + 实参逐对相等」短路已经接管 mul_succ_left**：force-off 下
   msl 单例 Ok，完整 nat 装载也无 msl 失败。force 侧组合块现在没有服务对象，只剩副作用。

## 复跑方式

```powershell
cargo test --features l13a --test team_b_ablation -- --nocapture
```

输出会打印完整矩阵 + 差集 + 每格原始 BREAD 证据，同时写
`target/team_b_ablation-report.txt`（不入库，随 target 清理）。测试自身用
`std::process::Command` 把当前测试二进制按格重新拉起（子进程只跑 `cell_runner`），
因为所有开关都是进程级 `LazyLock`，同一进程只能测一格。

## 测量口径

- (a) 完整 core prelude：`L13a_hybrid::prelude_cxt_diag(&mut Infer, false)`
  （顺序 op → eq → nat → …；失败继续装载），记录 core 失败 decl 总数、nat 失败数、
  nat 首败（file / 文件内 decl 序号 / 名字 / 错误首行）与装载墙钟。
- (b) 单例：mini-prelude = op + eq + nat[..目标 decl] + 目标 decl，走
  `L13a_hybrid::check(src, 0)`。四个目标按依赖顺序 msl → mcomm → mdistrib → massoc；
  check 首败即停，因此先单独检查 msl 前缀，已确定首败后的后续目标记为
  Blocked（该环境下依赖已缺失，事实状态是不可精化，不是「独立判等失败」）。
- (c) 差集：以第 1 格（HEAD 默认）的失败集合为基线，key = file#decl序号:name；
  每格逐条列新增（+）与消除（-）。
- (d) 所有引擎调用包 `catch_unwind`；每格一个干净子进程，父进程先 env_remove 全部
  `L13A_*` 再按格设置。

## Q1 矩阵（17 格）

列：core = core prelude 失败 decl 总数；nat = nat.typort 失败数；首败 = nat 首败；
msl/mcomm/mdistrib/massoc = 单例判定（Ok / Err / Blk=Blocked）；
load = prelude 装载 + 四个单例的墙钟（ms，机器共享、只作量级参考）。

| # | FORCE_COMPOSE | NO_COMPOSE | READBACK_GATE | COMPOSE_MODE | core | nat | nat 首败 | msl | mcomm | mdistrib | massoc | load ms |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | on（默认） | 未设 | envlen（默认） | one（默认） | 38 | 3 | #18 mul_distrib_left | Ok | Ok | Err | Blk(#18) | 56 |
| 2 | on | 未设 | always | one | 38 | 3 | #18 mul_distrib_left | Ok | Ok | Err | Blk(#18) | 56 |
| 3 | on | 未设 | never | one | 38 | 3 | #18 mul_distrib_left | Ok | Ok | Err | Blk(#18) | 57 |
| 4 | on | 1 | envlen | one | 42 | 7 | #14 mul_zero_left | Blk | Blk | Blk | Blk | 55 |
| 5 | on | 1 | always | one | 42 | 7 | #14 mul_zero_left | Blk | Blk | Blk | Blk | 53 |
| 6 | on | 1 | never | one | 42 | 7 | #14 mul_zero_left | Blk | Blk | Blk | Blk | 53 |
| 7 | off | 未设 | envlen | one | 35 | 0 | — | Ok | Ok | Ok | Ok | 64 |
| 8 | off | 未设 | always | one | 35 | 0 | — | Ok | Ok | Ok | Ok | 61 |
| 9 | off | 未设 | never | one | 35 | 0 | — | Ok | Ok | Ok | Ok | 70 |
| 10 | off | 1 | envlen | one | 35 | 0 | — | Ok | Ok | Ok | Ok | 77 |
| 11 | off | 1 | always | one | 35 | 0 | — | Ok | Ok | Ok | Ok | 66 |
| 12 | off | 1 | never | one | 35 | 0 | — | Ok | Ok | Ok | Ok | 60 |
| 13 | eager | 未设 | envlen | one | 41 | 6 | #16 mul_succ_left | Err | Blk | Blk | Blk | 59 |
| 14 | eager | 未设 | envlen | fixpoint | 41 | 6 | #16 mul_succ_left | Err | Blk | Blk | Blk | 61 |
| 15 | eager | 1 | envlen | one | 41 | 6 | #16 mul_succ_left | Err | Blk | Blk | Blk | 61 |
| 16 | on | 未设 | envlen | fixpoint | 39 | 4 | #18 mul_distrib_left | Ok | Ok | Err | Blk(#18) | 77 |
| 17 | off | 未设 | envlen | fixpoint | 39 | 4 | #18 mul_distrib_left | Ok | Ok | Err | Blk(#18) | 157 |

注：Blk(#18) = massoc 因 mul_distrib_left 未进入环境而被阻断（完整 prelude 的继续语义下，
#19 的实际错误是 `name not in scope: mul_distrib_left`）。单例的 Err 判定不依赖
错误文案，只看 check 是否 Ok。

## 每格原始首败（错误首行，截断）

以下为 nat 首败的原始错误首行（完整未截断文本见 target/team_b_ablation-report.txt）：

- **#1 on/0/envlen/one（HEAD 默认）**
  `nat#18 mul_distrib_left`：
  `can't unify Eq[[Nat], (match (match k { case zero => a; case succ(n) => succ (nat_add a n) }) { case zero => match zero { case zero => n; case succ(n) => succ (nat_add n n) }; case succ(n) => match (nat_add n (nat_mul n ...`
- **#4 on/1/envlen/one（NO_COMPOSE=1）**
  `nat#14 mul_zero_left`：
  `can't unify Eq[[Nat], (match k { case zero => match zero { case zero => Nat::zero; case succ(n) => succ (nat_add Nat::zero n) }; case succ(n) => match (nat_add Nat::zero (nat_mul Nat::zero n)) { case zero => Nat::zero; ...`
- **#7 off/0/envlen/one**：无 nat 失败；首败为 `bool#6 Boolean :: redefine $trait_name$Boolean`。
- **#13 eager/0/envlen/one**
  `nat#16 mul_succ_left`：
  `can't unify Eq[[Nat], (match k { case zero => match k { case zero => match zero { case zero => Nat::succ(n); case succ(n) => succ (nat_add Nat::succ(n) n) }; case succ(n) => match (nat_add n (nat_mul n n)) { case zero => ...`
- **#16 on/0/envlen/fixpoint**
  `nat#18 mul_distrib_left`（错误形态与 #1 不同：组合后的 `match k { case zero => match n { ... } }`）：
  `can't unify Eq[[Nat], (match k { case zero => match n { case zero => match a { case zero => zero; case succ(n) => nat_add n (nat_mul n n) }; case succ(n) => succ (nat_add (match a ...`

## (c) 相对 HEAD 默认的失败集合差（逐条）

基线 38 败 = nat 3（#18/#19/#40）+ 其余 35（bool 5、option 2、result 3、order 1、vec 2、
either 4、list 16、nonempty 2；全部是 trait/impl 解析或 inherent impl 相关，与 match 组合无关）。

| 格 | 差集 |
|---|---|
| 1 on / 0 / envlen / one | 新增 0，消除 0（基线） |
| 2 on / 0 / always / one | 新增 0，消除 0 |
| 3 on / 0 / never / one | 新增 0，消除 0 |
| 4 on / 1 / envlen / one | **新增 4**：nat#14 mul_zero_left、nat#16 mul_succ_left、nat#17 mul_comm（name not in scope: mul_zero_left）、nat#35 mul_one_left；消除 0 |
| 5 on / 1 / always / one | 同 #4 |
| 6 on / 1 / never / one | 同 #4 |
| 7 off / 0 / envlen / one | 新增 0，**消除 3**：nat#18 mul_distrib_left、nat#19 mul_assoc、nat#40 pow_add |
| 8 off / 0 / always / one | 同 #7 |
| 9 off / 0 / never / one | 同 #7 |
| 10 off / 1 / envlen / one | 同 #7（失败集合与 #7 逐条相同） |
| 11 off / 1 / always / one | 同 #7 |
| 12 off / 1 / never / one | 同 #7 |
| 13 eager / 0 / envlen / one | **新增 3**：nat#16 mul_succ_left、nat#17 mul_comm（name not in scope: mul_succ_left）、nat#45 factorial_succ；消除 0 |
| 14 eager / 0 / envlen / fixpoint | 同 #13（fixpoint 未改变 eager 的失败集合） |
| 15 eager / 1 / envlen / one | 同 #13（NO_COMPOSE 也未改变） |
| 16 on / 0 / envlen / fixpoint | **新增 1**：nat#45 factorial_succ；消除 0（#18/#19/#40 仍在） |
| 17 off / 0 / envlen / fixpoint | **新增 1**：nat#45 factorial_succ；消除 0（相对基线）；相对 #7 则多出 #18/#19/#40/#45——fixpoint 把 force-off 的收益全部抵消 |

结论性观察：

- gate 的 envlen/always/never 在**所有** 12 个基础格中给出逐条相同的失败集合：
  该门控在这个 bug 上没有可观测作用，既救不回也弄不坏。
- NO_COMPOSE 与 FORCE_COMPOSE 有交互：force-on 时关掉 unify 组合会多坏 4 条 nat；
  force-off 后关不关完全一样。**两个开关不是独立的冗余**，但「删 force 块」之后
  unify 组合在 core prelude 上成为无观测作用（可保留，不是必须）。
- eager 的损伤是「组合过早」：scrutinee 还是卡住 match 时就组合，反而让 msl 两侧
  停在新的不同嵌套深度；fixpoint 无法弥补。
- fixpoint 在 off 下能制造失败（nat#18 等重新出现），说明「fold 到不动点」不是
  更保守的归一，而是改变了判等路径，必须单独评估。

## Q1：force 侧组合是 nat 链失败的充分原因吗？

是（就本矩阵测到的 nat 链而言）。证据链：

1. 只把 `FORCE_COMPOSE` 从 on 改成 off，core 失败 38 → 35，nat 3 → 0，
   差集恰为 {#18,#19,#40}，无任何新增失败（第 7–12 格）；
2. 四格单例同时转 Ok（msl/mcomm/mdistrib/massoc），说明不是「换个地方失败」；
3. 恢复 on（第 1–3 格）立刻复现 #18，且 gate 三档完全一致——不是门控噪声；
4. eager 进一步加码同一机制时首败前移而不是后移（第 13 格），方向一致。

注意范围限定：force 块只解释 nat 链。core 其余 35 个失败在 force-off 下原样存在，
首败变成 bool#6（`redefine $trait_name$Boolean`），属于另一条（trait/impl 解析）问题线。

## Q2：force-off 是否单独充分？unify 侧组合还有价值吗？

- **对 nat 链单独充分**：6 个 off 格（gate 3 × NO_COMPOSE 2）全部 35 败 / nat 0 败，
  且与 #7 的失败集合逐条相同。不需要任何 gate 或 fixpoint 辅助。
- **unify 侧组合在 force-off 之后没有可观测价值**：off × {NO_COMPOSE 未设, 1} × 3 gate
  全部相同；没有格因为关掉 unify 组合而变坏。因此它既不是 mul_distrib_left 的原因，
  也不是删除 force 块后的必需补偿。
- **但不要据此删除 unify 侧**：在 force-on 下 `NO_COMPOSE=1` 会新增 4 条 nat 失败
  （#14/#16/#17/#35），说明当前 HEAD 的默认行为仍依赖它；它只是不再被 mul_distrib_left
  这组输入需要。删除 force 块后再评估才是安全的（本矩阵只覆盖 core prelude + 4 单例）。

## 附加：READBACK_GATE 与 COMPOSE_MODE=fixpoint 各自救回了什么？

- `READBACK_GATE`：什么都没救。envlen / always / never 在 12 个基础格上失败集合逐条相同；
  在 on 下首败始终是 #18，off 下始终全绿。
- `COMPOSE_MODE=fixpoint`：没有让任何一对目标同时绿。on+fixpoint 仍 #18 失败且多 #45；
  off+fixpoint 反而把 #18/#19/#40 重新引回并多 #45。eager+fixpoint 仍是 #16 失败。
  **建议不要把 fixpoint 作为修复方向**；它是本次实验里唯一会主动制造新失败的开关。

## Q3：删掉 force 块会牵连谁？`compose_case_trees` 全部调用点

grep 口径：`compose_case_trees` / `L07_COMPOSE` / `case-tree` / `分配律`（源码 + 测试注释）。

| 章 | 定义 | 调用点（file:line） | 默认启用？ |
|---|---|---|---|
| L13a_hybrid | mod.rs:3334 | mod.rs:1275（eager 块：scrutinee 仍是卡住 match 时组合） | 否（`FORCE_COMPOSE=eager` 才走） |
| L13a_hybrid | 〃 | **mod.rs:1323（force 块：臂体值又是卡住 match 时组合）** | **是（HEAD 默认，本 bug 来源）** |
| L13a_hybrid | 〃 | unification.rs:1338、1348（unify 两侧各组合一层） | 是；`L13A_NO_COMPOSE=1` 可关 |
| L13a_hybrid | 〃 | unification.rs:1650（`collapse_stuck_match`，fixpoint 折叠） | 否（`COMPOSE_MODE=fixpoint` 才走） |
| L07_sum_type | mod.rs:2851 | mod.rs:1252（force 块：scrutinee force 成 Match 时组合） | **否**（`L07_COMPOSE` 环境变量才启用，注释明写默认关闭） |
| L07_sum_type | 〃 | unification.rs:1229（unify 单侧组合，先于 scrutinee 比较） | 是（无开关） |
| L07_sum_type | 〃 | tests.rs:41（注释 + `shift_tm` 语义断言） | 测试 |
| L08–L12 | 无 | **0 命中**：`compose_case_trees` / `L07_COMPOSE` / case-tree / 分配律 全无 | — |
| L13_namespace（参考实现） | 无 | **0 命中**：参考版完全没有 case-tree 组合 | — |

推论：

1. **没有「每一章同一份 block」**。L07 有 force 侧组合（默认关）与 unify 侧组合；
   L08–L12 在 copy-forward 时**没有**带上这段（故 0 命中）；L13 参考实现也没有。
   L13a 的 force 块是混合层重新加回来的，且与 L07 形态不同（L07 在 scrutinee 被
   force 成 Match 时组合；L13a 在分支选中后臂体值又是 Match 时组合）。
2. **删除 L13a 这一处不影响任何别章**：`compose_case_trees` 在 L13a 内是 module 私有
   fn（mod.rs:3334，非 pub），没有被跨章引用；L07–L12/L13 各有独立编译单元与自己的
   （或没有）组合实现。别章只读，无需改动。
3. 删除后 L13a 内仍有 3 个调用点（unification.rs:1338/1348/1650），`compose_case_trees`
   **不会变成死代码**，也不会触发 unused 警告；unify 侧与 fixpoint 实验保持原样。
4. provenance：`git log -S'臂体再次卡在卡住值上' -- src/L13a_hybrid/mod.rs` 命中
   bd1312e7（fix(L07,L13a): 卡住 match 失败分档）。该块的自述注释明确写着它是为
   mul_succ_left 而加（mod.rs:1304–1316）；a9410f00 的同名全局短路之后，这一依据
   已被 force-off 实测否定（msl 在 force-off 下仍 Ok）。

## Q4：定向回归（lib 测试，default vs force-off）

命令（每个 filter 两次，第二遍先设进程级环境变量）：

```powershell
cargo test --features l13a --lib stuck_match
$env:L13A_FORCE_COMPOSE='off'; cargo test --features l13a --lib stuck_match
```

| filter | 默认 | FORCE_COMPOSE=off | 差异 |
|---|---|---|---|
| `stuck_match` | 31 passed / 1 failed（exit 101） | 31 passed / 1 failed（exit 101） | 无 |
| `msl` | 0 passed / 0 failed（1334 filtered） | 0 passed / 0 failed（1334 filtered） | 无（lib 层没有名字含 msl 的测试；l07_msl_* 是集成测试，不在 --lib 内，交给 E 队全量） |
| `coverage` | 19 passed / 0 failed | 19 passed / 0 failed | 无 |

唯一失败的测试与开关无关：

`L13_namespace::legacy_tests::test_stuck_match_application_does_not_panic`
在 `src/L13_namespace/mod.rs:4595` 触发
`debug_assert!(pending.is_empty(), "quote of a stuck match with pending args")`。
它位于 L13 参考章、不读任何 `L13A_*` 环境变量；default 与 force-off 失败点、计数完全
相同，属既有已知失败（测试名本身就说明是「不要 panic」的钉子）。**force-off 未引入回归。**

## Q5：最小修复候选

**改动（只读建议，B 队不动 src）：删除 src/L13a_hybrid/mod.rs 的 force 侧组合块。**

- 功能代码：**1318–1332**（`if !matches!(*FORCE_COMPOSE_MODE, ForceComposeMode::Off) { ... }` 整个 guard + body）。
- 推荐一并删除：**1310–1332**（1310–1317 是只描述该块的注释；留着会变成误导性死注释）。
- 保留：**1333** `return self.force(decl, v);`（分支选中后的正常回读路径）。
- 锚点（若行号漂移）：注释「臂体再次卡在卡住值上」/ 条件 `ForceComposeMode::Off`。

**预期影响面**

- `prelude_cxt_diag(false)`：core 失败 38 → 35；nat 失败 3 → 0；首败从 nat#18
  前移到 bool#6（既有、无关的 trait/impl 线）；失败集合严格缩小，无新增。
- 四单例 msl/mcomm/mdistrib/massoc 全 Ok。**force-off 实测 msl 仍过**：mini-prelude
  Ok（17–21 ms），完整 nat 装载无 msl 失败（对照 #13 eager 才出现 msl 首败）——
  a9410f00 的「同名全局 + 实参逐对相等」短路已独立接管，force 块不再服务它。
- 6 个 gate × NO_COMPOSE 组合全部 35/0，与 #7–#12 逐条相同；README/诊断里
  「mul_distrib_left 装载失败」可撤掉。
- 用户程序的行为 = 当前 `L13A_FORCE_COMPOSE=off` 的行为（该环境开关恰好只门控这一块；
  另一处 force 侧组合是 eager 块 1275，默认不走且实测有害，可另行删除）。
- 代价：删除约 15 行功能代码 + 8 行注释；不新增 API、不改数据结构；force 的
  ι-归约（scrutinee 已是构造子时选分支，mod.rs:1288–1297）保持不变，只是不再做
  「臂体又是卡住 match → 再组合一层」的额外归一。**这不是关掉归约机制，是删掉一段
  已经没有服务对象、且会改变规范形深度的重写。**

**一句话论证**

该 block 是 a9410f00 之前为 mul_succ_left「展开一层 vs 再 split 一次」的形态差写的
workaround；a9410f00 的「同名全局 + 实参逐对相等」短路已经让 mul_succ_left 在
force-off 下通过（本次实测：mini-prelude Ok、完整 nat 装载 0 失败），而它继续把
mul_distrib_left 的 match-of-match 归一成 unify 侧无法对齐的形态，制造 #18/#19/#40。
删掉它 = 移除已死的 workaround，把结构比较交还给 unify 侧已有的组合规则。

**验证建议**

- 落地后跑 E 队全量（含 HDL / 用户样例）；本测试的格 #1（默认）应变成今天的格 #7
  数值：nat 0 败、core 35 败、首败 bool#6。
- 若要把它钉成回归，建议在 E 队验收闸门里加一条：`prelude_cxt_diag(false)` 的
  nat 失败数为 0（不要把 35 这个数字钉死——它属于另一条问题线，会随 trait/impl 修
  复变化）。
- 不建议同时删除 unify 侧组合：force-on 下 NO_COMPOSE=1 会新增 4 条 nat 失败，
  说明它仍在服务当前默认路径；删除它是独立实验。

## 风险与边界

- 本矩阵只覆盖 **core prelude（include_hdl=false）+ 4 个 nat 单例**；HDL prelude、
  用户程序、LSP 路径未测，不能据此宣称「删除后全局无回归」。但失败集合严格缩小
  （38 → 35，无新增）是强证据；E 队全量是最终闸门。
- mini-prelude 的 check 首败即停：表中 Blocked 表示「依赖已缺失」，不是对该 decl
  的独立判等结论；完整 prelude 的诊断（继续装载）才是计数权威。
- 单例构造假设 op → eq → nat 顺序且只截取目标 decl 之前的 nat 声明；这四个 decl
  的依赖都落在该前缀内（mul_assoc 依赖 mul_distrib_left，已包含在它的前缀里）。
- 开关是进程级 LazyLock；矩阵每格一个干净子进程，父进程先清空 `L13A_*`。
- 墙钟是共享机器上的量级参考（prelude 装载 53–157 ms，子进程 80–300 ms），不作为
  性能结论；force-off 通常不慢于 force-on（少做归一）。
- 行号对应测量时工作树（src/L13a_hybrid/mod.rs、unification.rs 已有 lead 的未提交
  实验改动）；若被改动，用上面的文本锚点定位。

## 证据位置

- 可复跑测试：tests/team_b_ablation.rs（17 格；`cargo test --features l13a --test team_b_ablation -- --nocapture`）。
- 原始逐格证据（矩阵表、差集、每格 BREAD 行、结论键）：target/team_b_ablation-report.txt
  （由测试生成，target 清理后消失；重跑即重建）。
- 每格 BREAD 行格式：`BREAD|LOAD|…`、`BREAD|FAIL|file|index|name|err`、
  `BREAD|NATFIRST|…`、`BREAD|PREFIX|…`、`BREAD|TARGET|name|Ok/Err/Blocked|ms|msg`、
  `BREAD|END`。
