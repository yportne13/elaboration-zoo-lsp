# T5 孪生 parity / L08–L12 外传 / 诚实清单核对

> 角色：chain（T5，task-5）。对象：HEAD 06f3ac29；工作树未跟踪文件（AGENTS.md、docs/review-l07-design-2026-12-07/、tests/tmp_probe_decl.rs 及各成员探针）不计。
> 证据分级：**[推导]** / **[读码]**（当前 HEAD 行号）/ **[实测]**（命令 + 关键输出）/ **[未证]**。

## 0. 结论摘要（10 行）

1. **孪生不是「语义等价、仅诊断分档差异」**：实测 **3 例判定分裂、两个方向**——ref Err / twin Ok（P3 三档缺失绕开覆盖义务，A1/B1）与 ref Ok / twin Err（规范形判等捷径未镜像，S1）。README §7.1:391-396 与 8f2116d1 提交信息的「健全性等价」被实测反驳。
2. **未登记的孪生语义偏差至少 4 条**：①P3 三档/覆盖口径（实测分裂）；②2026-12-03 规范形判等未镜像（实测 ref Ok / twin Err）；③2026-12-05 case-tree composition 未镜像；④P5 meta 环守卫未镜像。另有 2 条口径差：预算计数（ref 可烧 2 次/twin 1 次）、快路径 `p1 == p2` 未改 alpha_eq。
3. **L08–L12 参考版已继承 P3 与慢路径 alpha_eq**（`Walk::Undecided` 齐全；3c966924 的 note 三处 + alpha_eq 在位），所以 README §7.2/§10 的「L08 尚未迁移三档、仍报旧口径（见 L08 README §6）」**是错的**——L08 README §6 说的是 **L08 的孪生**未镜像。
4. **真正未同步的 2026-12-05 修复是 lossy_readback 护栏**：L07/L13a 有，L08–L12 **完全没有**；而 2026-12-03 的规范形捷径在 L08–L12 存在 ⇒ 同一 S1 前提在五层缺失。3c966924 只做了 2/3 项，第三项未做也未登记。
5. **诚实清单分条**：§7.3（with-K）、§7.5（AppPruning）、§7.7（σ 回收）**准确**；§7.1 #1 有真回归钉且反事实成立（孪生实测复现旧行为）；#2 的钉列错位（钉的是臂序不是 binder 名）；#3 **没有任何回归钉**（「既有 1275 项套件」不构成钉）。
6. **§7.6b 的「quote 顶层 VSub 臂已改回 move」在 HEAD 不成立**：`Val::VSub` 于 0b03e44af 改为 `Rc<Val>` 后代码是 `(*v).clone()`（mod.rs:1919-1923，深链递归深拷贝），而同处注释仍写「必须 move」——文档/注释/代码三方矛盾，属「文档说已修、代码被后续重构回退」。
7. **门禁**：`cargo test --test chain_inheritance` → **4 passed / 0 failed**（实测）；但账本是 **2026-11-25 快照**（最后 `cbfe2dbb`），2026-12-03/05 的 L07 新函数（alpha_eq / bind_cxt / compose_case_trees / lossy_readback）在 tsv 中**没有行**，绿灯不代表当前继承。
8. **CHAIN-GATE.md 过时**：写「2 个测试」（实际 4）、L13 阈值 0.51（代码 0.52）、L13 白名单分类「210 / ARCH-DIVERGED 133 / TEST-GAP 86 / MORPHOSIS 309」（实际 total 206：ARCH-DIVERGED 69 / MORPHOSIS 49 / FEATURE 46 / RENAMED 16 / CARRIER 15 / REPLACED 8 / PATH 2 / GENERIC-NAME 1）。
9. **parity 的 oracle 覆盖被 README 高估**：102 项中约 74 项是经 `#[path]` 引入的 L07 单测——只在 parity 二进制里**重跑参考版**，不调用 `assert_parity`；Err 侧只比「两者都 Err」，不比文案/span/类别。
10. **总判定**：孪生 = **判定不健全（S1，仅封存镜像）**；L08–L12 = **未同步 lossy 护栏（S1 前提缺失，触发面 [未证]）**；文档 = **多处 S4 不准确**（§7.1 #2/#3、§7.2 的 L08 断言、§7.6b、§8 计数、CHAIN-GATE、known-diff 锚点）。

## 1. 审计范围与方法

- **孪生同构**：逐点对照 `src/L07_sum_type/{unification,pattern_match,mod,cxt,struct_eq}.rs` 与 `src/L07_sum_type/bump_spine_iter/{compiler,unify,force,subst,rename,quote,struct_eq,eval,machine}.rs`；重点 = SpecSolve/acc、可解 rigid、头部精化、subst_cxt、frcs、occurs_transitive、Match 判等、MATCH_CMP_BUDGET、UnifyKind。
- **孪生实测**：`cargo test --features l07-twin --test l07_fast_parity`（102 passed / 1.92 s）、`--lib L07_sum_type`（75 passed，其中 74 参考 + 1 孪生）；自写定向探针 `tests/review_chain_probe.rs`（附录 A；跑完删除），对比 `run` vs `run_fast` 在 P3 边界与规范形捷径上的判定。
- **L08–L12 外传**：grep `UnifyKind / Undecided / alpha_eq / lossy_readback / occurs_transitive / MATCH_CMP_BUDGET / compose_case_trees / bind_cxt` 全层；读 3c966924 / bd1312e7 / a9cbab88 / 8f2116d1 的 diff；跑 `cargo test --features l08-twin --test l08_fast_parity`（119 passed / 2.66 s）。
- **诚实清单**：逐条读 README §6/§7/§8/§10 对应代码锚点与测试断言；`git show` / `git blame` 对比修复前实现；known-diff / CHAIN-GATE / 门禁。
- 说明：本报告不修改 `src/**` 与既有测试；探针 `tests/review_chain_probe.rs` 已在交付前删除（源码见附录 A）。cargo 目标锁被其他成员长构建占用时等待重试，未 kill 任何人的 cargo。

## 2. 逐条发现

### 2.1 孪生（`bump_spine_iter`）

#### F1 孪生缺 P3 三档 ⇒ 覆盖义务被静默丢掉，实测 ref Err / twin Ok 判定分裂  [S1] [实测] [读码]
- **主张**：L07 参考版 2026-12-05 的 P3 修复（Undecided 与 Absurd 分档）**没有**镜像到孪生；孪生把任何合一失败一律当「不可达」，覆盖探测因此不再要求缺失构造子。README §7.1:391-396 与 8f2116d1 提交信息「false 在所有消费点都是失败/不可达，与参考版在健全性上等价」**不成立**。
- **代码锚点**：
  - 参考版：`pattern_match.rs:443-453`（`Err(IndexUnify::Kind(k)) => k != UnifyKind::Absurd`——Undecided/Fuel 按**可达**处理，要求覆盖）；`pattern_match.rs:117-137`（`Walk::Undecided`）；`pattern_match.rs:295-310`（臂级报「无法判定」）。
  - 孪生：`compiler.rs:63-66`（Walk 只有 Matched/Unreachable，**无 Undecided**）；`compiler.rs:349-356`（`unify_indices(...).is_ok() || mach.fuel.get() == 0`——失败且 fuel 未耗尽即不可达）；`compiler.rs:650-654`（`spec_res.is_err() → Walk::Unreachable`）；`compiler.rs:217-222`（报「分支不可达」）。
- **实测**（附录 B）：
  - A1（2026-12-05 回归钉源码：`Tag (f2 x)` 上只写 `case c2`）：ref `Err(match 不完整：缺少构造子 c1)` vs twin **`Ok()`**。
  - B1（`Tag k / Tag (f1 m)`，只写 `case a`）：ref `Err(match 不完整：缺少构造子 b)` vs twin **`Ok()`**。
  - A2/E1：两侧都 Err，但 ref 报「无法判定」、twin 报「分支不可达」（诊断档位分裂）。
- **判定**：不成立（文档的「健全性等价」与孪生自身行为）——孪生会**接受**参考版拒绝的非穷尽 match。影响面：`l07-twin` 默认封印（`Cargo.toml:223`、`mod.rs:233-234`），产品引擎不受影响；但 parity/bench 以孪生为 oracle 的语义前提被破坏。
- **建议**：孪生补 `UnifyKind` / `Walk::Undecided`（至少覆盖探测的「判不出 = 可达」口径）；或在 §10 显式登记「孪生未镜像 P3 ⇒ 覆盖判定与参考版不可等价」，并调整 parity 判据说明。

#### F2 孪生缺 2026-12-03「规范形判等」捷径 ⇒ 实测 ref Ok / twin Err  [S1→S2] [实测] [读码]
- **主张**：a9cbab88 只改参考版；孪生 Match/Match 臂没有 quote 规范形比较。参考版能接受的合法 `cong` 用例在孪生上只能走慢路径（预算/层级不收敛）而被拒。
- **代码锚点**：参考版 `unification.rs:1212-1250`（env 长度不同 → quote 读回比较）；孪生 `unify.rs:926-1005`（快路径失败即烧预算进慢路径，**无 quote 捷径**）。a9cbab88 提交信息自述「孪生（bump_spine_iter）未镜像」。
- **实测**（附录 B）：
  - S1（`tests/stuck_match_eq_l07.rs` 类 2 修复目标）：ref **`Ok()`** vs twin **`Err(can't unify …)`** —— 判定分裂（反方向）。
  - S2（类 1 对照，一端抽象）：Ok/Ok；S3（安全阀，必须拒绝）：Err/Err；S4（binder α-等价，2026-12-04）：Ok/Ok。
- **判定**：孪生未镜像属实，且已实测 ref Ok / twin Err。这是**完备性**缺口（孪生拒好程序），与 F1 的健全性缺口方向相反；两者共同证明「孪生 = 参考版」不成立。
- **建议**：同 F1；若短期不镜像，§10 必须登记「孪生会拒绝参考版接受的合法证明」。

#### F3 孪生缺 2026-12-05 case-tree composition（unify 侧默认开启）  [S2] [读码]
- **主张**：`compose_case_trees` 只在 L07 参考版（`unification.rs:1148-1200`、`mod.rs:2851`）与 L13a；孪生无。参考版该重写在 **unify 的 Match/Match 臂无条件启用**（force 侧才由 `L07_COMPOSE` 默认关闭），所以 ref 与 twin 在「外层 match 卡在内层卡住 match」形态上的判定窗口不同。
- **判定**：未同步（完备性偏差），未登记于 §10。
- **建议**：登记为已知偏差，或镜像实现。

#### F4 孪生缺 P5 跨 meta 环守卫（force 的 `meta_expanding`）  [S3] [读码]
- **主张**：参考版 `force` 的 Flex 臂有环检测集合（`mod.rs:1168-1197`），命中即返回卡住 Flex（并置 lossy）；孪生 `force.rs:298-303` 只靠 `burn(fuel)`，环会烧光共享 fuel 池。
- **后果**：同输入下 twin 剩余 fuel 更少，后续展开/合一可能额外失败（判定漂移窗口）；最坏是耗时差。§10 只登记了 Prim/def 展开的 fuel 频率，未登记此条。
- **判定**：未登记偏差 [未证]（未构造分裂用例）。

#### F5 孪生 Match 快路径仍用 `p1 == p2`（derived PartialEq，binder 名参与）  [S3] [读码]
- **代码锚点**：参考版快路径 `unification.rs:1205` 用 `p1.alpha_eq(p2)`；孪生 `unify.rs:947` 仍是 `p1 == p2`。8f2116d1 只改了慢路径（`unify.rs:390`）与 `struct_eq.rs:332-340`。
- **后果**：binder 名不同（`case x` vs `case y`）的同一 case 树副本在孪生上快路径失败、落入慢路径烧 `MATCH_CMP_BUDGET`，可能把 Ok 降级成 Err。实测 S4 Ok/Ok（慢路径 alpha_eq 兜住），所以当前只是性能/余量问题，**不是**已测判定分裂；仍应登记为口径差。

#### F6 预算「两侧同口径」被高估（计数单位不同）  [S3] [读码]
- **主张**：README §7.2:339-350 与 §10:646-649 说两侧 `MATCH_CMP_BUDGET=64`「同一口径、不再是引擎间偏差」。实际：
  - 参考版在 env 长度不同的 Match 对上**先烧 1 次**做规范形尝试（`unification.rs:1241`），失败后慢路径**再烧 1 次**（`unification.rs:1258`）⇒ 同一对比较可烧 2 次；
  - 孪生每次 Match/Match 只烧 1 次（`unify.rs:953-958`），且没有规范形尝试。
  - 因此「64 次」对应的实际比较次数不同；「同口径」应限定为「总量按顶层入口重置、快路径后才计数」。
- **判定**：口径不一致（文档过强），未登记。

#### F7 §10 已知偏差清单不完整  [S4] [读码]
- `README.md:641-656` 列了 span 全零 / 文案 / 求值序 / binder 名 / 消融开关名；**P3 未镜像没有写在孪生名下**（646-649 说「L07 报无法判定，L08 报旧口径」——把孪生问题写成 L08 的问题，见 F12），F2/F3/F4/F5/F6 全部未登记。
- **判定**：不完整；已登记的五项经读码核对**准确**（见 §3 第 11 条）。

### 2.2 L08–L12 外传

#### F8 `lossy_readback` 护栏未同步到 L08–L12（2026-12-05 第三项修复）  [S1 前提缺失] [读码]
- **主张**：L07 的规范形判等捷径（a9cbab88，L07–L12 都有）在 2026-12-05 被补上「quote 有损读回则放弃判等」的健全性前提；该前提**只落在 L07 与 L13a**，L08–L12 的同一捷径没有任何护栏。
- **代码锚点**：
  - L07：`mod.rs:934/1015/1176-1330`（字段 + 8 处 `set(true)`，其中 bd1312e7 新增 6 处）、`unification.rs:1237-1249`（quote 前清位、读回后 `!get()` 才判等）；
  - L13a：`mod.rs:933/1032/1252-1435`、`unification.rs:1398-1421`；
  - L08–L12：`unification.rs` 1190-1198 / 1190-1198 / 1280-1288 / 1280-1288 / 1293-1301 的规范形捷径**直接** `tm_eq(&q1,&q2) → Ok`；grep `lossy_readback` 全仓只命中 L07、L13a。
- **commit 证据**：bd1312e7 只改 L07/L13a（提交信息明说）；3c966924 的 copy-forward 列了 3 项（分档 / alpha_eq / 回归钉），**没有** lossy 项——L08–L12 的该缺陷从未被复现或登记。
- **后果**：只要 L08–L12 的 `quote` 在读回途中因 fuel 耗尽 / meta 环守卫 / 顶层 VSub 未推开而有损，两侧可能被压成同一个项而被判相等（L07 README §7.1 #3 的 S1 论证原样适用）。触发面 [未证]。
- **判定**：缺失（未同步）。**建议**：把 L07 `lossy_readback` 的三处（字段 / 清位 / 读回后判定）逐层 copy-forward 到 L08–L12，或把五层规范形捷径关闭并登记。

#### F9 L07 的 alpha_eq 只同步到 L08–L12 慢路径，快路径仍是 `p1 == p2`  [S3] [读码]
- **代码锚点**：L07 `unification.rs:1205`（快路径 alpha_eq）、`:1277`（慢路径）；L08/L09 `:1158`、L10/L11 `:1248`、L12 `:1261` 都是 `p1 == p2`，只有慢路径改成 alpha_eq。3c966924 提交信息写「unify 慢路径改 !p1.alpha_eq(p2)」——与 code 一致，但 L07 的修复面是**两处**（快+慢）+ struct_eq 两处；链继承只搬了一处。
- **判定**：部分同步（完备性/性能偏差，不影响健全性）。

#### F10 L08–L12 无 case-tree composition（L07/L13a 有）  [S2] [读码]
- `compose_case_trees` grep 只命中 L07（`unification.rs:1189, mod.rs:2851`）与 L13a；L08–L12 无。参考版该重写在 unify 侧默认启用 ⇒ L08–L12 比 L07 **更不精确**。
- **判定**：未同步（完备性），未登记。

#### F11 L08–L12 无 `PatternDetail::bind_cxt`（2026-12-02 修复）  [S2/未证] [读码]
- `bind_cxt` 只在 L07 `mod.rs:336`、L13 `mod.rs:938`、L13a `mod.rs:276`；L08–L12 的 Match/Match 慢路径分支体比较用原 `cxt`（L08 `unification.rs:1235`）。L07 注释称「2026-12-02，L07–L12 同步修复」，但代码没有同步痕迹。
- **影响**：L07 注释称不同步会让「分支体引用在层级/名字表之间错位（两侧打印相同却判不等）」；`cxt` 主要服务显示/层级断言，**是否改变判定 [未证]**（未构造失败用例）。
- **判定**：注释/文档声称同步、代码未同步；影响待证。

#### F12 L07 README 的「L08 尚未迁移三档」是错误归因（把 L08 参考版与 L08 孪生混淆）  [S4] [读码]
- **文档**：`README.md:344-345`「**L08 尚未迁移三档**，仍报旧口径『分支不可达』（见 ../L08_product_type/README.md §6）」；`README.md:648-649` 同款。
- **代码**：L08（以及 L09–L12）参考版早就有 P3：`L08_product_type/pattern_match.rs:109-137`（`Walk::Undecided` + `IndexUnify`）、`:427-434`（`k != Absurd` 按可达）、`:701,759-761`（Absurd→Unreachable / 其余→Undecided）；git 追溯为 `602c4188`（2026-11-12，L08 rebase onto L07 HEAD），远早于本次评审。
- **L08 README §6 实际说什么**：`L08_product_type/README.md:229-240`——「2026-11-11 参考版回灌：L07 P1–P11 全部加固（含 P3 三档）不再缺失……孪生版现状（未回灌）：P3/P10/P11 未镜像」。即：**L08 参考版有 P3，缺 P3 的是 L08 的孪生**。L07 README 的引用恰好把主语读反。
- **判定**：文档错误（结论方向错误），且掩盖了 F1 的孪生问题。

#### F13 L07 `unification.rs:1062-1066` 注释「L09–L12 仍未补 LiteralIntro 相等臂」过时  [S4] [读码]
- grep 实测：`(LiteralIntro(a), LiteralIntro(b))` 臂存在于 L07/L08/L09/L10/L11/L12/L13/L13a 各层 `unification.rs`（历史 `c6c0e892` 是 L07/L08 修复，后续层已带）。注释应删/改。

#### F14 L13a（「L13 parser + L12 编译器」）在 2026-12-05 后已与 L12 分叉  [S3] [读码]
- L13a 有 lossy 护栏（`unification.rs:1398-1421`）、case-tree composition（`unification.rs:1350-1390` + `mod.rs`）、P3/L07 口径；L12 只有慢路径 alpha_eq + 旧规范形捷径（无护栏）。若「L13a = L13 parser + L12 compiler」仍作为对外声明，需要注明编译器已吸收 L07 的 2026-12-05 修复。

### 2.3 诚实清单（逐条）

#### F15 §7.1 #1（Match×Match 三处结构失败记 Undecided）：钉存在、反事实成立  [S4→准确] [实测/读码]
- 钉：`tests.rs:347-400` `test_arm_order_does_not_fake_absurd`——断言①缺 c1 必须被抓（`missing.contains("缺少构造子 c1")`）、②写全两臂**不得**含「分支不可达」。反事实：修复前默认档 = `Absurd`（`mod.rs:815-823` 默认值 + `reset_unify_kind` 显式置 Absurd），三处 Err 不 note 就落 Absurd；**孪生实测 A1 给出 `Ok`**，正是修复前参考版行为（BRIEF §1 记载 `bad → Ok`）。
- **判定**：准确。

#### F16 §7.1 #2（alpha_eq）：列出的回归钉**不覆盖** binder 名情形  [S4] [读码]
- `README.md:367` 的回归钉写「同上」（即 test_arm_order_does_not_fake_absurd）。该测试的比较对象是 f1/f2 的**构造子臂序**（[zero,succ] vs [succ,zero]），pattern 里 binder 都叫 `n`，**没有** binder 名差异；α-等价真正的钉是 `tests/stuck_match_eq_l07.rs:155-174` `alpha_equivalent_match_binders_are_accepted`（f: `case x => x` / g: `case y => y`，跨层套件；`cargo test --lib` 不含它）。
- **判定**：部分准确（钉存在但位置列错，lib 层无同名钉）。

#### F17 §7.1 #3（lossy_readback）：**没有**回归钉，且护栏未跨层同步  [S4] [读码]
- `README.md:368`「回归钉」列 = 「由既有 1275 项套件覆盖」——这不是钉：没有测试断言「置位后放弃判等」这条性质（grep `lossy` 于 tests/ 只命中别的成员探针；L07 `tests.rs` 无）。反事实需变异实验（去掉 get 护栏看套件是否变红），本报告未做，[未证]（T4 在做）。
- **判定**：不准确（把「没兜住」写成「已覆盖」）；F8 追加跨层缺失。

#### F18 §7.2 fuel+预算：预算方向有钉，fuel 方向没有  [S4] [读码/实测]
- 64 预算方向准确：`tests.rs:312-344` `test_stuck_match_equation_bounded` 断言 Err 含「无法判定」、不含「不相容」、<30 s；parity 侧 `tests/l07_fast_parity.rs:630-674` 双引擎 Err + 各 <10 s。
- fuel 方向：`tests.rs:1980-2030` `test_deep_pattern_fuel_budget_regression` 只钉 **d=400 在预算内**（正向头寸），**不钉**「fuel 耗尽 ⇒ 报不可判定（而非分支不可达）」这一方向；§7.2 的「fuel 耗尽时…判成『不可判定』」无测试钉住 [未证]。
- **判定**：部分准确（「钉住边界」可接受，但「失败方向」未钉）。

#### F19 §7.2/§10「两侧同口径」：见 F6，过强。

#### F20 §7.6b「quote 顶层 VSub 臂已改回 move（`*v`）」在 HEAD **不成立**（代码已回退）  [S4/S3] [读码/历史]
- 现状：`mod.rs:1919-1923` `Val::VSub(v, _) => self.quote(decl, l, (*v).clone())`，而 `Val::VSub` 是 `Rc<Val>`（`mod.rs:524`）⇒ `(*v).clone()` 是 **Val 深拷贝**（Box<Tm> 链递归深拷贝），正是 R11 要消除的。同处注释（1921-1922）仍写「必须 **move**（不能 clone）」。
- 历史：c63a6b32 时 `VSub(Box<Val>)`，代码是 `self.quote(decl, l, *v)`（真 move）；0b03e44af（2026-11-11，Rc 值表示）把表示改成 `Rc<Val>` 并改成 `(*v).clone()`，注释/README 未同步。正确写法应是 `rc_take(*v)`（`rc_take` 已存在且被 quote_deep 使用）。
- **判定**：文档（和代码注释）声称的修复在 HEAD 不存在；属「文档说已修、代码被后续重构回退」。
- **建议**：改 `rc_take(*v)` 或把 §7.6b 的断言语义降级为「VSub 臂未迭代化，深链 clone 残留递归深拷贝」。

#### F21 §7.6b「错误文案不走截断路径」不准确  [S4] [读码]
- `pretty.rs:18,82-88` 的 `MAX_DEPTH` 截断在 `pretty_tm` 核心 `go` 内；`mod.rs:2226-2248` `unify_catch` 的错误文案正是 `pretty_tm(0, names, &quote(...))` ⇒ 普通转换错误文案**走**截断（深值显示 `…`）。模式相关错误用 `pat.pretty()`（另一路径）不走，但「错误文案不走」的总称不成立。

#### F22 §8 计数与「引入的 lib 测试 = 逐字节互检」措辞  [S4] [实测/读码]
- 计数：§8 静态核对 lib 70 / parity 97；实测 `--lib L07_sum_type` **74**（Lead；本报告带 `l07-twin` 为 **75**，多 1 个孪生 deep-value 测试）、`l07_fast_parity` **102**。§8 自己写「以 Lead 实跑为准」，数字仍误导。
- oracle 措辞：§8:519-521 描述 parity「26 自有 parity + 66 引入的 lib 测试：run vs run_fast 逐字节互检」。实际经 `#[path]` 引入的 lib `#[test]` 只**重跑参考版**（不调用 `assert_parity`）；只有 `parity_*` 包装函数做双引擎比较（每个源 `assert_parity`，见 `tests/l07_fast_parity.rs:58-74`）。判据本身 = Ok 逐字节 / Err 判定一致，不比文案/span/类别（`l07_fast_parity.rs:6-15` 自述，实测 `parity_error_cases` 与 `parity_stuck_match_equation_bounded` 确认）。
- **判定**：计数过时 + 覆盖描述高估。

### 2.4 门禁（chain_inheritance / known-diff / CHAIN-GATE）

#### F23 `tests/chain_inheritance.rs`：实测 4 passed，门禁口径可跑  [实测]
- 命令：`cargo test --test chain_inheritance` → `4 passed; 0 failed; 0 ignored; finished in 0.01s`（**未**用 release；BRIEF/CHAIN-GATE 写的是 `--release`）。4 个测试 = `chain_inheritance_ledgers_hold` / `allow_lists_are_live_and_justified` / `l13_twin_is_not_blanket_frozen` / `l13_item_coverage_is_not_regressing`（`chain_inheritance.rs:129,138,171,217`）。
- 检查内容：每个转换的 line_keep 阈值（L08 0.94 / L09 0.98 / L10-L12 0.99 / L13 **0.52**，`:17-24`）；账本非 identical 条目必须有 allow 行；allow 行必须 live 且理由 >8 字符（`:71-163`）；L13 孪生不得整片 FROZEN（`:171-205`）；L13 条目覆盖率 ≥0.62（`:217-244`）。
- **判定**：门禁本体正常；文档 CHAIN-GATE 过时（F24）。

#### F24 CHAIN-GATE.md 多处过时  [S4] [读码/实测]
- `docs/inheritance/CHAIN-GATE.md:17`「`tests/chain_inheritance.rs` 门禁本体（2 个测试）」→ 实际 4 个；
- `:22` L13 ≥ **0.51** → 代码 `chain_inheritance.rs:23` 是 **0.52**（阈值升过，文档未更）；
- `:30-37` L13 白名单「210 / ARCH-DIVERGED 133 / TEST-GAP 86 / MORPHOSIS 309」→ 实测 `allow-L13.tsv` **206 条**：ARCH-DIVERGED 69 / MORPHOSIS 49 / FEATURE 46 / RENAMED 16 / CARRIER 15 / REPLACED 8 / PATH 2 / GENERIC-NAME 1（**无** FROZEN、无 TEST-GAP）；
- `:56`「2026-11-25 实测 2 passed」→ 现 4 passed（2026-12-07）；
- `:21-27` 判据没提 `l13_twin_is_not_blanket_frozen` 与 `l13_item_coverage_is_not_regressing` 两条后加口径（`:206-244` 注释有历史，可作补写依据）。
- 前五项 allow 计数（L08 76/15/4、L09 24/59/6、L10 2/11/4、L11 1/10/4、L12 5/25/4）与实测**一致**。

#### F25 账本是 2026-11-25 快照，2026-12-03/05 的 L07 改动不在账本里  [S4] [读码]
- `docs/inheritance/L07_sum_type-to-L08_product_type.tsv` / `allow-L08.tsv` 最后改动 = `cbfe2dbb`（2026-11-25）；2026-12-03（a9cbab88）、12-05（bd1312e7/3c966924）之后**未重跑** `tools/inherit_audit.py`。
- 证据：tsv 无 `alpha_eq` / `bind_cxt` / `compose_case_trees` / `lossy_readback` 行（grep 全表 0 命中）；而 L07 这四项正是 12 月新增。文件集合 32 个 = 当前 `src/L07_sum_type/**/*.rs` 32 个（结构层面没有漏文件）。
- CHAIN-GATE `:62-64` 已诚实披露「账本是快照，不是现场比对」——**该披露准确**；但「2026-12-05 修复后未重跑」是新的具体失效，且 3c966924 改了 L08–L12 也没重生成 allow（allow-L08 仍是 11-25 版）。
- **判定**：门禁机制正确、当前绿灯的**证据力**因快照而过期。

#### F26 known-diff #7/#18/#21：结论方向成立、锚点过时  [S4] [读码]
- **#7（覆盖义务方向）**：`docs/l07-l13-known-diff.md:23` 结论仍成立——L13 `pattern_match.rs:225-238` 明确「只有 Fuel 按可达，Undecided/Absurd 按产品既有口径」；L07 `pattern_match.rs:438-453` 是「只有 Absurd 不可达」。**锚点过时**：文档写 L07「pattern_match.rs:402-411」、L13「:203-214,653-659」，HEAD 实际是 L07 438-453、L13 232-238 与 577-590。
- **#18（传递 occurs 判定差）**：结论仍成立（L07 `tests.rs:111-133` 断言「分支不可达」；L13 侧 `tests/l13_inherited_from_l12_b.rs:190` 仍 `#[ignore]`，原因是 #7 的覆盖方向）。「归入 #7」的措辞准确。
- **#21（不可达 span 落点）**：结论成立——L07 `pattern_match.rs:91-101 pat_span` 对 Con 取构造子名 span（`Error(first_span)`，`:370`），L13 指 scrutinee；`tests/l13_inherited_from_l12_d.rs:13-14` 仍 `#[ignore]`。
- **判定**：三条结论准确、锚点/测试状态需刷新（S4）。

#### F27 §6「已修」抽查：两处与代码不一致  [S4] [读码]
- 抽查 8 行：`lvl2ix` debug 断言 + release 降级（`mod.rs:791-800`）✔；unify Π 臂用当前层级 `l`（`unification.rs:953-957`）✔；enum 无标注隐式域钉 U（`elaboration.rs:355`）✔；`EQ_BUDGET=20_000` 静默 false（`struct_eq.rs:36`）✔；σ 回收 `VSUB_REGS/vsub_reclaim/clear_round`（`subst.rs:68-82/425-440`、`machine.rs:190-203`）✔；P10 错误 span（`mod.rs:855-880`）✔；深值迭代化（`quote_deep` / `rename_deep` / 任务栈）✔。
- 不一致：①深值行的「quote 顶层 VSub move」= F20；②「L09–L12 仍未补 LiteralIntro」= F13。

## 3. 已验证为好的部分（避免误伤）

1. **SpecSolve / acc / 可解 rigid 同构**：参考版 `unification.rs:42-45,932-937,973-1020` vs 孪生 `subst.rs:446-449`、`unify.rs:469-481,509-557`——同字段、同「入口把方程置于 acc 之下」、同 `val_mentions_lvl` + 传递 occurs 二段守卫；`spec=None` 时不解假设亦一致。
2. **subst_cxt 同构**：参考版 `cxt.rs:456-482` vs 孪生 `machine.rs:664-723`——env 槽与类型表（types/name_map）包 VSub，lvl/locals/pruning 不动；`bind_slots` 过滤条件一致（`cxt.rs:490-506` vs `machine.rs:1801-1824`）。
3. **frcs 同构**：参考版 `mod.rs:1340-1467` vs 孪生 `force.rs:535-762`——VSub 组合、Rigid 读点 lookup 命中烧 1、spine 槽只包不物化、Sum/SumCase 只包、Match scrutinee 推进 / env+pending 只包、Lam/Pi 闭包 env 逐槽包、`vapp_ok` 放行 Lam。两版对「解值带实参但头不可应用」的守卫一致。
4. **occurs_transitive 同构**：参考版 `mod.rs:626-692` vs 孪生 `subst.rs:296-419`——同一遍历面、BUDGET 2048、VSub 跟内层 σ（R2 已知限制两版同款，且 `test_occurs_transitive_vsub_nested_is_documented_limitation` 钉住）。
5. **头部精化条件同构**：参考版 `pattern_match.rs:803-815` vs 孪生 `compiler.rs:660-674`——bare rigid + `sp.is_empty` + `x < cxt.lvl` + solvable + `!sub.has(x)` + 浅 occurs 守卫失败则跳过。
6. **MATCH_CMP_BUDGET=64、每顶层入口重置**：参考版 `mod.rs:994/1098-1112` + `unify_catch:2228` + `pattern_match.rs:489-492`；孪生 `unify.rs:40` + 每次 `unify_iter` 一份（`:353-354`）+ `unify_spec` 每方程一份。**仅「计数单位」有 F6 的偏差**。
7. **§7.3 with-K**：全层无 without-K 检查（grep 无 `without_k` / K 条件实现），README 自述「教学检查器、不是证明助手、接受 ≠ 数学证明」——**准确**。
8. **§7.5 pretty AppPruning**：`pretty.rs:72-76` `go_app_pruning` 只显示内核；`quote` 对 Flex 产 `Tm::Meta` + app 链，不产 AppPruning；`go_ix` 越界退化 `@ix`（`pretty.rs:59-69`）——**准确**（唯一小偏差见 F21）。
9. **§7.7 σ 回收**：`subst.rs:68-82` `VSUB_REGS` + `vsub_reclaim`，`machine.rs:190-203 clear_round` 伴生；回归钉 `tests/l07_fast_parity.rs:1696-1735` `fast_substv_reclaimed_across_rounds` 存在并随 parity 绿——**准确**。
10. **孪生编译与套件**：`--features l07-twin` 下 `--lib L07_sum_type` 75 passed（74 参考 + 1 孪生 deep-value）、`l07_fast_parity` 102 passed、`--features l08-twin --test l08_fast_parity` 119 passed；`chain_inheritance` 4 passed；`stuck_match_eq_l07` 7 passed、`l07_mul_succ_left_repro` 5 passed（L07–L12 仍拒绝 `mul_succ_left`、L13 接受——与 `l07_mul_succ_left_repro.rs:231-249` 基线一致）。
11. **§10 已登记的五项偏差**（span None、错误文案、eval 序、binder 名 `x{n}`、L06_* 开关名）：逐项读码核对**准确**（span：孪生统一 `Error::new`，`mod.rs:858` 的 span=None；eval 序：`eval.rs:313-329` 注释自述先函数后实参；`alloc_xname`：`rename.rs:856-877`；开关：`unify.rs:45-49`、`machine.rs:2002-2006`）。

## 4. 未能验证 / 后续

1. **F8 触发面**：L08–L12 的规范形捷径在「有损读回 + 两侧被压成同一项」下的真实反例未构造（需变异/构造 fuel 耗尽窗口，T4 在做 L07 侧变异）。[未证]
2. **F11 影响**：缺 `bind_cxt` 是否造成 L08–L12 判定漂移未构造用例。[未证]
3. **F4 影响**：跨 meta 环在孪生上是否真的烧穿 fuel 并改变判定未构造用例。[未证]
4. **L09–L12 fast_parity 计数**：因时间/锁竞争未跑（只跑 L08）。按 8f2116d1 的 743 总数与 L07 102 / L08 119 推断其余四层约 130 项/层，但**未实测**，不作结论。
5. **known-diff #18/#21 的 `#[ignore]` 测试未跑**（它们断言的是 L13 侧已知分叉；跑 `--ignored` 需重编 L13 测试二进制），结论依据代码与注释 [读码]。
6. **F1/F2 的 L08–L12 孪生**：只证 L07 孪生；L08–L12 孪生的 `compiler.rs` 结构相同（grep `Walk::Unreachable` / `is_ok() || fuel` 各层同码），但未逐层实测。

## 附录：探针源码与输出

### A. 探针 `tests/review_chain_probe.rs`（跑完已删除；此处为最终源码）

```rust
#![cfg(feature = "l07-twin")]
//! T5 chain 探针：参考版 vs 孪生 P3 分档边界（跑完删除）。
#[path = "../src/list.rs"]
mod list;
#[path = "../src/parser_lib.rs"]
mod parser_lib;
#[path = "../src/parser_lib_resilient.rs"]
mod parser_lib_resilient;
#[path = "../src/L07_sum_type/mod.rs"]
mod L07_sum_type;

use L07_sum_type::bump_spine_iter as fast;

fn run_basic(src: &str) -> Result<String, L07_sum_type::Error> {
    let input = src.to_owned();
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || L07_sum_type::run(&input, 0))
        .unwrap()
        .join()
        .unwrap()
}

fn run_fast(src: &str) -> Result<String, L07_sum_type::Error> {
    let input = src.to_owned();
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || fast::run_fast(&input, 0))
        .unwrap()
        .join()
        .unwrap()
}

fn show(name: &str, src: &str) {
    let b = run_basic(src);
    let f = run_fast(src);
    println!("===== {name} =====");
    match &b {
        Ok(o) => println!("BASIC: Ok({})", o.replace('\n', " | ")),
        Err(e) => println!("BASIC: Err({})", e.to_string().replace('\n', " | ")),
    }
    match &f {
        Ok(o) => println!("FAST : Ok({})", o.replace('\n', " | ")),
        Err(e) => println!("FAST : Err({})", e.to_string().replace('\n', " | ")),
    }
    let verdict = match (&b, &f) {
        (Ok(_), Ok(_)) => "Ok/Ok",
        (Err(_), Err(_)) => "Err/Err",
        _ => "SPLIT",
    };
    println!("VERDICT: {verdict}");
}

const NAT: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
}
"#;

#[test]
fn probe_p3_boundary() {
    // A. 2026-12-05 回归钉源码：臂序不同的卡住 match。
    let hdr = format!(
        r#"{NAT}
def f1(x: Nat): Nat =
    match x {{
        case zero => zero
        case succ(n) => succ (f1 n)
    }}

def f2(x: Nat): Nat =
    match x {{
        case succ(n) => succ (f2 n)
        case zero => zero
    }}

enum Tag(n: Nat) {{
    c1[m: Nat] -> Tag (f1 m)
    c2[m: Nat] -> Tag (f2 m)
}}
"#
    );
    show("A1 bad: only c2 arm", &format!("{hdr}\ndef bad(x: Nat, t: Tag (f2 x)): Nat =\n    match t {{\n        case c2 => zero\n    }}\n"));
    show("A2 ok: both arms", &format!("{hdr}\ndef ok(x: Nat, t: Tag (f2 x)): Nat =\n    match t {{\n        case c1 => zero\n        case c2 => zero\n    }}\n"));

    // B. 缺分支的构造子的方程 Undecided、已写臂的方程可解 ⇒ 覆盖义务是否被静默丢掉。
    let hdr_b = format!(
        r#"{NAT}
def f1(x: Nat): Nat =
    match x {{
        case zero => zero
        case succ(n) => succ (f1 n)
    }}

def f2(x: Nat): Nat =
    match x {{
        case succ(n) => succ (f2 n)
        case zero => zero
    }}

enum Tag(n: Nat) {{
    a[k: Nat] -> Tag k
    b[m: Nat] -> Tag (f1 m)
}}
"#
    );
    show("B1 only a arm (b missing)", &format!("{hdr_b}\ndef bad(x: Nat, t: Tag (f2 x)): Nat =\n    match t {{\n        case a => zero\n    }}\n"));
    show("B2 only b arm (a missing)", &format!("{hdr_b}\ndef bad2(x: Nat, t: Tag (f2 x)): Nat =\n    match t {{\n        case b => zero\n    }}\n"));

    // C. 结构矛盾（zero ≐ succ zero）仍须 Absurd 档；孪生不得把有效程序拒掉。
    show(
        "C1 empty-type zero-arm match (R1)",
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum T(A : U) {
    c -> T Nat
}

def f(t: T Bool): Nat =
    match t {
    }
"#,
    );
    // D. 两跳环（occurs_transitive）回归钉
    show(
        "D1 occurs transitive chain",
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

def f(x: Nat): Nat =
    match x {
        case zero => zero
        case succ(y) => f y
    }
"#,
    );
    // E. 预算耗尽：两个递归 def 的卡住 match 相等性
    show(
        "E1 stuck match equation bounded",
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def add(x: Nat, y: Nat): Nat =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def f(x: Nat, y: Nat, e: Eq[Nat] (add x zero) (add y zero)): Nat =
    match e {
        case refl(a) => a
    }
"#,
    );
}
const STUCK_BASE: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def rfl[A][a: A]: Eq a a =
    refl a

def cong[A, B, x: A, y: A](f: A -> B, e: Eq x y): Eq (f x) (f y) =
    match e {
        case refl(a) => refl (f a)
    }

def nat_add(x: Nat, y: Nat): Nat =
    match y {
        case zero => x
        case succ(n) => succ (nat_add x n)
    }

def nat_mul(x: Nat, y: Nat): Nat =
    match y {
        case zero => zero
        case succ(n) => nat_add x (nat_mul x n)
    }
"#;

#[test]
fn probe_canonical_form_shortcut() {
    // tests/stuck_match_eq_l07.rs 类 2：2026-12-03 规范形判等修复的目标。
    show(
        "S1 cong over stuck hypothesis (ref Ok)",
        &format!("{STUCK_BASE}\ndef step(n: Nat, k: Nat, ih: Eq (nat_mul (succ n) k) (nat_add (nat_mul n k) k)): Eq (nat_add (succ n) (nat_mul (succ n) k)) (nat_add (succ n) (nat_add (nat_mul n k) k)) =\n    cong (nat_add (succ n)) ih\n"),
    );
    show(
        "S2 control one-side stuck (ref Ok)",
        &format!("{STUCK_BASE}\ndef step(n: Nat, k: Nat, ih: Eq (nat_mul (succ n) k) k): Eq (nat_add (succ n) (nat_mul (succ n) k)) (nat_add (succ n) k) =\n    cong (nat_add (succ n)) ih\n"),
    );
    show(
        "S3 safety valve rfl over inductive claim (must Err)",
        &format!("{STUCK_BASE}\ndef bogus(n: Nat, k: Nat): Eq (nat_add (succ n) (nat_mul (succ n) k)) (nat_add (succ n) (nat_add (nat_mul n k) k)) =\n    rfl\n"),
    );
    // tests/stuck_match_eq_l07.rs 类 2b：binder 源码名 α-等价（2026-12-04）。
    show(
        "S4 alpha-equivalent binders (ref Ok)",
        &format!("{STUCK_BASE}\ndef f(n: Nat): Nat =\n    match n {{\n        case x => x\n    }}\n\ndef g(n: Nat): Nat =\n    match n {{\n        case y => y\n    }}\n\ndef alpha(n: Nat): Eq[Nat] (f n) (g n) =\n    refl (f n)\n"),
    );
}
```

### B. 关键输出

```text
===== A1 bad: only c2 arm =====
BASIC: Err(match 不完整：缺少构造子 c1)
FAST : Ok()
VERDICT: SPLIT
===== A2 ok: both arms =====
BASIC: Err(无法判定：模式 c1 的索引方程无法判定（卡住的相等性，或无法解出替换/rename）)
FAST : Err(分支不可达：模式 c1 与被匹配类型不相容)
VERDICT: Err/Err
===== B1 only a arm (b missing) =====
BASIC: Err(match 不完整：缺少构造子 b)
FAST : Ok()
VERDICT: SPLIT
===== B2 only b arm (a missing) =====
BASIC: Err(match 不完整：缺少构造子 a | 无法判定：模式 b 的索引方程无法判定（卡住的相等性，或无法解出替换/rename）)
FAST : Err(match 不完整：缺少构造子 a | 分支不可达：模式 b 与被匹配类型不相容)
VERDICT: Err/Err
===== C1 empty-type zero-arm match (R1) =====
BASIC: Err(name not in scope: Bool)
FAST : Err(name not in scope: Bool)
VERDICT: Err/Err
===== S1 cong over stuck hypothesis (ref Ok) =====
BASIC: Ok()
FAST : Err(can't unify Eq[[Nat], (match (match k { ... }) { ... }), ...])
VERDICT: SPLIT
===== S2 control one-side stuck (ref Ok) =====
BASIC: Ok()
FAST : Ok()
VERDICT: Ok/Ok
===== S3 safety valve rfl over inductive claim (must Err) =====
BASIC: Err(can't unify ...)
FAST : Err(can't unify ...)
VERDICT: Err/Err
===== S4 alpha-equivalent binders (ref Ok) =====
BASIC: Ok()
FAST : Ok()
VERDICT: Ok/Ok
===== D1 occurs transitive chain =====
BASIC: Ok()
FAST : Ok()
VERDICT: Ok/Ok
===== E1 stuck match equation bounded =====
BASIC: Err(无法判定：模式 refl(a) 的索引方程无法判定（卡住的相等性，或无法解出替换/rename）)
FAST : Err(分支不可达：模式 refl(a) 与被匹配类型不相容)
VERDICT: Err/Err
test result: ok. 77 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 2.51s
```

（说明：C1 的 `Bool` 未定义是探针源码笔误，两侧同报 `name not in scope: Bool`，不影响 A/B/S 组结论；D1 只是普通 match，不构成 occurs 回归（真正的 occurs 钉是 `tests.rs:111-133`）；S1/S3 的完整错误正文见 `target/chain_probe.log`。）

```text
$ cargo test --features l07-twin --test l07_fast_parity
running 102 tests
test result: ok. 102 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.92s

$ cargo test --features l07-twin --lib L07_sum_type
running 75 tests
test result: ok. 75 passed; 0 failed; 0 ignored; 0 measured; 1219 filtered out; finished in 1.63s

$ cargo test --features l08-twin --test l08_fast_parity
running 119 tests
test result: ok. 119 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 2.66s

$ cargo test --test chain_inheritance
running 4 tests
test result: ok. 4 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s

$ cargo test --test stuck_match_eq_l07 --test l07_mul_succ_left_repro
stuck_match_eq_l07: 7 passed; 0 failed
l07_mul_succ_left_repro: 5 passed; 0 failed
```

（说明：经 `Tee-Object | Select-String` 包装的 PowerShell 管道会把 cargo 的进程退出码显示成 1，但测试结果行明确 0 failed；不带管道重跑 `chain_inheritance` 时 `LASTEXITCODE=0`。）
