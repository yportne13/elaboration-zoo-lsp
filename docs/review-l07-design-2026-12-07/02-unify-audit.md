# T2 合一器 / 替换 / 结构相等审计

> 审计对象：`src/L07_sum_type/{unification,struct_eq,mod,cxt}.rs`（HEAD `06f3ac29`）
> 基线：`cargo test --lib L07_sum_type` = **74 passed / 0 failed / 1.36 s**（与 Lead 实测一致；README §8 仍写 66/70，见 F13）
> 方法：先按规则推导，再逐分支读码，最后用 6 组单元/程序级探针实测（附录 A/B，探针已删除）
> 证据等级：**[推导]** / **[读码]** / **[实测]** / **[未证]**（只提假设，未构造反例）

## 0. 结论摘要（10 行）

1. **判定（四档分开说）**：unify 的常规结构臂**语义健全性未见可达反例**；**判定精确性**有 2 条可达缺陷（F2 组合臂 = 完备性回归 S2、F8 缺 `Val::Obj` 臂 = 自反失败 S2）；**诊断诚实性**有 3 条风险（F9 假 Absurd、F10 occurs 假阳性=Absurd、F13 分档漏点）；**文档诚实性**有 5 条失准（F7 降级点数、F13 README §8 计数、F12/F13 的设计文档与代码矛盾）。
2. **潜在假 Ok 候选（本轮重点）4 条**：F1 = fuel 池最后一格上 `frcs` 读点静默丢精化（**机制已实测**，unify 侧 [推导]）；F4 = 组合臂把「组合后 Match」与对方 scrutinee 比，当对方 scrutinee 是未解 meta 时 solve 可使其 Ok（[推导][未证可达]）；F3 = 组合臂 env 只查长度（若要修 F2 的操作数，这条立即变成真 S1，反例 P2 已备）；F11 = `Sum`/`SumCase` 的 `zip` 静默截断（[推导] 当前不可达）。
3. **2026-12-05 修复 #1（三处结构失败记 Undecided）**：代码锚点 1270/1284/1310 三处都在，且另有第 4 处 pending-icit（1316）也已 note；Match×Match 臂内**没有**第 4 处漏 note 的结构失败 [实测 P5a/P5b]。
4. **修复 #2（alpha_eq）**：真 α-等价（Any≠Bind 从严、Con 递归、`bind_count` 由骨架唯一决定）；覆盖 快路径 1205 / 慢路径 1277 / struct_eq 194·335；覆盖探测与 pretty 不需要它 [实测 P5c/P5d]。
5. **修复 #3（lossy_readback）**：机制在但**不完整**——README 说「6 个降级点」，代码实际 **8 处** `set(true)`；**frcs 的 Rigid 读点 fuel 耗尽不置位**；且 `set(false)` 在 unify 入口 force **之后**，会清掉入口 force 产生的有损标记（F1/F7）。
6. **Subst**：extend 右偏、compose「内层先应用/外层覆盖」、lookup_hit 条件包裹均按文档工作 [实测 P3a/P3b]；**occurs_transitive 经 VSub 嵌套的盲区（review R2）可复现**（P3c），预算 2048 耗尽按「未出现」⇒ 循环 σ 可被接受，后果是读点 fuel 耗尽而不是立刻接受坏程序 [推导]。
7. **struct_eq**：未发现假 Ok 通道——VSub 异 Rc 保守 false、EQ_BUDGET 耗尽 false、Match 的 pending 值+icit 都比、任务栈短路序与注释一致；「struct_eq=true ⇒ force 后定义等」未找到反例 [读码+推导]（唯一 [未证]：force 的 IO/可变全局副作用 vs 纯结构判等，未构造出利用）。
8. **实测确认的两条可达缺陷**：① `idm (idm k) ≐ idm k` 本可由两次 η 证明，被组合臂打成 Undecided（P1b；对照 P1a/P1c 均 Ok）；② 卡住投影自相等 `t.len ≐ t.len` 被拒（P6b），因为 unify **没有 `(Val::Obj, Val::Obj)` 臂**。
9. **建议最小修复（按优先级）**：① frcs 读点补 `set(true)` + 在 unify 顶层 reset 点清位（F1，S1 级）；② 组合臂操作数改为「对方整个 Match」且 env 改调 `env_eq`，做不到就先删该臂（F2/F3）；③ 补 Obj 臂（F8）；④ `Sum`/`SumCase` 加长度检查（F11）；⑤ 补笔记（F7/F13）。
10. **未证清单（不许当结论）**：flex-flex R9 的 kind 终值（外部无法构造 `MetaVar`）、struct_eq 单元（`struct_eq` 是私有 mod）、自然 fuel 耗尽的端到端假 Ok、组合臂在 VSub/Flex scrutinee 下的可达性、`lvl2ix` release 降级、ZIP 截断可达性。

## 1. 审计范围、方法与 unify 分支表

### 1.1 范围

- `unification.rs` 全文（1468 行：unify 894–1358、unify_no_arm 1370–1390、invert 104–161、prune 163–325、rename 327–670、solve 697–737、flex_flex 770–817、intersect 819–863、loose_string 872–892）；
- `struct_eq.rs` 全文（376 行）；
- `mod.rs`：`Val` 483–525、`Subst` 542–739、`v_applicable/wrap_sub` 747–768、`UnifyKind` 802–833、`force` 1158–1338、`frcs` 1345–1467、`quote` 1911–2213、`unify_catch` 2226–2249、`val_mentions_lvl` 2309–2350、`compose_case_trees` 2851–2924；
- `cxt.rs`：`subst_cxt` 456–482、`bind_slots` 490–506；
- `pattern_match.rs`：`probe_accessible` 381–459、`unify_indices` 467–508、Walk 三档消费 787–795；README §7.1/§7.2、design doc §4/§5/§9。

### 1.2 方法

1. 先为 unify 的每个臂列「形态 / 方向 / 可解 rigid / Ok 条件 / 失败档 / 假 Ok 可能」；
2. 对每条「可能假 Ok」的路径做方向性推导：要假 Ok 必须存在**信息丢失**或**方程替换（goal 不等价）**；
3. 用 `#[path = "../src/L07_sum_type/mod.rs"]` 把 L07 编进集成测试（`tests/l07_fast_parity.rs` 同款，只编 list/parser_lib），程序级用 `run(src)`，单元级用 `pub(crate)` 项（`Subst` / `Infer::force` / `UnifyKind` 等）；
4. **方法限制（诚实说明）**：`Cxt`/`Decls` 是私有 `use` 再导出、`MetaVar` 字段私有、`struct_eq`/`lossy_readback` 是私有 mod/字段，故 `unify` 本体、flex-flex kind、struct_eq 单元**无法从外部直接驱动**；本轮这些点用 [读码]+[推导] 或程序级观测替代，已在 §4 列出。

### 1.3 探针清单（源码与输出见附录）

| 探针 | 层级 | 目的 | 结果 |
|---|---|---|---|
| P1 | 程序级 | 组合臂是死分支 + 完备性回归（η 两次） | ✅ P1b 拒绝、P1a/P1c 通过 |
| P2 | 程序级 | 组合臂 env 换序反例 + 真值对照 | ✅ 真值 succ/zero 不等；当前因操作数错位先失败 |
| P3 | 单元（Subst/force） | extend 右偏 / compose 序 / VSub 嵌套 occurs 盲区 | ✅ 三条断言全过 |
| P4 | 单元（force） | fuel=1 时 frcs 读点静默丢精化 | ✅ fuel=1 → 裸 Rigid(y)；fuel=8 → U |
| P5 | 程序级 | 2026-12-05 修复 #1/#2 回归 | ✅ 4 条全按预期 |
| P6 | 程序级 | 缺 Obj 臂 / 中性自反 / 跨 enum 构造子 | ✅ P6b 复现自反失败 |

### 1.4 unify 分支表（按代码顺序；锚点 = 当前 HEAD 行号）

| # | 形态 (t,u) | 锚点 | 方向 / 守卫 | 可解 rigid | 返回 Ok 的条件 | 失败档 | 假 Ok 可能 |
|---|---|---|---|---|---|---|---|
| 1 | 入口 fuel 检查 | 905–918 | 递归入口先扣 1 | — | fuel>0 | Fuel | **F1（扣 1 后为 0 即进入静默降级窗口）** |
| 2 | 入口 acc 包裹 | 932–937 | spec 非空且 acc 非空 ⇒ 两侧 `force(wrap_sub(acc,·))` | — | — | — | 双重包裹按幂等论证无害 [推导]（§2.I4） |
| 3 | U,U | 940 | — | — | 恒 | — | 否 |
| 4 | Pi,Pi 同 icit | 941–963 | 逐域 + 闭包体（l+1，cxt.bind） | 穿参 | 域/体都 Ok | 子方程档 | 否；**icit 不等 → 双方 canonical → Absurd**（F12 [未证] 可达） |
| 5 | Rigid x = Rigid x' | 964–966 | 同名逐 spine | 穿参 | spine 逐项 Ok | 子方程档 | 否 |
| 6 | (Rigid(x,[]), 非 Flex)，x 可解 | 973–998 | 解入 spec.acc | **是** | occurs（浅+传递）都过 | occurs 失败 **Absurd（无 note）**；F10 | **F10（occurs 假阳性→假 Absurd）** |
| 7 | (非 Flex, Rigid(x,[]))，x 可解 | 999–1020 | 同上（右向） | **是** | 同上 | 同上 | 同上 |
| 8 | Decl = Decl 同名 | 1022–1028 | 逐 spine | 穿参 | spine Ok | 子方程档 | 否（异名 → #25 Undecided） |
| 9 | Flex m = Flex m 同名 | 1029–1031 | intersect / prune | 否（meta 求解） | 同 spine 或可剪 | 子方程档 | 否（intersect_go 长度失配回落 unify_sp） |
| 10 | Flex m ≠ Flex m' | 1032–1034 | flex_flex：短 spine 先，失败 meta_restore + kind 回滚后反试 | — | 任一方向 solve 成功 | 第二路档（**恒 ≥ Undecided** [推导]） | 否；R9 见 F13 |
| 11 | Lam,Lam | 1035–1042 | 两侧开体（l+1） | 穿参 | 体 Ok | 子方程档 | 否 |
| 12 | t,Lam η（t 可应用） | 1043–1050 | t v ≐ body v | 穿参 | — | 子方程档 | 否（v_applicable 守卫） |
| 13 | Lam,t η | 1051–1058 | 同上镜像 | 穿参 | — | 子方程档 | 否 |
| 14 | Flex,_ | 1059 | solve(m,sp,rhs) | 否 | invert+rename 成功 | 子路径均 note | 否 |
| 15 | _,Flex | 1060 | 同上 | 否 | 同上 | 同上 | **F4 依赖此臂（组合臂把 scrutinee=Flex 解掉）** |
| 16 | LiteralType,LiteralType | 1061 | — | — | 恒 | — | 否 |
| 17 | LiteralIntro = LiteralIntro | 1066 | 同值 | — | 同值 | 不同值→#25 **Absurd** ✓ | 否 |
| 18 | LiteralType × Prim/Decl | 1071–1076 | loose_string（sp.is_empty 只用于 None） | 穿参 | 未登记名且空 spine：Ok；已登记：unify(String, e.ty) | 见 F9 | 否（F9 是假 Absurd） |
| 19 | Prim a = Prim b 同名 | 1079–1081 | 逐 spine | 穿参 | spine Ok | 子方程档 | 否 |
| 20 | Prim ≠ Prim | 1082–1087 | — | — | 恒不 Ok | **Undecided**（已 note） | 否 |
| 21 | Sum = Sum 同名 | 1089–1101 | 逐参数 **zip**（不比 icit/type 槽） | 穿参 | 每参数 Ok | 子方程档 | **F11（长度不等静默截断，[推导] 不可达）** |
| 22 | SumCase = SumCase 同 case_name | 1109–1137 | 头名一致 + 逐 datas **zip**（不比 typ 值） | 穿参 | 每字段 Ok | 头名不同→**Absurd（无 note）** ✓ | F11 同上；typ 值不比依赖「datas 决定 typ」不变式 [推导] |
| 23a | Match,Match case-tree 组合 | 1157–1200 | **恰好一侧 scrutinee 是 Match** + env 两处**只查长度** | 穿参（递归 unify） | 组合后与**对方 scrutinee** Ok | 实际恒 Undecided（F2） | **F3/F4（潜在）** |
| 23b | Match,Match 结构快路径 | 1202–1210 | 5 项全等 + 预算无关 | 穿参 | 全等即 Ok | — | 否（struct_eq 无假 Ok 通道，§3） |
| 23c | Match,Match 规范形读回 | 1241–1250 | 仅 env 长度不等；读回前清 lossy、后检查 | 穿参（quote 内 force） | q1 结构等 + lossy=false | 落回 23d | **F1（清位时机）** |
| 23d | Match,Match 慢路径 | 1258–1321 | 预算 64 → scrutinee → 分支数 → 模式 α → 逐分支重求值 → pending 长度/icit/值 | 穿参 | 全部 Ok | 分支数/模式/pending/icit **均 note Undecided**（1270/1284/1310/1316） | 否 |
| 24 | Match, 其它 严格 η | 1326–1355 | pending 空 + 两侧 Rigid 同名 + 每臂 Any/Bind 且体 = Var(0) | — | 严格 η 才 Ok | 非 η/其它 → Undecided（已 note） | 否 |
| 25 | 兜底 unify_no_arm | 1356 / 1370–1390 | 双方 canonical 头形态不同 → **Absurd**（默认档，不 note）；否则 Undecided | — | 恒不 Ok | Absurd / Undecided | 假 Absurd 面：F9/F10/F12；**Obj 没有臂 → 落到这里（F8）** |

> 表中「可解 rigid」= spec 非空时该臂是否会把 bare rigid 写成 σ 的解（SpecSolve::acc）。
> **「假 Ok」的定义**：unify 返回 Ok 而两侧在真实语义下不等（会导致错误程序被接受 / 覆盖义务丢失）。

## 2. 逐条发现

### F1 fuel 池的「最后一格」：精化读点静默丢解，可把不等判成等  [S1 潜在] [推导 + 实测(机制)]

- **主张**：`unify` 入口先 `unify_fuel -= 1`（905–918），随后才 `force` 两侧。当剩余 fuel 恰为 1 时，入口扣到 0；此后 `frcs` 的 Rigid 读点 `if !burn(..) { return Val::Rigid(x, sp) }`（**mod.rs 1364–1370**）**静默丢弃 σ 的解**，且**不像其他 8 个降级点那样置 lossy_readback**。于是 `unify(VSub(Rigid x, {x:=W}), Rigid x)` 在 fuel=1 时两侧都变成裸 `Rigid(x)`，命中同名 Rigid 臂（964–966）返回 **Ok**，而真值为 W vs x（一般不等）。
- **推导 / 代码锚点**：
  - `mod.rs:1345–1387`（frcs）：`Val::Rigid` 命中后 `if !burn(&self.unify_fuel) { return Val::Rigid(x, sp); }` —— 无 `lossy_readback.set(true)`；
  - `mod.rs:1158–1204`（force）：VSub 入口直接进 frcs，入口不烧 fuel，因此「最后 1 格」全部留给读点；
  - `unification.rs:918`：入口扣减发生在任何 force 之前 ⇒ 只要到达 unify 时池为 1，入口 force 必然在 fuel=0 上跑；
  - 消费点：`unify_catch`（2226–2249）只把 Err 变成文案；**Ok 被无条件采信**；分支体检查、索引方程、覆盖探测都吃这个 Ok。
- **反例 / 实测**：
  - `cargo test --test review_unify_probe -- --exact p4_fuel_boundary_silently_drops_refinement --nocapture`，`TYPORT_UNIFY_FUEL=1`：`force(VSub(x, {x:=VSub(y,{y:=U})}))` = `Rigid(Lvl(1), [])`（精化被丢）；`=8` 时正确展开为 `U`（附录 B）。
  - unify 层的最终 Ok 需要私有 `Cxt`，本轮**未能端到端实测**：标 [推导]。但「两侧强制后同形」是代码直读，且 P4 证明「读点会静默返回裸 rigid」这一前提。
- **判定**：机制成立；端到端触发 [未证]。触发条件是**自然的**：池是每个顶层检查共享的（`unify_catch` 4096 充值、递归扣减），README §7.2 自己记录「极深嵌套模式负载下 fuel 会耗尽」——耗尽前最后一步正是这个窗口。
- **建议**（两层都要）：① `frcs` 的 Rigid fuel 分支补 `self.lossy_readback.set(true)`；② 把「清位/检查」提到 unify **顶层入口**（与 `reset_unify_kind` 同点，`unify_catch` / `unify_indices`）——现在的 `set(false)` 在 1242，晚于入口 force（见 F7）；更保守：fuel 窗口内**任何** Ok 都降级为 Undecided（`lossy_readback` 为 true 时 unify 返回 Ok 也应改 Err）。
- **若修复错误会怎样**：只在 1242 清位 = 继续漏入口 force；只在 frcs 置位 = 被 1242 清掉。两者必须同时做，或在顶层保存/恢复 flag。

### F2 case-tree 组合臂：把「组合后的 Match」与对方 **scrutinee** 比较 ⇒ 成死分支并抢跑（完备性回归）  [S2] [读码 + 实测]

- **主张**：`unification.rs:1191–1195` 的递归调用传的是 `(**s2).clone()` / `(**s1).clone()`，即**对方 match 的 scrutinee**，不是对方整个 Match。组合后的值 `rewritten` 是一个 `Val::Match`；`Match vs 非 Match` 只有严格 η（1326–1355：每臂 Any/Bind 且体恰为 `Tm::Var(Ix(0))`）能 Ok，而 `compose_case_trees` 的每个分支体都被包成 `Tm::Match(...)`（2851–2869）⇒ **永远不 η**；空 case 树又被 `!cases.is_empty()` 排除 ⇒ 该臂实际**只能 Err(Undecided)**。它又排在快路径（1202）、规范形（1241）、慢路径（1258）之前并**提前 return**，于是把本可由常规路径判等的情形打成 Undecided。
- **推导 / 代码锚点**：1157–1200（组合块）、1202–1210（快路径）、1190（rewritten 构造）、1329–1349（η 守卫与 note）、2851–2869（body 恒为 `Tm::Match`）。
- **反例 / 实测**（附录 B）：
  - `def idm(k: Nat) = match k { case y => y }`；
  - P1a `Eq[Nat] (idm k) k = refl (idm k)` → **Ok**（η 基准成立）；
  - P1b `Eq[Nat] (idm (idm k)) (idm k) = refl (idm (idm k))` → **Err**（本应由「慢路径：scrutinee η + 分支表相同」判等；组合臂抢跑后拿 `Match(idm k)·{y=>y}` 与 scrutinee k 比，η 失败）；
  - P1c 自比较 → Ok（快路径，不经过组合臂）。
  - 与 Lead/empirical 的变异实验一致（`if false` 关掉组合条件后 P1b 变 Ok）。
- **判定**：成立。**级别 S2（完备性/诊断）**，不是 S1：该臂的 Err 是 Undecided，不伪装 Absurd。
- **建议**：要么把操作数改为「对方整个 Match」（重建 `Val::Match(s2, env2, cases2, pending2)`）——但**必须同时做 F3**；要么在修好前**删掉该臂**（当前它只会降低完备性；经验上「它想解决的 mul_succ_left」并未因此通过）。
- **顺带**：`docs/l07-stuck-match-case-tree-composition.md` §5 声称「实验代码 git stash、未进入主干」，而 HEAD 同时有 force 侧（默认关闭，`L07_COMPOSE`）与 unify 侧（**默认启用**）两份实现 ⇒ 文档与代码矛盾 [读码]（S4，chain 可复核）。

### F3 组合臂的 env 前提只查长度：内层/外层 env 不同源时组合语义错误（被 F2 掩盖的真 S1）  [S1 潜在] [推导 + 实测(反例真值)]

- **主张**：`compose_case_trees` 的层级推导（mod.rs:2830–2850）依赖「内层 match 的捕获 env **就是**外层 env」（同 2838–2839 原文），但组合臂只检查 `env1.len() == env2.len()`（1164）与 `e.len() == env1.len()`（1173–1178），**不查内容**。当内层 match 来自 **def 调用**（而非语法上的嵌套 match）时，它的捕获 env 是**被调函数**的形参 env，与外层 env 可以同长但不同值/不同序。
- **推导 / 代码锚点**：
  - 构造（附录 A 的 `HDR2` / P2）：`f(a,b)=match a {…}`、外层 `outer(x,y)=match (f y x) { case zero => x; case succ(n) => zero }` ⇒ 内层 env = `[x,y]`（f 的 b=x 在 head）、外层 env = `[y,x]`；同长 2、顺序相反；
  - 组合把外层分支体（在 `[y,x]` 下书写）按 `shift_tm(b2,|p1|,|p2|)` 搬进内层 env `[x,y]` ⇒ x↔y 交换；
  - 真值实测 P2c：`outer (succ zero) zero = succ zero`，`g zero (succ zero) = zero`（两侧确实不等）；
  - 当前 P2a 仍 **Err**：因为 F2 的操作数错位，组合臂没有拿 `rewritten` 与对方整个 Match 比，而是与 scrutinee（Rigid）比 ⇒ η 失败。**F3 因此当前不可达**。
- **判定**：前提违反成立 [推导]；程序级假 Ok **当前不可达**（被 F2 挡住），但**一旦按 F2 的建议修操作数，它就是真 S1**（需要 `struct_eq::env_eq(e2, env1)` 级别的守卫；1164 的 `env1` vs `env2` 长度检查也不够，应同时要求内容等价/同源）。
- **残余可能性 [未证]**：`a_inner`/`b_inner` 用 `matches!(s1.as_ref(), Val::Match(..))` 判断——**看不穿 `Val::VSub`**。若一侧 scrutinee 是 `VSub(·, σ)` 且 σ 下是 Match，则 `a_inner=false` 但递归 `unify(rewritten, s2)` 会在入口 force 后得到 Match/Match（慢路径逐分支重求值）⇒ 组合臂可与真 Match 比较，此时 F3 的环境错位可能直接产生假 Ok。该状态在 `subst_cxt`（cxt.rs:456–482 把 env 槽包 VSub）后的分支体里**理论上可构造**，但本轮未做出程序级反例 ⇒ [未证]。
- **建议**：同 F2；最小判据：`env_eq(e2, env1)` **且** `env_eq(env1, env2)`。

### F4 组合臂的 meta 副作用与「对方 scrutinee 是未解 meta」的假 Ok 窗口  [S1 潜在] [推导][未证可达]

- **主张**（回答 Lead 的补充）：① 该臂 `return self.unify(...)`（1191–1195）**没有 meta 快照/回滚**（对比 flex_flex 796–816 的 `meta_snapshot`/`"meta_restore"`），递归 unify 失败前 solve 的 meta 会留在 metacontext 里；正常路径不经过该臂，因此副作用集与修复前不同（对 unify_indices / 臂检查这类**不回滚**的调用方可见）。② 更重要的是：它把目标 `A ≐ B` 替换成 `rewritten ≐ sB`（B 的 scrutinee）。若 `sB` 是**未解 meta**，该方程命中 1059–1060 的 Flex-solve 臂（在 1138 的 Match/Match 之前）→ `solve(sB := rewritten)`，**可以成功并返回 Ok**。此时 `B = Match(sB,…)` 只被判成与 `rewritten` 相等，而未与 A 的语义比较 ⇒ 假 Ok。**这与「该臂永远只能 Err」的说法不符**：对 Rigid/规范 scrutinee 恒 Err（F2），对 Flex scrutinee 存在 Ok 窗口。
- **推导 / 代码锚点**：1059–1060（Flex solve 先于 1138）、1191–1195（无快照）、1190（rewritten 含 Tm::Match 体）、`solve`→`rename` 的 Match 臂（651–668）会对组合后的分支体 `eval`——若 F3 的移位错误导致 index 越界，**可在 rename/eval 处 panic unbound de Bruijn index**（force 侧正因此默认关闭，见 mod.rs:1229–1239），LSP 常驻进程不可接受。
- **判定**：副作用成立 [读码]；假 Ok 窗口 [推导]，**可达性 [未证]**（需要「卡住 match 的 scrutinee 是未解 meta」的值；L07 的洞目前只在类型位置，未构造出）。
- **建议**：修操作数的同时（a）加 meta 快照/回滚（与 flex_flex 同款），（b）组合前 `force` 两侧 scrutinee 再看是否 Match（穿 VSub），（c）保留 `a_inner==b_inner` 的快速返回条件不变。

### F5 2026-12-05 修复 #1 复核：三处结构失败都 note，臂内无第四处漏点  [S3 修复有效] [读码 + 实测]

- **主张**：三处结构失败——分支数不等（1263–1272）、模式表不同（1276–1286）、pending 长度不等（1306–1312）——都显式 `note_unify_kind(Undecided)`；**第四处** pending 的 **icit** 不齐（1313–1318）也已 note。逐条枚举该臂所有非语义失败出口后，**没有**仍落默认 Absurd 的结构失败。
- **代码锚点**：1263–1272、1276–1286、1306–1312、1313–1318；默认档来源 `UnifyKind::Absurd`（816–823、1013 初始化）与消费 `pattern_match.rs:446–452、784–795`。
- **反例 / 实测**：
  - P5a 缺 c1 → `match 不完整：缺少构造子 c1`（修复前是 Ok）；
  - P5b 写全两臂 → `无法判定：模式 c1 的索引方程无法判定…`（修复前是「分支不可达」）；
  - 既有回归 `test_arm_order_does_not_fake_absurd`（tests.rs:362–400）覆盖同一场景。
- **判定**：修复 #1 **真修**（在 Match×Match 臂内）；但**覆盖范围有缺口**：组合臂（F2）在结构检查**之前**提前 return，使 Match 值若带嵌套 scrutinee 便不再走这三处 note（它的 Err 仍是 Undecided，故不产生假 Absurd，只是分档由 η 臂给出）。

### F6 2026-12-05 修复 #2 复核：alpha_eq 是真 α-等价、四个使用点都对  [S3 修复有效] [读码 + 实测]

- **主张**：`PatternDetail::alpha_eq`（mod.rs:317–328）忽略 `Bind` 源码名、保留骨架（Any/Bind/Con+子模式递归），`Con` 比构造子名（`n1.data`，忽略 span）；`bind_count` 由骨架唯一决定（298–304：Any/Bind=1，Con=1+Σ）。**Any≠Bind 从严**（314–316），只拒好程序、不放过坏程序。
- **使用点（4 处，全覆盖）**：快路径 1205、慢路径 1277、`struct_eq::Val::Match` 194、`struct_eq::Tm::Match` 335。**不用**覆盖探测（`cover_at` 走构造子/字段路径，mod.rs:369–381，无需模式相等）与 pretty（`pretty_pattern` 故意渲染源码名，pretty.rs:278–284）。
- **反例 / 实测**：P5c `fa`/`fb` 只差 binder 名 → **Ok**；P5d `case _` vs `case z` → **Err**（Any vs Bind，符合 README §7.1）。
- **判定**：修复 #2 **真修**。瑕疵：unification.rs:1278–1279 的注释仍写「PatternDetail 的 PartialEq 让 Bind 的名字参与比较」，描述的是修复前行为，易误导 [读码]（S4，small）。

### F7 2026-12-05 修复 #3 复核：机制在，但降级点计数、覆盖与清位时机三处不完整  [S2/S4] [读码 + 实测]

- **主张**：
  1. `set(true)` 实际 **8 处**：1176（meta 环）、1180（meta 展开 fuel）、1226（Match 重选 fuel）、1249（compose，默认关闭分支）、1275（Decl prim fuel）、1297（Decl 展开 fuel 兜底）、1318（Prim fuel）、1330（Obj 投影 fuel）。README §7.1 #3 写「6 个降级点」⇒ **计数不准** [读码]。
  2. **漏 1 处**：frcs 的 Rigid 读点 fuel 耗尽返回裸 rigid（1364–1370）**不置位**（F1 的机制）。
  3. **清位时机错**：1242 的 `set(false)` 在 unify 入口 force（926–937）**之后**。入口 force 期间发生的任何有损降级（F1 的读点、meta 环、Decl/prim fuel）会被清掉；随后 quote 只要自身不再降级，`!lossy_readback.get()` 就为真，读回被当作判等证据。
  4. **所有 quote 消费点已核对**：唯一把 quote 产物当**相等证据**的是 1247（`tm_eq(q1,q2)`）；其余 quote 调用（错误文案 910/911/922/923/2245/2246、`nf` 2219、`close_val` 2223、`close_ty` 1048、elaboration.rs 的 binder quote、observe.rs 显示、pattern_match.rs 的 binder quote）都只用于显示/上下文，**不需要**检查该位。这一点是对的。
  5. **另一个未置位点 [未证可达]**：force 的 Match 重选里 `eval_aux` 返回 None（1212–1223）时会带着 SumCase scrutinee 继续卡住且不置位（1291–1298 只覆盖 Decl 兜底）——需要「构造子值上无臂可选」的病态 case 树（例如组合/手写 Match 值），本轮未构造。
- **反例 / 实测**：P4（`TYPORT_UNIFY_FUEL=1` → 读点静默丢精化；`=8` → 正确）；F1 的推导链给出「清位后读回相同」的假 Ok 场景（m1 的 VSub 被丢、m2 本就是裸 rigid，q1=q2）。
- **判定**：修复 #3 **部分有效**：它确实把「quote 期间的新降级」挡住了，但挡不住「入口 force 的旧降级」与「frcs 这类根本没置位的降级」。S2（护栏不完整）→ 在 F1 组合下升级为 S1 窗口。
- **建议**：`lossy_readback` 改为在每个顶层合一入口（`unify_catch` / `unify_indices` / `probe_accessible`）与 `reset_unify_kind` 同点清位；frcs 读点补 `set(true)`；Match 重选 None 分支补 `set(true)`；README 计数改成「8 处 + 2 处待补」。

### F8 缺 `(Val::Obj, Val::Obj)` 臂：卡住投影的自相等被拒（自反性失败）  [S2] [读码 + 实测]

- **主张**：`unify` 没有 Obj 臂（全文 `Val::Obj` 只出现在 rename/quote 分支，unification.rs 366/450/536/562），于是 `unify(Obj,Obj)` 落 `unify_no_arm`；`is_canonical_head`（1379–1390）不含 Obj ⇒ 记 Undecided ⇒ Err。任何「中性值上的 .field 投影与自身相等」的方程都失败。
- **反例 / 实测**：P6b `def eqv[A](n: Nat, t: Vec[A] n): Eq[Nat] t.len t.len = refl (t.len)` → **Err**（错误信息两侧打印完全相同）；对照 P6c 中性变量自相等 → Ok。P6a 证明投影本身可用。
- **判定**：成立（可达，S2 完备性；不产生假 Ok——方向是保守拒绝）。这在索引族里 `t.len` 是常见形态，完备性损失会实际咬到用户。
- **建议**：加臂 `(Val::Obj(x,n,s), Val::Obj(y,m,t)) if n == m => { unify(x,y)?; unify_sp(s,t) }`（n/m 是 `Span<SmolStr>`，比 `.data`）。

### F9 loose_string 的 `Some(e)` 分支忽略 spine：已登记名带实参时用整条 e.ty 比 ⇒ 假 Absurd（不是假 Ok）  [S2 潜在] [推导]

- **主张**（Lead Q1）：`loose_string`（872–892）对已登记名 `e` 一律 `unify(LiteralType, e.ty)`，**完全不看 sp**；`sp_is_empty` 只在 None 分支使用。于是「String ≐ 已登记原语的**应用**（带非空 spine）」等价于 `LiteralType ≐ Pi(…)`——两侧都是 canonical ⇒ **Absurd**。这不是假 Ok（不可能把不等判等：LiteralType vs Pi 永不 Ok），而是**假矛盾**：Absurd 被覆盖检查读成「构造子不可达」⇒ 可能静默丢掉覆盖义务（与修复 #1 同一条后果链）。
- **可达性 [未证]**：需要索引/类型位置出现「已登记函数名的卡住应用」（如 `string_concat x "a"`，x 非字面量时保持 `Val::Decl("string_concat", sp)`）与 String 相等；String 索引的 GADT 或类型层应用才可能把它喂进 `unify_indices`。更自然的路径是「已登记名 + 空 spine」（如 `string_to_global_type` 的未知名逃逸舱口）——那走的是正确分支。
- **判定**：代码事实成立；程序级可达性未证。**若修**：`Some(e)` 分支应只在 `sp.is_empty()` 时比较 `e.ty`，否则守成 Undecided（判不出），绝不 Absurd。
- **附**：`(Prim a = Prim b)` 同名但 a 已登记（L07 的 builtin 都登记为 Decl，Prim 是 Tm::Prim 形态）的情况由 1079–1081 处理，不受影响。

### F10 occurs 失败不 note（默认 Absurd）：设计如此，但 `val_mentions_lvl` 扫 Match env 与「env 不是值身份」原则冲突  [S1 潜在/S3] [推导]

- **主张**（Lead Q2）：spec 解臂的 4 处 occurs 失败都 `return Err` 而**不 note**（980–983 浅 occurs、987–994 传递 occurs；1006–1009、1009–1016 右向）。默认档 = Absurd（816–823）。按 design doc §5「occurs 失败 => Absurd（对齐旧 pm_solve false ⇒ Err）」这是**有意**的：可解 rigid 解不出的方程 = 该分支不可达。所以「不 note」本身不是缺陷 [推导]。
- **真正的风险**：`val_mentions_lvl`（2309–2350）把 `Val::Match` 的**捕获 env 槽与 pending** 都计入「提及」（2341–2345），把 `Lam/Pi` 整块跳过（2346）。而 unify 自己的规范形捷径（1215–1220）明确写着「卡住 match 的捕获 env 是表示的实现细节，不是值的身份」。两处口径冲突：若 x 只出现在某个**分支体从不引用的 env 槽**里，`val_mentions_lvl` 会报「提及 x」⇒ 假阳性 ⇒ Absurd ⇒ **覆盖义务被静默跳过**（与修复 #1 完全同一条后果链）。可达性 [未证]（需要一个能构造出「未使用 env 槽含目标层级」的卡住 match 值；在分支体检查的期望类型里理论上可出现）。
- **判定**：分档口径**按设计**；假阳性风险 [推导][未证可达]。级别：若可达是 S1（覆盖），否则只是 S3 的笔记问题。
- **建议**：要么 occurs 失败改 note Undecided（代价：真正不可解的分支不再被剪掉——与 with-K 教学取舍一致），要么把扫描面收窄到「值身份」位置（去掉 Match env）；README §7 应登记这条口径冲突。

### F11 `Sum`/`SumCase` 的 zip 静默截断：当前不可达（给出了论证），但无防御  [S3] [推导]

- **主张**（Lead Q3）：`Sum` 臂（1089–1101）与 `SumCase` 臂（1126–1136）用 `zip`，长度不等时短的一侧截断 ⇒ 多出的参数/字段被忽略 ⇒ 不等可判等（假 Ok 方向）。
- **不可达论证 [推导]**：
  - `Val::Sum` 的构造点只有 `eval(Tm::Sum)`（模板来自 enum 声明，params 个数固定）、`frcs`/`quote`（逐项保持长度）、`rename`（保持）、测试里手工构造。同名 Sum 的 `name` 是全局 decl 键，重定义被拒（README §2），故**同 name ⇒ 同 arity**。
  - `Val::SumCase` 的 `datas` 个数由构造子 binder 数固定（eval 从声明模板取）；同 case_name 跨 enum 的情形由「typ 头名一致」检查（1121–1125）localize（P6d 实测跨 enum 同名构造子被拒）；同 enum 同构造子 ⇒ 同 arity。
  - 索引/参数被 prune / frcs / quote 只包裹不增删。
  - 所以两同名 Sum / 同 ctor SumCase 的 arity 恒等 ⇒ 截断不发生。
- **残余**：若将来新增构造路径（L13 的 Call 快路径、canonical 重写、测试值）破坏该不变式，当前会**静默**判等而非报错。建议 `debug_assert_eq!` + 不等时 note Undecided 并 Err。
- **附带 [推导]**：Sum 臂只比参数**值**（`a.1`）不比参数**类型**槽（`a.2`）；良型的 Sum 值里参数类型由族声明与前序参数唯一决定，故无害——但这也依赖「值齐型」不变式，同 F11 一起建议登记。

### F12 其它「判不出→Absurd」/「真矛盾→Undecided」路径盘点  [S3] [读码]

- **Absurd 档（默认，不 note）的出口全集**（unification.rs 全部 `Err(UnifyError)` 中未 note 的）：981/992/1007/1014（occurs，F10 设计使然）、**1123**（SumCase 头名不同——跨 enum 同名构造子，确实不同值 ⇒ 真矛盾 ✓）、1356→1375（`unify_no_arm` 仅在双方 canonical 头时 Absurd）。
- **可能被误记 Absurd 的**：① F9（loose_string 已登记名带 spine）；② F10（occurs 假阳性）；③ `(Pi,Pi)` icit 不等（941 的守卫失败 → 双方 canonical → Absurd）——若「隐式/显式绑定器差异」在定义相等里应被忽略，则是假矛盾；源码路径未构造出 [未证]；④ `(SumCase,SumCase)` 里 typ 不是 Sum 时跳过且头名不同 → 落 unify_no_arm（SumCase 双方 canonical）→ Absurd；typ 非 Sum 的 SumCase 值在良型源码里不可达 [推导]。
- **真矛盾→Undecided（只损诊断/完备，不损健全）**：不同中性头（Decl 异名）、不同 Rigid、非 η 的 Match vs 其它、flex-flex 失败、预算耗尽等——都是保守方向 ✓。
- **分档恒定性**：`note_unify_kind` 只升不降（1118–1125），reset 只在顶层入口（`unify_catch` 2229、`unify_indices` 489 每方程）——没有发现「同一方程内先 Absurd 后误降」的路径；flex_flex 的 `set(kind_before)`（810）是唯一硬回写，见 F13。

### F13 UnifyKind / fuel / 预算的 reset 点与 R9 复核  [S3] [推导 + 读码]

- **reset 点**：`unify_catch`（2228–2229：match 预算 + kind + fuel 充值 4096）；`unify_indices`（489/492：每方程 kind + match 预算，fuel 由 `probe_accessible` 与 pattern 编译入口 `meta_refuel` 充值，pattern_match.rs:167/408）；`probe_accessible` 自身入口也充值（408）并按构造子独立。**未发现**漏 reset 的顶层入口 [读码]。
- **note 点**：24 处，全部是 Undecided/Fuel（从不显式 note Absurd——Absurd 只作为默认）；rank 单调 ✓。
- **flex_flex 的 R9**（796–816）：`snap = meta_snapshot()`、`kind_before = unify_kind()`；第一路 Err → `meta_restore(snap)` + `set(kind_before)` → 反试。
  - **推导**：`go` 的两条腿只调用 `invert`/`solve`，而这两族**每条 Err 出口都 note ≥ Undecided**（invert_go 127、prune_ty_go 189、prune_meta 221、prune_vflex_go 260/270、prune_vflex 301、rename 557/563/570/579、solve_with_pren 717）。因此反试**失败**时终值必 ≥ Undecided，不可能出现「第二路真 Absurd」。R9 声称的「真 Absurd 被第一路 Undecided 污染」**在 flex-flex 内不可复现**；它的 `set(kind_before)` 只在「第二路静默失败」时才会把 Undecided 降回 Absurd——而我找不到静默失败出口 ⇒ R9 实际是**无害的 no-op**，且**引入了一个理论风险**（若将来有静默 Err，反而会造出假 Absurd）。
  - 另一个小问题：反试**成功**时 kind 仍可能 > Absurd（第一路注记被恢复，第二路成功不清理）——但 Ok 的消费方不读 kind，无影响。
  - **[未证]**：从外部无法构造 `MetaVar`（字段私有、`new_meta` 私有），故未能实测 kind 终值；上述为逐出口读码 + 穷举推导。
- **fuel→Undecided 映射**：`fuel==0` 的入口检查记 Fuel（915）；覆盖检查只区分 Absurd（`k != Absurd` → 可达，450/792）⇒ Fuel/Undecided 都按可达（保守）✓。**但** F1 说明 fuel 窗口里存在「不是 Err 而是 Ok」的路径，**不经过**这个映射——这是分档机制覆盖不到的方向。
- **README §8 计数**：写「66 个测试 … 静态核对 70」，实测 **74**（本轮基线）；README §7.1 #3 的「6 个降级点」实为 8（+2 个未置位）。S4。

## 3. 已验证为好的部分（避免误伤）

1. **常规结构臂没有发现可达假 Ok**：U/Pi/Lam/Sum/SumCase/Prim/Decl/Literal 各臂的 Ok 条件都能落成「同一构造子 + 逐子项等式」；`Val::Decl` 异名、`Prim` 异名、非 η 的 Match 都保守 Err，方向对。
2. **unify_no_arm 的 canonical 划分**（1378–1390）覆盖了 R1 需要的形态组合（Sum×LiteralType、U×Sum、Sum×Pi 等 → Absurd），空类型零臂 match 的误拒已修；Obj 不在其中是唯一漏（F8）。
3. **flex-flex 双方向 + meta 快照回滚**（770–817）实现正确：`meta_restore` 的 undo-log（mod.rs:1066–1083）先逆放覆写再截断追加，`overwrite_meta` 是唯一覆写入口（1041–1044）——没有发现逃逸写。
4. **intersect**（819–863）：同 meta 同 spine → Ok（同一项自反，正确）；spine 长度失配回落 `unify_sp` 的 Undecided（不 panic）；剪枝路径 `prune_meta` 的 solver 与 L05 同构。
5. **`Subst` 的三条核心不变式实测成立**（P3a/P3b）：extend 右偏取最新；compose 内层先应用、外层覆盖同键；lookup_hit 条件包裹对空 σ 零开销。
6. **struct_eq 没有假 Ok 通道**：VSub 同 Rc 才短路（82–88，不同 Rc 保守 false）；Match 的 pending **值 + icit** 都比（206–211，含 2309e2a4 回归注释）；EQ_BUDGET 耗尽返回 false（36/76–78）只会让快路径回落；同址短路只对同一对象。**`struct_eq(a,b)=true ⇒ force 后 a、b 定义相等`：未找到反例**（理由：忽略的只有 span 与 binder 名，二者不影响值；VSub 要求同一替换实例；Rc 同址即同一值）。
7. **Match×Match 快路径 + 慢路径 + 规范形捷径的顺序**是对的：快路径对同源值短路（防递归展开），慢路径逐分支在 fresh rigid 下重求值（作用域正确），规范形只在 env 长度不等时有界尝试。
8. **2026-12-05 #1/#2 两条修复实测真修**（P5a–P5d）。

## 4. 未能验证 / 后续

| 项 | 原因 | 建议由谁/怎么补 |
|---|---|---|
| flex-flex 的 kind 终值（R9） | 外部无法构造 `MetaVar`（私有字段 / 私有 `new_meta`），`unify` 需要私有 `Cxt` | 在 `src/L07_sum_type/tests.rs`（crate 内）加单测；或给 Infer 加 `#[cfg(test)] pub(crate)` 工厂 |
| struct_eq 单元（VSub 异 Rc、预算耗尽） | `mod struct_eq` 私有 | 同上，crate 内单测；或临时 `pub(crate)` |
| 自然 fuel 耗尽的端到端假 Ok | 需要「池恰为 1 时进入带 VSub 的方程」的程序级构造；本轮只做到 force 级 P4 | 构造深嵌套依赖 match（>4093 burn）后紧跟一个精化读点比较；可用 `TYPORT_UNIFY_FUEL` 二分定位 |
| 组合臂在 `VSub(Match)` / Flex scrutinee 下的可达性 | 需要分支体在 `subst_cxt` 后求值出「捕获 env 槽是 VSub(Match)」的卡住 match 值 | empirical 可从 let 绑定值的方向尝试；或给 Infer 注入构造钩子 |
| F9 / F10 的程序级可达性 | 需要 String 索引 / 未使用 env 槽含目标层级 | 与 empirical/chain 共享反例构造 |
| `lvl2ix` release 降级 | `debug_assert!(false)` 在 debug 下会响；release 静默 `Ix(0)`，若越界会让不同 rigid 读回同一项（假 Ok 潜力） | 全仓搜 quote 层级调用点；跑 release 构建下的深层 η（本轮未跑 release） |
| `Val::Sum` 参数类型槽不比 | 需要构造「同值不同型」的 Sum 值 | 与 F11 一起在 crate 内测试 |
| 组合臂 meta 副作用的实际影响 | 需要不回滚的调用方（unify_indices/臂检查）× 部分 solve 的序列 | 在 crate 内断言 unify_indices 失败后 meta 表状态 |

## 5. 给 Lead/终稿的一句话分级

- **S1（潜在健全性，需产品化前堵）**：F1（fuel 边界静默丢精化 → 可假 Ok）、F3/F4（组合臂：修 F2 操作数后 env 长度前提变真 S1；当前被 F2 掩盖）。
- **S2（可达的完备性/诊断缺陷）**：F2（组合臂死分支 + 抢跑）、F8（缺 Obj 臂，自反失败）、F7（lossy 护栏覆盖不全）、F9/F10（假 Absurd 风险，可达性未证）。
- **S3（工程/加固）**：F11（zip 无防御）、F12（icit、typ-非 Sum 等 [未证] 面）、F13（R9 no-op + 计数）。
- **S4（文档）**：README §7.1 #3「6 个」、README §8「66/70」、design doc §9.2 与代码矛盾（`(LiteralIntro,LiteralIntro)` 臂**存在**，unification.rs:1066）、l07-stuck-match-case-tree-composition §5 与 HEAD 矛盾、unification.rs:1278 注释过时。


---

## 附录 A：探针源码（tests/review_unify_probe.rs，跑完已删除）

说明：`#[path]` 只编 list / parser_lib / parser_lib_resilient / L07_sum_type（`tests/l07_fast_parity.rs` 同款），
程序级用 `run(src)`，单元级用 crate 内可见的 `pub(crate)` 项（Subst / Infer::force / UnifyKind）。
`Decls` 用 `Default::default()` 类型推断取得（类型名不可命名但可推断），`Cxt` 不可命名因此 `unify` 本体未直接驱动。

```rust
//! T2 unify 审计探针（临时，跑完删除）。
#[path = "../src/list.rs"]
mod list;

#[path = "../src/parser_lib.rs"]
mod parser_lib;

#[path = "../src/parser_lib_resilient.rs"]
mod parser_lib_resilient;

#[path = "../src/L07_sum_type/mod.rs"]
mod L07_sum_type;

use std::rc::Rc;

use list::List;
use L07_sum_type::{Infer, Lvl, Subst, Val};

fn run_src(src: &str) -> Result<String, L07_sum_type::Error> {
    let input = src.to_owned();
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || L07_sum_type::run(&input, 0))
        .unwrap()
        .join()
        .unwrap()
}

fn show(tag: &str, src: &str) {
    match run_src(src) {
        Ok(out) => println!("{tag}: OK out=[{}]", out.trim().replace('\n', " / ")),
        Err(e) => println!("{tag}: ERR {}", e.to_string().lines().next().unwrap_or("")),
    }
}

const NAT_EQ_IDM: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def idm(k: Nat): Nat =
    match k {
        case y => y
    }
"#;

// ───────────────────────── P1/P2：case-tree 组合分支 ─────────────────────────
#[test]
fn p1_case_tree_composition() {
    show(
        "P1a eta-base  idm k == k",
        &format!("{NAT_EQ_IDM}\ndef eq1(k: Nat): Eq[Nat] (idm k) k = refl (idm k)\n"),
    );
    show(
        "P1b eta-twice idm (idm k) == idm k",
        &format!("{NAT_EQ_IDM}\ndef eq2(k: Nat): Eq[Nat] (idm (idm k)) (idm k) = refl (idm (idm k))\n"),
    );
    show(
        "P1c flat      idm (idm k) == idm (idm k)",
        &format!("{NAT_EQ_IDM}\ndef eq3(k: Nat): Eq[Nat] (idm (idm k)) (idm (idm k)) = refl (idm (idm k))\n"),
    );

    let hdr2 = r#"
enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def f(a: Nat, b: Nat): Nat =
    match a {
        case zero => zero
        case succ(n) => zero
    }

def g(p: Nat, q: Nat): Nat =
    match p {
        case zero => p
        case succ(n) => p
    }
"#;
    show(
        "P2a env-swapped",
        &format!(
            r#"{hdr2}
def outer(x: Nat, y: Nat): Nat =
    match (f y x) {{
        case zero => x
        case succ(n) => zero
    }}

def bad_swapped(x: Nat, y: Nat): Eq[Nat] (outer x y) (g y x) = refl (outer x y)
"#
        ),
    );
    show(
        "P2b env-same-order",
        &format!(
            r#"{hdr2}
def outer2(x: Nat, y: Nat): Nat =
    match (f x y) {{
        case zero => x
        case succ(n) => zero
    }}

def bad_unswapped(x: Nat, y: Nat): Eq[Nat] (outer2 x y) (g y x) = refl (outer2 x y)
"#
        ),
    );
    show(
        "P2c concrete values s1 / s2",
        &format!(
            r#"{hdr2}
def outer(x: Nat, y: Nat): Nat =
    match (f y x) {{
        case zero => x
        case succ(n) => zero
    }}

def s1: Nat = outer (succ zero) zero
def s2: Nat = g zero (succ zero)
println s1
println s2
"#
        ),
    );
}

// ───────────────────────── P3：Subst 不变式 ─────────────────────────
#[test]
fn p3_subst_invariants() {
    let empty = Rc::new(Subst::default());
    // ① extend 右偏：同键后写覆盖（lookup 沿链取最新）
    let s1 = Subst::extend(&empty, Lvl(0), Val::U);
    let s2 = Subst::extend(&s1, Lvl(0), Val::LiteralType);
    assert!(matches!(s2.lookup_hit(Lvl(0)), Some(Val::LiteralType)), "extend 应右偏取最新");
    assert!(matches!(s1.lookup_hit(Lvl(0)), Some(Val::U)));
    println!("P3a extend right-bias: newest wins = LiteralType (ok)");

    // ② compose：内层先应用、外层覆盖同键
    //    inner = {a := b}；outer = {b := U}；compose(outer, inner) 读 a 应到达 U。
    let a = Lvl(0);
    let b = Lvl(1);
    let inner = Subst::extend(&empty, a, Val::Rigid(b, List::new()));
    let outer = Subst::extend(&empty, b, Val::U);
    let comp = Subst::compose(&outer, &inner);
    let infer = Infer::new();
    let decls = Default::default();
    let va = infer.force(&decls, Val::VSub(Rc::new(Val::Rigid(a, List::new())), comp.clone()));
    println!("P3b compose(outer{{b:=U}}, inner{{a:=b}}) force(a) = {va:?}");
    assert!(matches!(va, Val::U), "compose 应把内层解再置于外层之下");
    //    同键覆盖：inner {a:=b}，outer {a:=U}，读 a 应为 outer 的 U
    let outer2 = Subst::extend(&empty, a, Val::U);
    let comp2 = Subst::compose(&outer2, &inner);
    let va2 = infer.force(&decls, Val::VSub(Rc::new(Val::Rigid(a, List::new())), comp2));
    assert!(matches!(va2, Val::U), "compose 同键应由外层覆盖");

    // ③ occurs_transitive 经 VSub 嵌套的盲区（review R2）：
    //    outer = {b := x}；v = VSub(Rigid(b), inner)（inner 不解 b）。
    //    浅 occurs 只看 VSub 内层 ⇒ false；但 force 之后 b 会展开成 x ⇒ 环。
    let x = Lvl(7);
    let outer_acc = Subst::extend(&empty, b, Val::Rigid(x, List::new()));
    let inner_sub = Subst::extend(&empty, Lvl(3), Val::U); // 非空但不解 b
    let v = Val::VSub(Rc::new(Val::Rigid(b, List::new())), inner_sub);
    // 浅 occurs（val_mentions_lvl，unification.rs:2309 私有）对 VSub 只 push 内层，
    // 故对 Rigid(b) 查 x 为 false —— 此处用等价镜像确认口径，真正的被测函数是
    // 下面的 mentions_any_solved / occurs_transitive。
    fn shallow_mentions(v: &Val, x: Lvl) -> bool {
        fn go(v: &Val, x: Lvl) -> bool {
            match v {
                Val::Rigid(y, sp) => *y == x || sp.iter().any(|(u, _)| go(u, x)),
                Val::Flex(_, sp) | Val::Decl(_, sp) | Val::Prim(_, sp) => {
                    sp.iter().any(|(u, _)| go(u, x))
                }
                Val::Obj(o, _, sp) => go(o, x) || sp.iter().any(|(u, _)| go(u, x)),
                Val::VSub(inner, _) => go(inner, x),
                Val::Sum(_, params, _) => params
                    .iter()
                    .any(|(_, v, t, _)| go(v, x) || go(t, x)),
                Val::SumCase { typ, datas, .. } => {
                    go(typ, x) || datas.iter().any(|(_, v, _)| go(v, x))
                }
                Val::Match(s, env, _, pending) => {
                    go(s, x)
                        || env.iter().any(|v| go(v, x))
                        || pending.iter().any(|(u, _)| go(u, x))
                }
                _ => false,
            }
        }
        go(v, x)
    }
    let shallow = shallow_mentions(&v, x);
    let mentions = outer_acc.mentions_any_solved(&v);
    let transitive = outer_acc.occurs_transitive(&v, x);
    println!(
        "P3c VSub-nested occurs: shallow={shallow} mentions_any_solved={mentions} occurs_transitive={transitive} (期望 true 才算堵住环)"
    );
    assert!(!shallow && mentions && !transitive, "VSub 嵌套盲区应可复现");
}

// ───────────────────────── P4：fuel 边界的静默精化丢弃 ─────────────────────────
#[test]
fn p4_fuel_boundary_silently_drops_refinement() {
    let budget: u32 = std::env::var("TYPORT_UNIFY_FUEL")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(4096);
    let infer = Infer::new();
    let decls = Default::default();
    let x = Lvl(0);
    let y = Lvl(1);
    let empty = Rc::new(Subst::default());
    // σ2 = {y := U}；σ1 = {x := VSub(Rigid(y), σ2)}
    let s2 = Subst::extend(&empty, y, Val::U);
    let s1 = Subst::extend(&empty, x, Val::VSub(Rc::new(Val::Rigid(y, List::new())), s2));
    let out = infer.force(&decls, Val::VSub(Rc::new(Val::Rigid(x, List::new())), s1));
    println!("P4 budget={budget} force(VSub(x, {{x:=VSub(y,{{y:=U}})}})) = {out:?}");
    if budget <= 1 {
        // frcs 读点 burn 失败 ⇒ 返回裸 Rigid(y)，**静默**丢弃 y:=U
        assert!(matches!(out, Val::Rigid(l, _) if l == y), "fuel=1 时应静默降级为裸 rigid");
        println!("P4 RESULT: LOSSY DROP OBSERVED (no diagnostic flag readable)");
    } else {
        assert!(matches!(out, Val::U), "预算充足时应展开到 U");
        println!("P4 RESULT: refinement applied (U)");
    }
}

// ───────────────────────── P5：2026-12-05 修复回归 ─────────────────────────
#[test]
fn p5_fix_regressions() {
    let hdr = r#"
enum Nat {
    zero
    succ(n: Nat)
}

def f1(x: Nat): Nat =
    match x {
        case zero => zero
        case succ(n) => succ (f1 n)
    }

def f2(x: Nat): Nat =
    match x {
        case succ(n) => succ (f2 n)
        case zero => zero
    }

enum Tag(n: Nat) {
    c1[m: Nat] -> Tag (f1 m)
    c2[m: Nat] -> Tag (f2 m)
}
"#;
    show(
        "P5a arm-order missing c1 (must be 缺少构造子)",
        &format!("{hdr}\ndef bad(x: Nat, t: Tag (f2 x)): Nat =\n    match t {{\n        case c2 => zero\n    }}\n"),
    );
    show(
        "P5b arm-order full (must NOT be 分支不可达)",
        &format!("{hdr}\ndef ok(x: Nat, t: Tag (f2 x)): Nat =\n    match t {{\n        case c1 => zero\n        case c2 => zero\n    }}\n"),
    );
    // α-等价：两个 def 只差 binder 源名；快路径 alpha_eq 后应判等。
    let alpha = r#"
enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def fa(k: Nat): Nat =
    match k {
        case xx => xx
    }

def fb(k: Nat): Nat =
    match k {
        case yy => yy
    }
"#;
    show(
        "P5c binder-name alpha (must be OK)",
        &format!("{alpha}\ndef eqb(k: Nat): Eq[Nat] (fa k) (fb k) = refl (fa k)\n"),
    );
    // Any vs Bind：alpha_eq 从严 → 应拒绝（不是 Absurd，但普通转换只报 can't unify）
    let anybind = r#"
enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def fc(k: Nat): Nat =
    match k {
        case _ => zero
    }

def fd(k: Nat): Nat =
    match k {
        case z => zero
    }
"#;
    show(
        "P5d Any-vs-Bind (must be rejected per README §7.1)",
        &format!("{anybind}\ndef eqc(k: Nat): Eq[Nat] (fc k) (fd k) = refl (fc k)\n"),
    );
}
// ───────────────────────── P6：Obj 投影自相等 / 其它缺臂 ─────────────────────────
#[test]
fn p6_obj_projection_self_equality() {
    let hdr = r#"
enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}
"#;
    show(
        "P6a projection value",
        &format!("{hdr}\ndef get[A](n: Nat, t: Vec[A] n): Nat = t.len\n"),
    );
    show(
        "P6b projection self-equality t.len == t.len",
        &format!(
            "{hdr}\ndef eqv[A](n: Nat, t: Vec[A] n): Eq[Nat] t.len t.len = refl (t.len)\n"
        ),
    );
    // 对照：同一个中性变量自相等（Rigid vs Rigid 同名）
    show(
        "P6c neutral var self-equality n == n",
        &format!("{hdr}\ndef eqn(n: Nat): Eq[Nat] n n = refl n\n"),
    );
    // SumCase 跨 enum 同名构造子：E1.c 与 E2.c 不得判等
    let cross = r#"
enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

enum E1 {
    c
}

enum E2 {
    c
}
"#;
    show(
        "P6d cross-enum same-ctor (must be rejected)",
        &format!("{cross}\ndef eqc: Eq[U] E1 E2 = refl\n"),
    );
}
```

## 附录 B：运行命令与关键输出

工具链：cargo 1.98.1，Windows，debug 构建。

### B.0 基线

```text
> cargo test --lib L07_sum_type
running 74 tests
test result: ok. 74 passed; 0 failed; 0 ignored; 0 measured; 1219 filtered out; finished in 1.36s
```

### B.1 探针全量（默认 fuel=4096，--test-threads=1）

```text
> cargo test --test review_unify_probe -- --test-threads=1 --nocapture
test p1_case_tree_composition ... P1a eta-base  idm k == k: OK out=[]
P1b eta-twice idm (idm k) == idm k: ERR can't unify Eq[[Nat], (match (match k { case y => y }) { case y => y }), (match k { case y => y })] == Eq[[Nat], (match (match k { case y => y }) { case y => y }), (match (match k { case y => y }) { case y => y })]
P1c flat      idm (idm k) == idm (idm k): OK out=[]
P2a env-swapped: ERR can't unify Eq[[Nat], (match (match y { case zero => zero; case succ(n) => zero }) { case zero => x; case succ(n) => zero }), (match y { case zero => y; case succ(n) => y })] == Eq[[Nat], (match (match y { ... }) { case zero => x; case succ(n) => zero }), (match (match y { ... }) { case zero => x; case succ(n) => zero })]
P2b env-same-order: ERR can't unify Eq[[Nat], (match (match x { ... }) { case zero => x; case succ(n) => zero }), (match y { case zero => y; case succ(n) => y })] == Eq[[Nat], (match (match x { ... }) { case zero => x; case succ(n) => zero }), (match (match x { ... }) { case zero => x; case succ(n) => zero })]
P2c concrete values s1 / s2: OK out=[Nat::succ(Nat::zero) / Nat::zero]
test p3_subst_invariants ... P3a extend right-bias: newest wins = LiteralType (ok)
P3b compose(outer{b:=U}, inner{a:=b}) force(a) = U
P3c VSub-nested occurs: shallow=false mentions_any_solved=true occurs_transitive=false (期望 true 才算堵住环)
test p4_fuel_boundary_silently_drops_refinement ... P4 budget=4096 force(VSub(x, {x:=VSub(y,{y:=U})})) = U
P4 RESULT: refinement applied (U)
test p5_fix_regressions ... P5a arm-order missing c1 (must be 缺少构造子): ERR match 不完整：缺少构造子 c1
P5b arm-order full (must NOT be 分支不可达): ERR 无法判定：模式 c1 的索引方程无法判定（卡住的相等性，或无法解出替换/rename）
P5c binder-name alpha (must be OK): OK out=[]
P5d Any-vs-Bind (must be rejected per README §7.1): ERR can't unify Eq[[Nat], (match k { case _ => zero }), (match k { case z => zero })] == Eq[[Nat], (match k { case _ => zero }), (match k { case _ => zero })]
test p6_obj_projection_self_equality ... P6a projection value: OK out=[]
P6b projection self-equality t.len == t.len: ERR can't unify Eq[[Nat], t.len, t.len] == Eq[[Nat], t.len, t.len]
P6c neutral var self-equality n == n: OK out=[]
P6d cross-enum same-ctor (must be rejected): ERR can't unify Eq[[U], E1, E2] == (a: ?2) → Eq[[?2], a, a]
test result: ok. 79 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.66s
```

> 注：79 = 探针 6 个 + 被 `#[path]` 引入的 L07 模块自带 `#[cfg(test)]` 单测（集成测试里 cfg(test) 同样打开）。
> 输出里 P2a/P2b 的长行做了缩写，全文见命令重跑。

### B.2 fuel 边界实验（同一测试，改环境变量，--exact 只跑该测试避免污染 L07 自带单测）

```text
> $env:TYPORT_UNIFY_FUEL='1'; cargo test --test review_unify_probe -- --exact p4_fuel_boundary_silently_drops_refinement --nocapture
P4 budget=1 force(VSub(x, {x:=VSub(y,{y:=U})})) = Rigid(Lvl(1), [])
P4 RESULT: LOSSY DROP OBSERVED (no diagnostic flag readable)
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 77 filtered out; finished in 0.00s

> $env:TYPORT_UNIFY_FUEL='8'; cargo test --test review_unify_probe -- --exact p4_fuel_boundary_silently_drops_refinement --nocapture
P4 budget=8 force(VSub(x, {x:=VSub(y,{y:=U})})) = U
P4 RESULT: refinement applied (U)
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 77 filtered out; finished in 0.00s
```

### B.3 探针里没能做到的事（与 §4 对应）

1. `unify` 本体的直接驱动需要 `Cxt`（私有 `use` 再导出，无法命名/构造）；因此 F1 的 unify 侧、F2/F3 的组合臂内部状态、F9/F10 的可达性都是 [推导]/[读码]。
2. `MetaVar` 字段私有、`Infer::new_meta` 私有 ⇒ flex-flex kind（R9）无法从外部实测。
3. `mod struct_eq` 私有 ⇒ EQ_BUDGET/VSub-异-Rc 的单元断言无法从外部写；结论来自逐行读码 + 快路径行为。
4. `lossy_readback` 字段私有、无 getter ⇒ 只能间接观测「精化是否被丢」（B.2），不能直接读位。
