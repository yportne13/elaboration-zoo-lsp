# L07 依赖模式匹配设计：推理规则、证明义务与正确性判定

> 任务 T1（theory）。对象：`src/L07_sum_type`，HEAD `06f3ac29`。行号以当前 HEAD 为准。
> 证据等级：【推导】= 由规则/定义推出；【读码】= 文件:行 逐点对照；【实测】= 真跑过（附录 A）；
> 【未证】= 只有假设或机制链，未构造出反例/未跑过——**不得**读成结论。
> 本文不改任何 `src/**`；唯一临时文件 `tests/review_theory_probe.rs` 已删除（源码留附录 A）。

## 0. 结论摘要（10 行）

1. **规则系统是自洽的**：L07 的依赖模式匹配可以写成 §2 的 9 条规则（特化方程 / 可解 rigid / 结构注入 / η / flex / 卡住 match / 宽松臂 / 无臂兜底 / 读点 force + 覆盖探测）；与 Cockx–Abel/Norell 的 6 处偏离各有动机与代价（§2.4）。
2. **语义健全：总体成立，但依赖 3 条工程前提**：P0「`Absurd` 只由结构冲突或 occurs 产生」（默认档纪律）、P1「σ 不逃出臂」、P2「所有结构消费者都 force」。三条都不是类型保证：P0 已被 2026-12-05 的 bug 破过一次（新增失败臂漏 `note` 即落回 `Absurd`），P1 在元变量通道上只有作用域检查。
3. **T1 弱成立**：`Succ` ⇒ σ 是「**覆盖型合一子**」（covering unifier），**不是**方程组的解——fuel 降级后可重解同一变量、静默丢弃先前方程（F9）；`Absurd` ⇒ 结构不可解在 P0 下成立，但判定**不完备**。
4. **T2 成立（有边界）**：`subst_cxt` 只包 env + 名字表类型、不缩 `lvl` 是**对的且必须**；`locals` 不包 ⇒ 元变量类型是 σ-盲（代价落在 `prune_ty`/`lams`，不在检查判定）；期望类型 quote→eval 重锚在「quote 无损」时语义中性（它只损失不可恢复的 `lvl2ix` 饱和与跨阶段的 fuel 耗尽）；**它的实际作用目前只有设计稿给的那条理由（给 `struct_eq` 统一 env 布局），我没有独立证据表明它还"修好"了别的东西**（F13 的 B/H 用例都能用"解值是裸的"解释，见 F12）。
5. **T3 覆盖：Absurd 方向成立 + 反方向保守不完备**。探测/臂内不同步确实存在，但所有已读到的分歧都偏向「探测更保守」：scratch 层级落在探测上下文**之外**，只可能让 `solve/rename` 越界 ⇒ `Undecided`（⇒ 按可达），不可能凭空造 `Absurd`（F3）。
6. **T4：快路径/慢路径/严格 η/pending 可靠；「规范形判等」是唯一把读回当证明的规则，其护栏不完整**（`frcs` 的 fuel 降级点未置 `lossy_readback`、`lvl2ix` 饱和未置位）⇒ S1 候选【未证】（F4、F11）。`mul_succ_left` 缺口属**完备性**（分配律），不是健全性。
7. **T5 成立（良型 + fuel 前提）**：frcs 与替换语义可交换；compose 方向在键域不相交时与"内层先应用"一致，两处例外（不可应用守卫丢解，只有 ill-typed 可达）。**但 case-tree 组合（值层重写）有两个独立缺陷**：操作数取错（与对方 **scrutinee** 而非整个 Match 比较 ⇒ 必然 Undecided ⇒ **完备性回归**，empirical 变异实验已确认）；而把操作数"修对"后，前置检查只有长度 ⇒ **立刻变成真 S1**（F16）。正确前提 = C0 操作数是整个对方 Match + C1 逐槽 env 相等 + C2 外层 pending 为空/等值 + C3 移位正确。
8. **真实缺陷候选（无已证实 S1）**：①unify 侧 case-tree 组合（**默认启用**）操作数错 + 前提不足（F16，当前是完备性回归，"修对操作数"会变 S1）；②臂内产生的元变量解跨臂不回滚，σ-归约后的闭值躲过 rename 的作用域检查（F17）；③`lossy_readback` 覆盖不全（F11）；④`head_ty_quote` 缓存键只取 `cases` 的 Rc 地址且不持有该 Rc（F18）。全部标【未证】升级。
9. **S2/S3/S4 的确定项**：`project` 不 force 被 σ 包裹的 `SumCase.typ`（机制成立，但**实测反证了可达性** ⇒ 降为 S3/【未证】，见 F12）；`Any`/`Bind` 与臂序不同不判等、`EQ_BUDGET`/`MATCH_CMP_BUDGET` 预算失败（S2）；force 侧分配律默认关闭而 unify 侧启用（S3 不一致）；README §7.1「6 个降级点」与实现（8 处 + 缺 1 处）不符、§7.4 的描述方向与实际风险相反（S4）。
10. **整体判定**：在 **with-K + 教学检查器 + 64 次预算**的前提下，**骨架（特化方程 + 显式替换 + 读点 force + 三档诊断）是构造上正确的**，旧实现那一族槽位错位 bug 确实按构造消失；**判定是保守不完备的**；**诊断诚实性有默认档这一个结构性缺口**；**文档大体诚实、三处口径需修正**。产品化按 §5.D 的 4 条最小补丁处理。

## 1. 推导范围与方法

### 1.1 我读/推导了什么

| 类别 | 材料 | 用途 |
|---|---|---|
| 规则来源 | `src/L07_sum_type/README.md` §1 §4 §5 §7；`docs/l07-dpm-refactor-design.md`（§9 实现口径修正） | 规则的正向陈述 |
| 对照事实 | `docs/compare-l07-vs-dpm/02-pattern-unify.md`、`FINAL.md` §4.1–4.3、`docs/l07-stuck-match-case-tree-composition.md`、`docs/case-tree-normalization-design.md` | 偏离与未完成部分 |
| 代码 | `unification.rs`（`SpecSolve`/9 类臂/`Match×Match`/`unify_no_arm`）、`pattern_match.rs`（`compile`/`walk_con`/`unify_indices`/`probe_accessible`）、`mod.rs`（`Subst`/`force`/`frcs`/`quote`/`v_app`/`val_mentions_lvl`/`compose_case_trees`）、`cxt.rs`（`subst_cxt`/`bind_slots`）、`struct_eq.rs` | 规则落点与**没查的前提** |

### 1.2 我没做什么（诚实边界）

- **不跑套件**；不构造完整的 `False` 程序（§7 列出可构造路径与缺口）。
- 只跑 1 个临时探针（附录 A），把三个"我自己的推断"升级为【实测】：精化值的索引投影、occurs 的索引序敏感性、两跳环。探针 crate 因 `#[path]` 引入 `mod.rs`，**顺带跑了整章 lib 测试 75 passed / 0 failed（= 74 基线 + 本探针 1）**——这是对 Lead 基线计数的一次独立复现（不是在完整 `--lib` 口径下，但同一批测试）。
- **不**评价性能孪生 parity、**不**评价 L08–L12 外传（T5 任务）。本文只回答"设计本身对不对"。

### 1.3 判定口径

四档分开陈述：**语义健全**（不产生不成立的定理/不该接受的程序）≠ **判定精确**（该接受就接受）≠ **诊断诚实**（判不出不伪装成矛盾）≠ **文档诚实**。每条结论标 S1（健全性）/S2（判定或性能）/S3（工程）/S4（文档）。

## 2. A. 规则系统

### 2.1 三个语义层

1. **规范层**（本节的规则）：依赖类型双向检查 + 特化合一，值域 v，替换 σ。
2. **实现层**（NbE）：`Val` 枚举 + `Subst` 持久化单链 + `force` 读点。
3. **可诊断层**：`UnifyKind = Absurd | Undecided | Fuel`（`mod.rs:816-823`），覆盖义务只把它当"矛盾/非矛盾"二分（`pattern_match.rs:450, 455`）。

三层桥接只有一个函数：`force`（`mod.rs:1158`）。**设计的一切正确性都压在"force 是 σ 的唯一读入口、且所有结构消费者都经过它"这一条上**（F2 的前提 P2）。

### 2.2 判断（这套规则的状态）

```
值      v ::= Rigid(l, sp) | Flex(m, sp) | Decl(n, sp) | Obj(v, f, sp) | Lam | Pi
            | U | LiteralType | LiteralIntro(s)
            | Sum(n, p̄, ctors)              -- 类型（和类型头）
            | SumCase { typ, c, d̄ }         -- 构造子值（注入性的载体）
            | Match(s, env, cases, pending) -- 卡住的一等中性值
            | VSub(v, σ)                    -- 值在替换之下

上下文  Γ = (lvl, env, locals, decl, pruning)          -- mod.rs:930-960 / cxt.rs:148
替换    σ : Lvl ⇀ Val        （持久化单链，链头 = 最新；mod.rs:541-553）
可解集  S ⊆ {lvl}            （bare rigid 层级；pattern_match.rs:58,179）
判断    Γ ⊢ t ⇐ A      Γ ⊢ t ⇒ A                       -- elaboration.rs 的 check/infer
        Γ ; S ; σ ⊢ v ≐ u ⇝ σ' | ⊥ | ?                 -- 特化方程（unification.rs:894）
        Γ ⊢ (A, c, p) ⇝ (σ, Δ, ok | absurd | ?)        -- 单臂特化（pattern_match.rs:543）
语境施加 Γ|σ := subst_cxt(Γ, σ)                        -- cxt.rs:456（只包 env + 名字表，lvl 不动）
```

**关键设计选择**：σ 不是"改写上下文"，而是"随值携带"——`Subst::extend` O(1) cons，`wrap_sub` 把 σ 包在值外面（`mod.rs:708-716, 762-768`），读点 force 推开（`frcs`，`mod.rs:1345`）。

### 2.3 特化规则（核心）

对 scrutinee 类型 `D p̄ ī` 上匹配构造子 `c : ΠΔ. D ū`，一臂的处理是：

```
(S-Head)   Γ₀ = Γ, x_h : D p̄ ī 占一槽（fresh rigid；pattern_match.rs:606-629）
(S-Bind)   剥 Δ：每个绑定器一个槽 + 一个 fresh rigid；枚举隐式参数用 p̄ 的实参实例化（不产生槽）
           （pattern_match.rs:642-757；bind_count ≡ 运行时 prepend 次数 ≡ 这里绑的槽数）
(S-Eq)     对 k = 1..|p̄|：σ_k = (Γ_k ; S_k ; σ_{k-1} ⊢ ū_k ≐ ī_k)
           —— 头部一侧在前（pattern_match.rs:485），即"头部变量 := 构造子侧值"
(S-Refine) 若 head_val 在本子句内未精化（bare rigid、x < lvl、x ∈ S、x ∉ dom σ）：
           σ' = (x ↦ wrap_σ(SumCase{typ = D p̄ ī, c, d̄}))·σ      （pattern_match.rs:797-815）
(S-Body)   Γ|σ' ⊢ body ⇐ reanchor(wrap_σ(T))                  （pattern_match.rs:251-277）
(S-Roll)   臂边界：σ ← 快照（Rc 指针赋值）、S ← 快照；meta 解不回滚（pattern_match.rs:312-320）
```

三个判定出口（`pattern_match.rs:766-795`）：`σ'` 存在 ⇒ `Matched`（可达，体在 Γ|σ' 下检查）；`⊥` ⇒ `Unreachable`（不计覆盖义务）；`?` ⇒ `Undecided`（**按可达**，但仍报错）。

覆盖规则（`probe_accessible`，`pattern_match.rs:381-459`）：

```
Cover(c)  = 可达(c) ⇒ 必须被某个臂的 PatternDetail 覆盖（covers / cover_at）
可达(c)   = 方程组的失败 ≠ Absurd     -- Msg / Undecided / Fuel 一律算可达
```

最后一行是覆盖健全性的枢纽：**`Absurd` ⇒ 不可达**必须成立，否则缺失的覆盖义务被静默放过（运行时留下卡住的 match）。

### 2.4 与 Cockx–Abel / Norell 标准算法的 6 处偏离

| # | 偏离 | 为什么需要 | 代价 | 锚点 |
|---|---|---|---|---|
| D1 | **逐方程顺序求解**（左到右、头部在前），解就地累积进 `spec.acc`；不是"一次 MGU + 剩余方程置于解之下"的返回式 | 合一器是 elaboration-zoo 的 `&` 可变递归，改返回值要动每个递归臂；`acc` 穿参 + 入口 `wrap_sub(acc, 方程)` 是 dpm-nbe `subst ɑ vs` 的惰性等价物 | 方向只由调用侧参数顺序约定；失败时 `spec.acc` 已有半解并被 `walk_con` 取回（`pattern_match.rs:786`），只靠臂边界兜底；同一变量第二次被解会**覆盖**第一次（F9） | `unification.rs:928-937`；`pattern_match.rs:467-508, 780-786` |
| D2 | **头部精化无条件**，而且**不是方程**——它是"被匹配值就是 x"这一值层事实 | `W (n => succ zero)`、`add a zero` 这类头部索引给不出方程对，只有 `x := c` 能让返回类型归约 | 引入了一条**无方程依据**的解；浅 occurs 失败时**跳过**（`pattern_match.rs:810-813`）⇒ 静默丢精化 | `pattern_match.rs:797-815` |
| D3 | **σ 只在读点 force**（显式替换 + 条件包裹） | 解前构建、解后消费的值到处都是（捕获 env、meta 解、闭包）；改写上下文会让它们全体过期（旧实现的 bug 族） | **可见性边界**：decl 表条目与"解前已存在的 meta 解"不在扫描范围（README §1.3，回归钉 `visibility_boundary_decl_value_is_not_refined`） | `mod.rs:565-620, 762-768` |
| D4 | **槽位只包裹不物化**（spine / Sum / SumCase 槽 `wrap_sub`） | `invert`/`prune_vflex` 要求槽位仍是 bare rigid 才可逆；物化会破坏 solve | 所有**结构消费者必须自己 force**；不 force 的（`project`、`struct_eq`）在 `VSub` 面前卡住或保守失败（F12） | `mod.rs:1393-1449`；`force_arg` `mod.rs:1137-1151` |
| D5 | **期望类型重锚**（quote → eval 到臂上下文） | 让期望里的卡住 match 与 meta 解物化副本有同样的 env 布局，`struct_eq::val_eq` 结构快路径才能命中 | 依赖 quote 的无损性；重锚点**没有** `lossy_readback` 护栏（F2/F11） | `pattern_match.rs:259-274` |
| D6 | **卡住 match 是一等值**（含捕获 env + pending） | 依赖消去必须能对中性 scrutinee 卡住并参与类型/合一 | 判等变成"两张 case 树的语义等价"，一般不可判定 ⇒ 结构快路径 + `MATCH_CMP_BUDGET=64`；分配律不完整（`mul_succ_left`） | `mod.rs:520, 1208-1262`；`unification.rs:1140-1322` |

> 六处偏离里**只有 D1/D2 改变"接受集"的语义内容**（D1 丢约束、D2 加解），D3–D6 是表示与判定策略。这是后面所有 S1/S2 判断的分界线。

### 2.5 证明义务清单（谁在维持）

| 编号 | 义务 | 当前由什么维持 | 破了会怎样 |
|---|---|---|---|
| O1 | `Absurd` 只由"确定无解"产生；其余失败必须 `note_unify_kind` | 逐臂人工 discipline（§3 开头枚举了当前 HEAD 全部 `Err` 点） | 覆盖义务被静默丢弃 ⇒ 运行时卡住 match（S1）。2026-12-05 的 `Tag (f2 x)` bug 即此 |
| O2 | `bind_count(p)` ≡ 运行时 `eval_aux` prepend 次数 ≡ 编译期 `walk_con` 绑定次数 | 编码纪律 + 单测 `bind_count_matches_bind_cxt_slots`（`tests.rs:76`） | 分支体 de Bruijn 读偏 / 组合移位整体偏 1 |
| O3 | 值层 `force` 后顶层不会 `VSub`；所有结构消费者 force | 代码纪律（`quote`/`rename`/`unify` 入口 force；`force_arg` 例外） | 卡住/误判；`project` 已是反例（F12） |
| O4 | σ 只在当前臂内有效，不逃逸（除经 meta） | 臂边界 Rc 回滚；meta **不回滚** | 跨臂污染（F17） |
| O5 | 重写/组合规则必须是等式保持 | 目前**无**检查：case-tree 组合只查长度（F16） | 把不等判等 |
| O6 | `quote` 无损（或"读回相同 ⇒ 定义相等"） | `lossy_readback` 局部护栏（不完整，F11） | 把读回相同当证明 |
| O7 | 可解集只含本子句可精化的槽，且不含瞬态层级 | `bind_slots`（解包 `VSub` 取 raw）+ 走查中 push；臂边界回滚（stale-solvable 钉） | 解掉不属于本子句的变量 |
| O8 | 头部精化的环守卫失败只跳过、不阻断 | `pattern_match.rs:810-813` | 静默丢精化（完备性），不会假冲突 |
| O9 | 覆盖判定的单调性：判 `Absurd` 后不能被"反解" | F3 的单调反驳论证 | 覆盖漏洞 |

## 3. B. 定理与判定（T1–T5）

先给"当前 HEAD 的全部 `Err` 出口"表，T1/T3 都要用它（这是 P0 的实证形式）：

| 出口 | 位置 | 是否显式 `note` | 语义 |
|---|---|---|---|
| unify 入口 fuel=0 | `unification.rs:906-917` | `Fuel` | 预算耗尽 |
| invert（spine 不可逆） | `unification.rs:124-129` | `Undecided` | 判不出 |
| prune_ty 形状不符 / prune_meta 已解 | `unification.rs:187-191, 218-223` | `Undecided` | 判不出 |
| prune_vflex（非线性 / NeedsPruning） | `unification.rs:258-262, 268-272, 298-303` | `Undecided` | 判不出 |
| rename：VSub 破不变式、occur、作用域越界 | `unification.rs:555-559, 566-572, 575-581` | `Undecided` | 判不出 |
| solve：meta 已解 | `unification.rs:713-718` | `Undecided` | 判不出 |
| **rigid 解臂：occurs（浅/传递）** | `unification.rs:980-982, 987-994, 1006-1008, 1009-1016` | **无** ⇒ `Absurd` | 有意的"结构不可解" |
| **SumCase 头名不同** | `unification.rs:1121-1125` | **无** ⇒ `Absurd` | 构造子身份 |
| Prim 异名 | `unification.rs:1082-1087` | `Undecided` | 判不出 |
| loose_string 非空 spine | `unification.rs:886-890` | `Undecided` | 判不出 |
| unify_sp 长度不齐 | `unification.rs:762-766` | `Undecided` | 判不出 |
| Match×Match：预算 / 分支数 / 模式 / pending / icit | `unification.rs:1258-1261, 1263-1272, 1276-1286, 1306-1312, 1313-1318` | `Undecided` | 判不出 |
| Match vs 其它（非 η） | `unification.rs:1329-1354` | `Undecided` | 判不出 |
| `unify_no_arm`：两侧皆规范头 | `unification.rs:1370-1376` | 双侧 canonical 时不 note ⇒ `Absurd` | 确定不等 |
| `unify_no_arm`：其余 | 同上 | `Undecided` | 判不出 |
| Pi icit 不齐 | 落 `unify_no_arm` | ⇒ `Absurd` | 只在 ill-typed 可达 |

**P0 的当前形态**：`Absurd` 只可能由 {canonical 形态冲突、构造子/类型头身份不同、occurs 命中、icit 不齐} 产生——都是"确定无解"的真见证。**但这个性质没有任何类型或断言维护**：`UnifyKind` 默认值是 `Absurd`（`mod.rs:1115`），任何新加的失败臂漏一次 `note_unify_kind` 就把"判不出"伪装成"矛盾"——README §7.1 的 `Tag (f2 x)` bug 正是这么来的。**这是本设计最大的结构性风险，而且它不是一个 bug，是默认值的选择。**

### F1 特化解正确性（T1）：`Succ ⇒ σ 是解` 为假，真命题是「覆盖型合一子」　[S1 候选/S2]【推导+读码】

**主张.** 把 T1 写成"unify 返回 Succ（acc 中的 σ）⇒ σ 是当前方程组的解且良类型、良作用域"**过强**，反例就在代码里（`Subst::extend` 不查重，`mod.rs:708-716`；fuel 降级重解见 F9）。可证明的是：

> **T1（弱形式）** 设一臂全部方程按顺序在 (S, σ₀) 上求解得 σ*。则
> (a) **良作用域**：dom σ* ⊆ S ⊆ {层级}，且 σ* 的值可提及任意层级——σ 是**层级索引**的映射而不是 de Bruijn 重命名，"捕获/越界"在 σ 上无从发生（这是新架构相对旧"改写 env 槽"的根本优势）；
> (b) **覆盖性**：对每个变量 x，σ*(x) 来自**某一条**记录过的方程；每个可达实例 ρ 满足全部方程 ⇒ ρ 满足那条方程 ⇒ ρ(x)=σ*(x)[ρ]。被覆盖掉的旧解不进入检查语境 = **丢掉一条假设** ⇒ 检查变严格，不会变松；
> (c) **⊥ 方向**：若返回 `Absurd`（且 P0 成立），则方程组无解（相对于 with-K 归纳类型语义）。

**证明草图.** (a) 平凡：σ 条目是 `(u32, Val)`，无重命名/移位；施加方式只有 `frcs` 的读点替换，而 `frcs` 的 Lam/Pi 臂只包 env 不换索引（`mod.rs:1402-1408`）⇒ "解的 λ 深度与使用现场错开"这类旧 bug 在表示层不可表达。(b) 逐方程归纳：每次 `s.acc = Subst::extend(&s.acc, x, v)`（`unification.rs:996, 1018`）把最新值放链头，`lookup_hit` 沿链首个命中（`mod.rs:565-578`）⇒ 生效的永远是"最后一条关于 x 的方程"。若 x 只解一次（常态），(b) 退化为"σ 是方程组的解"；若解两次（只可能经 F9 的降级路径），生效的是后一条，前一条的解**不在** σ 里 ⇒ 也不进 `subst_cxt`/期望类型/体检查 ⇒ 体在"少一条假设"的语境里检查。(c) 对每条 `Absurd` 出口给见证：canonical 形态冲突由**构造子单射 + 不相交**给出；occurs 由"归纳类型的值有限 ⇒ 不存在 x = v(x)"给出（with-K 影响等式消去，不影响 occurs）；icit 不齐只在 ill-typed 可达。

**判定：弱成立。** (a)(c) 成立；(b) 成立但必须改写成覆盖型。README/设计稿里"σ 是方程组的解"要么加"逐变量最新解"限定，要么改成 (b)。

**建议.** 在 `Subst::extend` 处加一条 debug 断言/计数："重复键只允许出现在 fuel 降级路径"——把"覆盖"这个语义事实变成可观测事件，否则它只活在注释里。

### F2 替换引理（T2）：`subst_cxt` 只包 env/名字表足够；`lvl` 不缩是必须；`locals` 不包是代价　[成立/局部 S2]【推导+读码+实测】

**命题.** 若 Γ ⊢ t ⇐ A，则 Γ|σ ⊢ t ⇐ A|σ。

**实现如何兑现它（三点，缺一不可）.**

1. **env 槽包 `VSub`**（`cxt.rs:474`）：所有变量读取走 `env`（`eval` 的 `Tm::Var`，`mod.rs:1786`），读到 `VSub(v,σ)`；随后所有消费者 `force`（`unify` 入口 926-937、`quote` 1911-1913、`rename` 359、`eval_aux` 835、`force` 的 Obj/Match 臂）⇒ 精化"自动生效"。
2. **名字表条目类型也包**（`cxt.rs:461-472`）：只服务显示，不影响判定。
3. **`lvl` 一律不动**（`cxt.rs:475`）：`env.len() == lvl` 是 `Cxt::bind` 维持的不变式（`cxt.rs:406-413`），缩 lvl 就是缩 env ⇒ 那正是旧实现"de Bruijn 读偏"的来源。**所以"不缩 lvl"不是保守而是正确性要求**；dpm-nbe 的 `subst_ctx` 同样不缩。

**`locals` 不包（σ-盲）的确切后果.** `a_quote` 只被 `fresh_meta` 的 `close_ty` 消费（`mod.rs:1047-1051`；`cxt.rs:398-413` 里 `a: VTy` 参数甚至没被用到）。所以臂内新建 meta 的**类型**不含本臂精化。这不影响 σ 本身，影响两处：`prune_ty` 按 meta 类型的 Π 链剥掩码（形状不符 ⇒ `Undecided`，安全方向）；`lams` 按 meta 类型造 λ 链，`_ => unreachable!()`（`unification.rs:688`）——**源码可达的 panic 形状**。这正是 F18 回答 Lead 问题 (2) 的入口：**solve 不检查解对 meta 类型**，所以"类型错但解照写"成立；危险不在写解（解的作用域由 `rename` 保证），而在 `prune_ty`/`lams` 这两处**假定类型正确**的消费者。

**期望类型重锚 vs 直接 subst 的等价性.** 重锚 = `quote(force(wrap_sub(σ,T)))` → `eval` 到臂 env（`pattern_match.rs:259-274`）。语义上 `eval(quote(v))` 是 v 的**再求值**，不是等式变换；损失只有 quote 无法表达的东西：`Decl`/`Meta`/`Prim` 的未展开读回由 `eval` 重新查表/归约 ⇒ **可恢复**（这也是重锚比"读回当判等"安全得多的原因）；`lvl2ix` 越界饱和成 `Ix(0)`（`mod.rs:791-799`，release 静默）**不可恢复**；fuel 耗尽保持卡住（方向保守）。**实测 F13**：重锚顺带修好了被精化值的索引投影——设计稿 D10 没写出来的实际作用。

**判定：成立**（前提 P2；两处不可恢复损失只在越界/耗尽时发生）。

### F3 覆盖健全性（T3）：Absurd ⇒ 不可达成立；探测/臂内不同步**不可能**破坏它　[成立/不完备]【推导+读码】

**定理.** 头部和类型 `D p̄ ī`、构造子 c 返回 `D ū`。若 `probe_accessible(c) = false`（方程组判 `Absurd`），则不存在该类型的值以 c 为头构造子（P0 下）；因此"c 未被覆盖"不构成覆盖义务、也不会漏掉运行时可达情形。反方向：`Undecided`/`Fuel` 按可达 ⇒ 只会**过严**。

**证明草图（四条）.**

1. **"Absurd = 无解"**：F1(c)。
2. **探测是上近似**：`probe_accessible` 把构造子绑定器实例化成 **scratch 层级**（`pattern_match.rs:418-432`）且**不扩展 cxt**（只 `solvable.push`）。因此探测回答"存在某个值使方程组成立"——对 meta 也是存在式（探测内解 meta 后回滚：`meta_snapshot`/`meta_restore`，`pattern_match.rs:409, 457`）。
3. **同不同步无关**：题面担心的方向（探测说不可达、臂内可达 ⇒ 覆盖义务被丢 ⇒ S1）需要探测产生 `Absurd` 而臂内可解。三种差异逐一排除：
   - **scratch 层级**（`lvl.0 + scratch`，`426`）落在 `cxt.lvl` 之外，而探测传给 `unify` 的 `lvl` 是**入口**层级（`447`）。我枚举了全部用 `Lvl` 数值比较的点：`pattern_match.rs:804`（`x.0 < cxt.lvl.0`，头部精化，探测不走）、`cxt.rs:501`（`bind_slots` 槽位断言，探测不走）、`mod.rs:791-799`（`lvl2ix`，只显示）——**其余全是结构比较**。层级越界只会让 `rename`/`invert` 失败 ⇒ `Undecided`（`unification.rs:575-581`）⇒ 按可达。**故 scratch 只可能让探测更保守。**
   - **meta 快照**：探测的解全部回滚 ⇒ 对 meta 存在量化 ⇒ 上近似（只会多要覆盖）。
   - **σ 种子**：顶层探测用 `&self.sub`（臂循环之前，σ = ∅，`198`）；嵌套延迟探测用记账臂终态 σ（`332-348`）。两者问的都是"这个位置上有没有可达构造子"的正确版本；嵌套用臂 σ 是**必须的**（否则看不到 `Vec[A] (succ n)` 尾部 `nil` 不可达）。
4. **单调性**：一旦判 `Absurd`，后续臂的 meta 求解/σ 增长不会把它变回可达——`Absurd` 只来自结构冲突/occurs/构造子身份，与 meta 解无关；meta 求解只会让结构更确定。唯一"探测期间因 meta 求解才走到结构冲突"的情形（`?m:=zero` 后 `zero ≐ succ k`）恰是**正确**的无解证明（一阶合一的 forced step）。

**薄弱点.** (i) 第 4 条依赖"探测里的 Absurd 一定由 forced step 之后的结构冲突产生"；有人加一条启发式失败并落回默认 `Absurd` 就破（=P0）。(ii) `probe_accessible` 开头的 `None => return false`（`401-404`，decl 表缺 `Enum.case`）与 `Absurd` 共用同一个 `false` 出口——这一处是**危险方向**（缺登记 ⇒ 判不可达 ⇒ 静默丢覆盖义务），当前只在内部不变量破裂时可达，但值得 review。(iii) `Err(IndexUnify::Msg(_)) => true`（`455`）把"形状不合约"当可达，是安全方向。

**判定：成立**（P0 前提下）；不完备来自 `Undecided` 按可达（极端嵌套会误拒合法 match）。

### F4 卡住 match 判等（T4）：快/慢/η/pending 可靠，规范形判等弱成立，组合不成立　[S1 候选/S2]【推导+读码】

| 规则 | 内容 | 会不会把不等判等 | 判定 |
|---|---|---|---|
| R1 结构快路径 | `val_eq(s1,s2) && env_eq && cases 逐位 alpha_eq+tm_eq && pending 逐位 val_eq`（`1202-1210`） | **不会**。结构相等 + 同一 env ⇒ 同值；`VSub` 只在同 `Rc` 时短路（`struct_eq.rs:82-88`），异实例一律失败（保守）；`Tm::Var` 按索引比较在 env 相等时语义正确（`struct_eq.rs:226`） | 成立 |
| R2 逐分支重求值 | 逐臂在 `env + p.bind_count()` 个 fresh rigid 下重求值再 unify（`1276-1305`） | **不会**。case tree 的外延性：模式骨架相同 ⇒ 同一臂被选中；体在两个未知代表下相等 ⇒ 所有实例相等。`simpl_decl` 把 def 值换成中性 `Decl` 是**保守抽象**（同名同 def、只减少归约） | 成立 |
| R3 严格 η | `Match` vs 其它：每臂通配且体就是 scrutinee（`1337-1343`） | 不会（η 的极窄切片，其它一律 `Undecided`） | 成立 |
| R4 pending 比较 | 长度 + icit + 逐值（`1306-1320`） | 不会。**漏比 pending 曾是 S1**（`struct_eq.rs:199-205` 记录 2309e2a4 回归），两处现已补 | 成立 |
| R5 规范形判等 | `env` 长度不等时 quote 两侧再 `tm_eq`（`1241-1250`） | **会**（quote 有损即把读回相同当证明）；护栏只覆盖 `force` 的降级点（F11） | 弱成立（S1 候选【未证】） |
| R6 case-tree 组合 | 一侧 scrutinee 是 `Match` 时把外层臂表组合进内层（`1157-1200`） | **会**（前提只查长度），见 F16 | 不成立（作为等式规则） |

**只是不完备（该接受而不接受）.** 臂序不同的卡住 match（`alpha_eq` 逐位比较，`1277-1286`）；`Any` 与 `Bind` 不判等（`mod.rs:317-328` 的 `_ => false`）；`MATCH_CMP_BUDGET=64` 耗尽（`1258-1261`）；`EQ_BUDGET=20000` 耗尽（`struct_eq.rs:36, 76-78`）；`mul_succ_left` 所需的分配律/规范形缺失（`docs/case-tree-normalization-design.md`）。**注意：分配律的"规则缺失"是完备性，但"规则的实现前提不足"是健全性（F16）——两者必须分开陈述。**

### F5 force 一致性（T5）：frcs 与替换语义可交换，两处例外　[成立/局部 S1]【推导+读码】

**命题.** 对良型的 v：`force(VSub(v,σ)) = v[σ]`（fuel 足够时）。

**逐臂（`frcs`，`mod.rs:1345-1467`）.**

- **VSub 嵌套**：`compose(σ_outer, σ_inner)`（`1351-1354`）。代数上 `(v[σ_i])[σ_o] = v[σ_i∘σ_o]`，`θ(x) = σ_i(x)[σ_o]`。实现把 σ_o 放链头 ⇒ **(i)** x ∉ dom σ_o 时返回 σ_i(x) 并**条件包裹**整条 θ（`lookup_hit` `mod.rs:569-574`）⇒ 得到 σ_i(x)[θ]，正是 `σ_i(x)[σ_o]` 再按内层继续展开的结果 ✓；**(ii)** x ∈ dom σ_o ∩ dom σ_i 时返回 σ_o(x)，而代数值是 `σ_i(x)[σ_o]` —— **方向相反**。由于 σ 是"解累加器（最新覆盖最旧）"，取 σ_o 是**设计意图**（dpm-nbe 在无冲突时等价）；键冲突在层级纪元分离下不可达 ⇒ 这是"定义域分离前提下的等价"。**建议**：把 `compose` 的文档从"内层先应用"改成"内层条目的值被外层包裹；同键取外层（更新）"，否则读者按代数语义理解必错。
- **Rigid 读点**（真正的精化传播，`1364-1387`）：lookup 命中 ⇒ `force(解值)` 后按应用序 `v_app` 拼接、实参逐个 `wrap_sub` ⇒ `napp (lookupSub σ v) (frcS σ sp)` ✓（实参属于 v，要包 σ）；未命中 ⇒ 重建 spine（实参已包）✓。
- **Flex/Decl/Prim/Obj**：槽只包裹 + 交回 `force`（`1393-1400`）⇒ 头展开/归约仍发生 ✓。
- **Lam/Pi**：只包闭包 env、不重求值（`1402-1408`）✓；关键是 **β 的新实参来自外层、不该被 σ 包**——frcs 没包它，这是**正确**的（σ 作用于 v，不作用于"v 之后被应用到的东西"）。这条常被误读成 bug，值得写进文档。
- **Sum/SumCase**：槽只包（`1410-1449`）✓，代价见 F12。
- **Match**：scrutinee **推进**、env/pending 只包、交回 `force` 重选（`1453-1464` + `1208-1262`）；重选判据与 `eval_aux` 同（scrutinee 成 `SumCase` 才选）⇒ 与 `eval` 一致 ✓。

**两处例外（会破坏等式）.** (1) **fuel 耗尽**（`1367-1369`）：返回**裸 rigid**——有界降级的正确方向（只会判不出），但**没有置 `lossy_readback`**（F11）。(2) **不可应用守卫**（`1379-1381`）：解值带实参但头不可应用时返回 `Rigid(x, sp)`——**连 x 的解都丢掉**且实参不再被 σ 包；只有 ill-typed 可达，当前所有 `v_app` 调用点都有 `v_applicable`/λ 守卫 ⇒【未证】可达。

**判定：成立**（良型 + fuel 足够 + 键域分离）；两处例外 + `compose` 文档歧义。

## 4. C. 风险点的语义地位（F6–F20）

### F6 循环 σ（x:=a, a:=succ x）：空域分支的合法证据，**未证明可升级为 S1**　[S1 候选【未证】]【推导+读码】

**可以确定的.**
1. 单个 `Compiler` 的 σ 是**单链**（只经 `Subst::extend` 增长；`compose` 只在 `frcs` 里用，不进 Compiler 状态）⇒ `occurs_transitive(v,x)` 扫的 `self` 就是**全部** σ ⇒ 对"直链环"完备。
2. 三处守卫的实际强度：浅 occurs（`val_mentions_lvl`，`mod.rs:2309-2350`）挡单步环；传递 occurs（`mod.rs:640-692`）挡两跳环，但 (a) 只在 `acc.mentions_any_solved(v)` 为真时才跑（`unification.rs:987-994`）；(b) 遇 `VSub` 改用**内层** σ（`mod.rs:683-687`，R2 已文档化）；(c) 预算 2048 耗尽按"未出现"返回（`mod.rs:641-645`）。
3. 缺口 (b)/(c) 只能"漏检"，要真正成环还需要 **rhs 里出现一个 bare、且已被 σ 解出的层级**——而所有读点都 force（F5），所以 bare 已解层级只能来自 **`σ` 的可见性边界**：decl 表条目里的值不被 wrap（README §1.3，回归钉 `visibility_boundary_decl_value_is_not_refined` 证明这是**已知行为**）。我尝试了三条构造路径（顶层 def 值 / 卡住 match 的捕获 env / 嵌套 match 的 telescope），没有构造出一例；**这一条必须标【未证】而不是"不存在"**。

**判定条件（任一成立即升级 S1）.**

- (U1) 出现"rhs 含 bare 已解层级"的可达路径（最可能是 decl 表可见性边界、或未被 wrap 的顶层值/期望类型）；
- (U2) σ 逃出臂（**只有 F17 的 meta 通道**）；
- (U3) 环被外部观测（quote 判等 F11 / 打印 / 跨臂）。

**为什么"循环 σ 但 P1 成立"是安全的.** 循环 σ **不可满足** ⇒ 方程组无解 ⇒ 该分支在语义上**不可达** ⇒ 分支体检查是**空域**的（无运行时见证），因此它的"通过"不产生任何假定理；代价只是"把不可达当可达"（多要一条 body）+ 读点发散被 fuel 截断（有界）。这就是"C.1 的语义地位"的答案：**在 P1 下它是空域分支的合法证据；P1 破了才是真 unsoundness**。

**建议.** 把 (U1)(U2)(U3) 写成 review checklist；最值得先堵的是 U2（F17）。

### F7 occurs 的四个缺口：三个漏检、一个"可能接受坏程序"　[S2，局部 S1 候选]【推导+读码】

| 缺口 | 位置 | 会不会"接受本应拒绝" | 实际后果 |
|---|---|---|---|
| 传递性只在"解值提到已解层级"时才跑 | `unification.rs:987-994` | 不会（浅扫描已覆盖直接环） | 只是少一次扫描（性能） |
| `VSub` 嵌套盲区（外层 σ 不可见） | `mod.rs:683-687` | 理论上会，但需要 rhs 里出现 bare 已解层级（F6 的 U1） | 【未证】 |
| 预算 2048 耗尽 ⇒ 返回 false（"未出现"） | `mod.rs:641-645` | **会**（漏检后靠 fuel） | 需要 >2048 步的深解值链；后果 = 循环 σ（再按 F6 判） |
| 头部精化只有浅 occurs，失败**跳过不阻断** | `pattern_match.rs:810-813` | 不会 | 丢一条解（完备性） |

**判定：三个是"漏检/完备性"，第三个（预算）是唯一"可能接受"的方向，但它的后果仍要经 F6 的 U1/U2/U3 才能升级为 S1。** 另注：`val_mentions_lvl` 的 `VSub` 臂是"解包后继续扫"（`mod.rs:2326-2333`），因此在 VSub 情形它比 `occurs_transitive` **更保守**——这一点与 README §7.1 R2 的措辞方向一致，值得在文档里点明。

### F8 fuel：只能判不出，不会造假等式　[S2]【推导+读码】

- **force 耗尽 ⇒ 裸 rigid**（`mod.rs:1367-1369`）：等价于"把已解变量当未解"，只会让两侧**更不归约** ⇒ 判据更严 ⇒ 多判不等（`Undecided`），不会多判相等。唯一"同一值一侧归约一侧没归约 ⇒ 判不等"是完备性损失。
- **unify 耗尽 ⇒ Err + Fuel**（`unification.rs:906-917`）：在覆盖探测侧映射为"可达"（安全），在臂内映射为"无法判定"（拒绝）。**任何消费点都没有把 Err 当成功**（`pattern_match.rs:450, 792`；`unify_catch` 只用于报错）。
- **补充**：`probe_accessible` 每个 ctor 独立充值（`408`）而臂内方程与整个 match 共享池 ⇒ 两者起点不同；但 probe 判 `Absurd` 是结构性的（与 fuel 无关），而 probe 判可达/臂判不出只会**拒绝**程序 ⇒ 方向安全。README §7.2 已认这一点。
- **判定：fuel 只影响完备性与诊断，不是 S1。** 但注意 F11：fuel 降级会让 quote 有损（见下）。

### F9 Lead 问题 (1)：fuel 降级后的"重解"会不会把不可满足的方程组当可满足　[S2，方向安全]【推导+读码】

**机制确认.** unify 入口先 force 两侧；若 fuel 恰在 `frcs` 的 lookup 处耗尽，x 以 **bare `Rigid(x,[])`** 返回（`mod.rs:1367-1369`）。此时可解臂（`unification.rs:973-1020`）看到的是"未解的 bare rigid" ⇒ 再次 `Subst::extend(acc, x, v_new)` ⇒ 链头覆盖旧解（`mod.rs:708-716` 不查重，`lookup_hit` 取首个命中）。**机制成立，是事实。**

**判定：不会产生"实际不可满足被当可满足"的假定理。** 理由是 F1(b) 的三段论：

1. 覆盖 = **丢一条假设**。旧解不在 σ 里 ⇒ 不进 `subst_cxt`/期望类型/体检查 ⇒ 体在**更弱**的语境里检查。更强的实际语境（同时满足两条方程）下，弱语境可证的结论仍成立。
2. 分支仍被判**可达**（Succ）⇒ 覆盖义务保留 ⇒ 不会漏覆盖（F3 的方向）。
3. **可达实例 ρ 同时满足两条方程** ⇒ ρ 是生效解（后一条）的实例 ⇒ 体检查用的替换对 ρ 是"正确的更一般化"。反方向（可满足判成不可满足）不可能：fuel 只会产 `Fuel`/`Undecided`，不可能产 `Absurd`（F8）。

**残余风险（要写下来）：** 若旧解已被**另一条方程的解**引用（`y := f(x)` 先记录、x 后被覆盖），y 的值会随新解变化 ⇒ "y := f(v_new)" 而原方程要求 "y := f(v_old)"。这仍在"丢约束"方向（实际 ρ 同时满足 ⇒ 一致），但**前提是"σ 里每个条目都来自一条记录过的方程"**——头部精化是唯一例外（它不是方程）。头部精化的解是"值层事实"（scrutinee 的头值就是 x），与方程无关，因此不会与 ρ 冲突。**判定：S2（精度/诊断），不是 S1。**

**body 检查是否反过来影响可达分支/其它臂**：σ 不回写可达性（臂边界回滚），**唯一反向通道是 meta**（不回滚）⇒ 见 F17。这是 Lead 问题 (1) 后半段的真正答案：**风险不在"重解丢约束"，而在"臂内产生的 meta 解逃出臂"**。

**最小补丁.** 在 `Subst::extend` 处加 debug 断言/计数（"重复键只允许出现在 fuel 降级路径"），把这条路径变成可观测事件。

### F10 槽位只包裹不物化：为**可逆性（完备性）**，不是为健全性　[S2]【推导+读码】

- **动机**：`invert` 要倒推 meta 的参数（`unification.rs:104-133`），要求 spine 槽是 bare `Rigid`；若 frcs 把 σ 推进槽位，槽位物化成构造子值 ⇒ `?m x y := Bool` 无法解出 ⇒ 误报 can't unify（design doc §4 有复现 `Product[Bool][Bool]`）。**所以它是完备性要求，不遵守的后果是误拒（S2），不是假定理。**
- **代价（这才是健全性相关的一面）**：所有结构消费者必须自己 force。已发现一个不 force 的：`project`（F12）。`struct_eq` 的不 force 是安全的（`VSub` 只在同 `Rc` 时短路，否则 false，属保守）。
- **判定：作为设计纪律成立且必须保留；代价是"消费点纪律"这一条隐式契约。**

### F11 `lossy_readback` 覆盖不全　[S1 候选【未证】]【推导+读码】

**事实.** 置位点共 8 处（`mod.rs:1176,1180,1226,1249,1275,1297,1318,1330`），其中 `1249` 在默认关闭的 `L07_COMPOSE` 分支；README §7.1 说"6 个降级点"。**真正漏掉的两类**：

1. **`frcs` 的 fuel 返回**（`mod.rs:1367-1369`）：这是**降级点**（已解变量被当未解），但没置位。后果链：`Match×Match` 的规范形捷径（`unification.rs:1241-1250`）先清位 → `quote` 两侧 → 若 quote 期间 fuel 耗尽在 frcs 上，两侧可能读回成**同一个未展开项** ⇒ `tm_eq` 为真 ⇒ 返回 Ok ⇒ **把不等判等**。
2. **`lvl2ix` 越界饱和成 `Ix(0)`**（`mod.rs:791-799`，release 静默、debug 断言）：读回会把不同 rigid 压成同一个 `Var(0)`。它是**不可恢复**的损失（F2），且不在 `lossy_readback` 的语义里。

**可达性（三个条件同时满足）**：env 长度不等（捷径入口）∧ quote 内 fuel 耗尽/层级越界 ∧ 降级后两侧读回相同而语义不同。**我未构造出，标【未证】。**

**判定：S1 候选。【最小补丁】在 frcs 的 fuel 返回处与 `lvl2ix` 饱和处各 `self.lossy_readback.set(true)`（2 行）；更严格的做法：把 `lossy_readback` 从 `Cell<bool>` 改成 quotation 的局部返回标志（避免跨阶段残留）。**

### F12 `project` 不 force：机制成立，但**可达性被实测反证**（降级为【未证】）　[S3/【未证】]【推导+读码+实测（负结果）】

**机制.** `project`（`mod.rs:2354-2380`）对 `SumCase` 只接受 `typ: Val::Sum`。若 `SumCase` 的 `typ` 是 `VSub(Sum)`（`frcs` 的 Sum/SumCase 臂**无条件** `wrap_sub`，`mod.rs:1410-1449`），而 `force(SumCase)` 是恒等（`force` 的 `t => t` 兜底）⇒ `project` 看不到 `Sum` ⇒ 索引投影卡在 `Val::Obj`。**这一段是确定的（读码）。**

**但"什么时候 frcs 真的会跑"决定了它是否可观测（这是关键，我一开始判错了）.** `force(VSub(v,σ))` 只在**值真的被包裹过**时进入 frcs；而 `Subst::lookup_hit` 的**条件包裹**（`mod.rs:569-574`）在"解值浅结构不引用任何已解层级"时**原样返回裸值**。头部精化的解通常正是这种情形（`x ↦ SumCase{typ = head_sum, datas = 模式变量}` 里的模式变量**不是**被解层级）⇒ 读点拿到的是**裸** `SumCase`，`typ` 仍是 `Val::Sum` ⇒ **投影正常归约**。

**实测（附录 A 的 H 用例，负结果）**：我按"卡住"的预测构造了"投影出现在**嵌套 match 的 scrutinee 类型**里"的用例
`def deep(t: Vec[Nat] zero, v: Vec[Nat] (t.len)): Nat = match t { case nil => match v { case nil => zero } }`
——预测会报"无法判定"，**实际 OK（接受）**。原因就是上面那条：`nil` 臂的方程不产生任何解 ⇒ 头部精化存的是**裸** `SumCase` ⇒ `t.len` 直接投影到 `zero`。**⇒ 我的 S2 判定被自己的实测反证，降级为 S3/【未证】。**

**残余暴露（无法证实，故只列条件）**：只有当 `SumCase` 的 `typ`/`datas` **确实引用了被 σ 解出的层级**时，frcs 才会把它包成 `VSub`，投影才会卡住。这需要"构造子字段值本身被本臂方程解出"（例如嵌套 match 的解作用到外层构造子的字段上）。**我没有构造出，标【未证】。**

**判定：机制成立（读码），可观测性【未证】且已有一个负结果。** 仍建议做一处加固（成本 1 行、无副作用）：把 `project` 改成 `Infer` 的方法并在 `SumCase` 臂先 `force(typ)`（**不要**改 `force(SumCase)`，那会破坏 D4）。级别从 S2 降为 S3。

### F13 实测：精化值的索引投影与重锚的实际作用　[实测]

| 用例 | 源码要点 | 结果 | 解读 |
|---|---|---|---|
| A 控制组 | `def c: Nat = (cons zero nil).len` + `println c` | `OK "Nat::succ(Nat::zero)"` | 未精化路径的投影正常归约（= 1） |
| B 精化 + 期望类型 | `def b1(t: Vec[Nat] zero): Eq (t.len) zero = match t { case nil => refl zero }` | **OK**（接受） | `t.len` 可用。**但不能归因于重锚**：`nil` 臂没有方程解、解值里也没有被解层级 ⇒ 头部精化存的是**裸** `SumCase` ⇒ 投影本来就能归约（与 H 同一解释）。要区分"重锚修好"与"本来就好"，需要一个字段值被方程解出的用例——我没有构造出来【未证】 |
| C 精化 + 体内投影 | `def b2(t: Vec[Nat] zero): Nat = match t { case nil => t.len }` | OK | 体内投影不影响类型检查（列 Nat） |
| D occurs 序 1 | `def bad(m: Nat, e: Eq m (add m zero))` | ERR 分支不可达 | 与 02-pattern-unify §4-A 的推断**相反**：L07 侧**拒绝**（该推断已被 EXPERIMENTS 修正） |
| E occurs 序 2 | `Eq (add m zero) m` | ERR 分支不可达 | **两个索引顺序都被拒**——"只换顺序就反转判定"的说法在本例不成立（它针对的是 `Eq (succ x) x` 的单步环，不是卡住 match 索引） |
| F 两参数（无嵌套 match） | `def two(m,k,e: Eq m (succ k), f: Eq k m)` | OK | 只有一条方程，**不构成环**；该用例不说明问题（记录以免被误读） |
| G 嵌套两跳 | 外层 `Eq m (succ k)` 解 m:=succ k，内层 `Eq k m`：内层方程变成 `k ≐ succ k` | OK | **不构成两跳**：外层的 σ 经 `subst_cxt` 已把 m 读成 `succ k`，所以内层是**单步**环；而且内层 match 的 `k` 是**不同的模式变量**。要真正测传递 occurs 需要"先解 x:=a、再解 a:=succ x"的形状（见 README `test_occurs_check_transitive_chain`），我未能用源码构造出一例【未证】 |
| H 投影在嵌套 scrutinee 类型里 | `def deep(t: Vec[Nat] zero, v: Vec[Nat] (t.len)): Nat = match t { case nil => match v { case nil => zero } }` | **OK（接受）** | **F12 的预测被反证**：nil 臂的解为空 ⇒ 头部精化存裸 `SumCase` ⇒ `t.len` 正常投影 |
| I 对照（无投影） | 同上但 `v: Vec[Nat] zero` | OK | 对照组，排除"整个形状本来就不可写" |

> D/E 两条是我用探针独立复核 02-pattern-unify §4-A/§4-C 的【推断】；结论支持 EXPERIMENTS.md 的实测口径（**L07 拒绝**自指索引方程），而**不支持**文档里"换顺序就反转"的笼统表述——反转只出现在"直接单步环 vs 非直接"这个更强的差别上。
>
> **方法论上值得记一笔**：H 是我自己写下的"必然报错"预测，探针把它推翻了。F12 因此从 S2 降到 S3/【未证】。这正是"不许把没验证写成已证明"的反向应用——**预测也要跑**。

### F14 `SumCase` 只比 datas 的前提　[成立（前提三条）]【推导+读码】

可靠前提：(i) **构造子注入性**（同 enum 名 + 同 case_name + 字段全等 ⇒ 值相等）；(ii) **typ 是 datas 的函数**（同一构造子在给定 datas 下 typ 唯一——`ctor_datas` 收集**全部**绑定器含隐式，`pattern_match.rs:752`，所以 datas 不截断）；(iii) **外层 Sum 参数已合一**（索引等式在外层 Sum-Sum 的 zip 里）。

逐条核对结论：三条都成立（在当前语言里 typ 的每个参数要么是 datas 的函数、要么是 enum 声明常量）。**但有两个"未检查的不变量"**：`Sum` 与 `SumCase` 的 zip 都**不查长度**（`unification.rs:1090, 1126`），仅靠"同名 enum 的参数个数由声明固定 / 构造子 arity 固定"。若将来出现"同 enum 名不同 arity 的 Sum 值"（例如手写 value 的测试/新特性），zip 截断会**静默判等**。判定：成立；建议加 debug 长度断言（3 行）。

### F15 `loose_string`（String ↔ 未登记名 Decl）　[S3]【推导+读码】

- **语义依据**：`string_to_global_type` 对未知名返回"以该名字为头的卡住 `Decl`""（L06 动态类型的逃逸舱口，README §6 三轮修复行）。所以"String 与未登记名相等"是 L06 语义的直接投影。
- **当前可达性**：放行条件 = **decl 表未登记 + spine 为空**（`unification.rs:881-891`）；已登记名按登记类型把关。程序里要出现"未登记的全局名"只能经 `st2g` 动态构造 ⇒ 从源码路径看**不可达**（名字解析阶段就会失败）。
- **未来风险**：若 L06/L13 允许"运行期未知名"（文件/mutable global 的字符串键），这条放行会把 String 与任意未知名判等。**判定：S3；建议加 debug 断言"未登记名只可能来自 st2g"。**

### F16 Lead 问题 (3)：case-tree 组合——**操作数错 + 前提不足**（当前是完备性回归；修法不当会变成真 S1）　[S1 候选（条件成立）/ S2（当前形态）]【推导+读码+交叉验证】

**规则位置.** `unification.rs:1157-1200`（unify 侧，**默认启用**）与 `mod.rs:1239-1260`（force 侧，**默认关闭**，`L07_COMPOSE`）。

**两个独立缺陷，必须分开陈述.**

**缺陷 1（操作数错；这就是当前实际生效的形态）**：组合分支把重写后的 `Match` 与**对方 Match 的 scrutinee** 比较，而不是与对方**整个 Match**：`unify(rewritten, (**s2).clone())`（`1191-1195`）。因为 `rewritten` 是 `Val::Match` 而对方操作数不是 `Match`，这条递归**必然**落到 `Match vs 其它` 的严格 η 臂（`unification.rs:1326-1355`）；而组合后的臂体是 `Tm::Match(...)` 不是 `Var(0)` ⇒ **一定 `Undecided`**。所以这条例**当前根本不可能判等**，它唯一的效果是把本来会走快路径/慢路径的目标**提前打成 `Undecided`** —— 这是**完备性回归**（Lead 的交叉验证与 empirical 的变异实验确认；我这边读码独立复核一致）。⇒ 作为"判等规则"它现在是**死代码/负资产**，不构成 S1。

**缺陷 2（前提不足；一旦把操作数"修对"就立刻变成真 S1）**：若按显然的本意改成与对方整个 `Match` 比较，则前置检查只有**长度**（`1164`、`1173-1178`）。Lead 的反例 `g b x` vs `h b (succ x)`（env `[x,b]` vs `[succ x,b]`，**同长不同内容**）已足以说明：长度相等完全不蕴含"同一环境"。**⇒ 该规则"能判等"的前提必须显式检查，不能靠长度。**

**准确前提（T-compose，C0–C4）.**
> **T-compose.** 设 `A = Match(s, env_A, cases_outer, pend_A)`，其中 `s = Match(u, env_I, cases_inner, pend_I)`，`A' = Match(u, env_I, compose(cases_inner, cases_outer), pend_I)`。若
> **C0** 重写只用于 `Match ≐ Match`：**操作数必须是整个对方 `Match`**，不得与对方的 scrutinee 比较；
> **C0'** 被替换的一侧与对方的"外层 pending"都要么为空、要么等量等值（见 C2）；
> **C1** `∀i. env_A[i] ≡ env_I[i]`（逐槽**值**相等，不只是长度相等；若只差 `VSub` 包装，必须证明该包装可交换——当前**没有**这样的证明，frcs 会给 env 槽包 `VSub`，所以"只差包装"是**常态**而不是例外）；
> **C2** `pend_A = []`；
> **C3** `shift_tm(b2, |p1|, |p2|)` 正确（以 `bind_count` ≡ 运行时槽数为前提，O2）；
> **C4** 两侧都良型（外层模式匹配内层臂体的类型），
> 则 `A ≡ A'`（值相等），组合可作为 unify 的重写步与 force 的归约步。

**证明.** A 对 u 的任一实例化：选内层臂 p1 → 体 b1 在 `env_I + p1` 下求值 → 得值 w → 对 w 选外层臂 p2 → b2 在 `env_A + p2` 下求值。A'：选 p1 → 得 `Match(b1, shifted_outer)` → 在 `env_I + p1` 下对 b1 求值 → 对 w 选 p2（p2 的 binder 在 p1 之上）→ b2 的移位体在 `env_I + p1 + p2` 下求值 = `b2[env_A + p2]`（由 C1）。逐步相同 ⇒ 相等。

**代码实际查了什么.** `env1.len() == env2.len()`（`1164`）+ 内层捕获 env 与外层**等长**（`1173-1178`，2026-12-05 补）。**C1 的"同源"从未检查；C2 完全没查**——重写用的是 `ip`（**内层** pending），外层的 `pend_A` 被直接丢掉（`1188-1190`）；**C3 没有单测**（设计文档 §4 自认 force 侧实测 `unbound de Bruijn index` 而默认关闭）。

**反例推导（长度相等、值不同 ⇒ 重写改变语义）.**

```
def h(x: Nat): Nat = match x { case zero => zero
                              case succ(n) => n }
def f(a: Nat): Nat = match a { case zero => zero
                              case succ(n) => n }
def g(y: Nat): Nat = match f (h y) { case zero => y
                                     case succ(k) => k }
```

1. `h y`（y 中性）⇒ 卡住 `M_h = Match(y, env=[y], cases_h)`。
2. `f (h y)` ⇒ 求值 f 的体 match，环境 `[M_h]` ⇒ `M_in = Match(M_h, env=[M_h], cases_f)`（卡在"卡住值"上）。
3. g 的外层 match ⇒ `A = Match(M_in, env=[y], cases_g)`。A 的捕获 env 是 `[y]`，M_in 的捕获 env 是 `[M_h]`——**长度都是 1**，长度检查通过。
4. 组合后 `A' = Match(M_h, env=[M_h], compose(cases_f, cases_g))`：`case zero => y` 的体是 `Var(0)`，移位后仍在 f 的臂体里被求值，而该臂体在 `env=[M_h]` 下求值 ⇒ 读到 `M_h` 而不是 `y`。**A' ≠ A。**
5. 于是在 unify 里 `A ≐ B` 被替换成 `A' ≐ B`：**用不同的值替换了原目标** ⇒ 规则不保等式。若 B 与 A' 相等而与 A 不等，就把不等判等（S1）。



### F17 臂内产生的 meta 解跨臂逃逸（σ 的唯一出口）　[S1 候选【未证】]【推导+读码】

**机制.** meta **不回滚**（`pattern_match.rs:312-320` 只回滚 `sub`/`solvable`，README §1.2 明写"本臂解出的 meta 不回滚"）。body 检查走 `unify_catch`（`spec=None`），但 rhs 是**经 σ 读过**的值：读 `n` 得到 `VSub(Rigid n,σ)`，force 后是 `zero` ⇒ `solve` 把外层的 `?m` 解成 `zero`。该解不含臂局部层级 ⇒ `rename` 的作用域检查（`unification.rs:575-581`）**不报错** ⇒ 解进入后续臂/装配后的程序，而它只在当前臂的 σ 下成立。

**与已知限制 #1 的区别.** #1 说的是"解含臂局部模式变量 ⇒ rename 越界 ⇒ can't unify"。这里说的是"解被 σ-归约成**闭值**" ⇒ 躲过作用域检查。**这一条不在 README §7 的清单里。**

**判定：未证可构造**（需要"match 之外创建的 meta 在臂内被 σ-归约后的值解出"，且该 meta 在其它臂/后续代码里被使用）。机制链完整，且它是 F6 的 U2、也是 σ 唯一的出口。

**最小补丁.** 臂边界除 σ/solvable 外，再快照**臂前已存在 meta 的解状态**并在臂尾还原（臂内新建的 meta 保留——体 Tm 引用它们；被还原的是"外层 meta 在臂内被解"这件事）。这不破坏"体 Tm 引用其 meta"的理由，因为体 Tm 引用的是**本臂新建**的 meta。

### F18 Lead 问题 (2)：`head_ty_quote` 缓存（键太弱、不持有 Rc）　[S3 + S1 候选【未证】]【推导+读码】

**机制.** `pattern_match.rs:612-620`：键 = `Rc::as_ptr(cases) as usize`，值 = 在**当前 cxt.lvl** 上 quote 的 `Rc<Tm>`，**不持有**该 Rc。两个问题：(a) 键**不含 lvl/telescope**——嵌套 `walk_con`（同 enum 的字段位置）用不同 `head_ty`/不同层级时，只要键碰撞就会拿到**别的类型、别的层级**的 a_quote；(b) 缓存不持有 Rc ⇒ 该 `Val::Sum` 被释放后地址可被新分配复用 ⇒ **陈旧命中**（相同大小的 `Rc<Vec<…>>` 分配复用完全可能）。

**后果链.** 错误的 a_quote 进 `Locals`（`cxt.rs:398-413`）→ `fresh_meta` 的 `close_ty` 把它拼成 meta 类型的 Π 域 → `fresh_meta` 在**空 env** 下 `eval` 这个闭类型（`mod.rs:1049`）⇒ 索引越界即 `panic!("unbound de Bruijn index")`（`mod.rs:1788`）——**源码可达 panic**（AGENTS.md 明列禁用手段）。

**"meta 类型错但解不按该类型检查"会不会破坏健全性？分三段.**

1. **写解**：`solve_with_pren` 确实不检查 rhs 对 `mty`（`unification.rs:731-734`）。解的作用域由 `rename` 保证，所以"解不按类型检查"**不直接**产生假等式——它产生的是"解的类型标注错误"。
2. **读类型的两处消费者**：`prune_ty`（按 Π 链剥掩码）与 `lams`（按 arity 造 λ）。前者若被错误 Π 链误导会**剪掉不该剪的参数** ⇒ 解的作用域/取值错误 ⇒ **这才是潜在 S1**；后者形状不合 ⇒ `unreachable!()` panic。两处都没有"类型再检查"能兜住。
3. **所以答案**：不是"只造成诊断/完备性问题"，而是**三个具体后果：panic（S3）/ 错误 prune（S1 候选）/ 无直接假等式（方程两侧同类由声明保证）**。可达性取决于键碰撞（地址复用或同址共享），**标【未证】**。

**最小补丁.** 缓存改成 `Option<(Rc<Vec<Span<SmolStr>>>, Lvl, Rc<Tm>)>`：持有 Rc（杜绝地址复用）+ 键里带 `cxt.lvl`（杜绝跨层级误用）。约 3 行。

### F19 with-K 定位与 README §7.3 的措辞　[S4]【推导+读码】

- **对应哪个理论**：L07 执行的是 **with-K 的等式消去**——先对特化方程组求合一子，再在替换下检查体；**不检查** Cockx–Abel 的 without-K 条件（"被消去的等式不依赖其它假设/不产生新的等式约束"）。因此它在 K 不成立的模型（univalence / HIT）下会"证明"不成立的等式。
- **措辞是否准确**：§7.3 的核心陈述准确（with-K、不做检查、教学检查器、不能当数学证明）。两处建议收紧：(i) "在 K 不成立的模型下不成立的等式，这里可能被当作可证"——**太轻**：L07 有 `cong`/`trans`/`symm`（tests），with-K 的 `refl` 消去足以在这些组合下**真的推出 False**（在 without-K 模型里），不是"可能"，而是"存在构造路径"；(ii) 应明确"**本层不提供 soundness 保证**，只提供 with-K 下的检查"，并把"prelude 自证全在 with-K 语义下"写成前提。
- **"教学检查器不是证明助手"是否足够覆盖风险**：对**本仓**足够（L07 仅 `src/lib.rs:52` 导出、未接 LSP、未进产品路径）；对外部复用**不够** ⇒ 建议在 crate 文档级也放同一句警示，而不是只放在 L07 的 README 里。
- **判定：文档诚实（措辞 8/10）；按上面两处收紧即可。**

### F20 C.8：case-tree 组合缺失**只影响完备性**吗　[完备性（缺失）/ 健全性（前提不足）]【推导+读码】

- **"组合规则缺失"（force 侧不做分配律）⇒ 只影响完备性**：`mul_succ_left` 判不出；因为 `Absurd` 只来自结构冲突（F3），而"卡住不组合"只会让 unify 返回 `Undecided`/继续卡住，**不会**把可解判成不可解 ⇒ 不会让覆盖探测误判 `Absurd`。
- **例外（必须分开陈述）**：**组合规则存在但前提/操作数不对**（F16）是健全性/完备性问题，不是"缺失"。而且 unify 侧的组合**独立启用**，所以"缺失"的说法只对 force 侧成立。
- **判定：缺失只影响完备性；实现层面的 F16 另算。**

## 5. D. 结论表与设计整体判定

### 5.1 结论表

| # | 命题 | 前提 | 判定 | 后果 | 最小补丁 |
|---|---|---|---|---|---|
| T1 | Succ ⇒ σ 是方程组的解、良类型、良作用域 | — | **不成立**（反例：F9 的重解覆盖） | S2 | 改写为"覆盖型合一子"（F1b）；`extend` 加重复键断言 |
| T1' | Succ ⇒ σ 是覆盖型合一子；Absurd ⇒ 无解 | P0（Absurd 只由结构冲突/occurs 产生） | **弱成立** | S1 依赖 | 默认档改 `Undecided`，显式 note 才能 Absurd |
| T2 | 替换引理 Γ ⊢ t ⇐ A ⇒ Γ|σ ⊢ t ⇐ A|σ | P2 + quote 无损/可恢复 | **成立** | — | 注释写清 `compose` 方向与 β 实参不包 σ |
| T2b | `subst_cxt` 只包 env/名字表、不缩 lvl 足够 | P2 | **成立且必须** | — | 无 |
| T2c | 期望类型重锚语义中性 | quote 无损（否则保守） | **成立**（正面收益只有"统一 env 布局给 struct_eq"这条，未见其它实测证据） | — | 可选：重锚处也查 `lossy_readback` |
| T3 | 探测 Absurd ⇒ 构造子不可达 | P0 + scratch 实例化 | **成立** | S1 依赖 | 把 `probe_accessible` 的 `None => false`（缺登记）与 Absurd 分开 |
| T3b | Undecided/Fuel 按可达 | — | **成立（保守不完备）** | S2 | — |
| T4a | 快路径/慢路径/严格 η/pending 保守可靠 | env 相等时 `Tm::Var` 语义正确；`VSub` 同 Rc 才短路 | **成立** | — | 无 |
| T4b | 规范形判等（quote+tm_eq）可靠 | `lossy_readback` 完整 + `lvl2ix` 不饱和 | **弱成立（S1 候选【未证】）** | S1 候选 | frcs fuel 点 + `lvl2ix` 各补 `set(true)`（2 行） |
| T4c | case-tree 组合是等式保持 | C0 操作数是整个对方 Match + C1 逐槽 env 相等 + C2 外层 pending 空/等值 + C3 移位正确 + C4 良型 | **不成立**（现状 C0 违例 ⇒ 必然 Undecided = 完备性回归；修对 C0 而不补 C1 ⇒ 真 S1） | **S2（现状）/ S1（修法不当）** | 先修 C0，**同批**补 `env_eq` + pending 检查 + provenance；未钉前两侧默认关闭 |
| T4d | 臂序/Any-Bind/预算 ⇒ 判不出 | — | **成立（仅不完备）** | S2 | 可选：臂序规范化 |
| T5 | `force(VSub(v,σ)) = v[σ]` | 良型 + fuel 足够 + σ 键域分离 | **成立** | — | 文档改 `compose` 方向；frcs fuel 点补 lossy |
| C1 | 循环 σ | P1（σ 不逃出臂） | **P1 下是空域分支的合法证据；未证可升级 S1** | S1 候选【未证】 | 堵 F17 + 给 U1 加断言 |
| C2 | occurs 四缺口 | — | 三个漏检；预算缺口是唯一"可能接受"方向 | S2 | 预算耗尽改保守拒绝或记账 |
| C3 | fuel | — | **只判不出，不造假等式** | S2 | 无 |
| C3b | fuel 降级重解丢约束（Lead Q1） | F1(b) 的覆盖性 | **不产生假定理** | S2 | `extend` 重复键断言（可观测化） |
| C4 | 槽位只包裹不物化 | — | **为 invert 可逆性（完备性），必须保留** | S2 | 修 `project`（force typ，防御） |
| C5 | SumCase 只比 datas | 构造子注入 + typ 是 datas 的函数 + 外层 Sum 已合一（+ 声明固定 arity 这个**未检查**不变量） | **成立** | S2（潜在） | `Sum`/`SumCase` zip 加长度断言 |
| C6 | loose_string | L06 `st2g` 语义；未登记名 + 空 spine | **成立（当前源码不可达）** | S3 | debug 断言"未登记名只来自 st2g" |
| C7 | with-K 定位 | — | **文档诚实（措辞需收紧两处）** | S4 | README §7.3 改写 + crate 级警示 |
| C8 | case-tree 组合**缺失**只影响完备性 | 与 F16 分述 | **成立**（缺失 ≠ 误判 Absurd） | S2 | 同 T4c |
| F16' | 组合分支的操作数 vs 对方 scrutinee | — | **成立（缺陷）**：必然落严格 η ⇒ Undecided ⇒ 可证情形被打成判不出 | S2（完备性回归） | 改成与整个对方 Match 比较（**必须同批补 C1/C2**） |
| Q2 | `head_ty_quote` 缓存 | — | 键不含 lvl + 不持有 Rc ⇒ **panic / 错误 prune 通道【未证】** | S3 / S1 候选 | 键改 `(Rc<Vec<…>>, Lvl)`（3 行） |
| Q3 | 臂内 meta 解逃逸 | — | **未证**，机制完整 | S1 候选【未证】 | 臂边界还原"臂前已存在 meta"的解 |
| — | `project` 不 force | frcs 真的跑了（解值引用已解层级） | 机制**成立**，可观测性**被实测反证**【未证】 | S3 | `project` 先 force `typ`（防御 1 行） |

### 5.2 设计整体判定

**（一）构造上正确的部分**（不依赖未证前提、也不靠逐案修补）：

1. **特化方程 + 单一合一器 + 显式替换的三件套**：σ 是层级索引映射（不是 de Bruijn 重命名），"解的 λ 深度与使用现场错开"这类旧 bug **在表示层不可表达**（F1a）；旧实现的 `add_assoc` 族失败按构造消失——我独立复核成立。
2. **`subst_cxt` 的形状**（只包 env + 名字表、lvl/locals/pruning/decl 不动）与"不缩 lvl"的必要性（F2）。
3. **覆盖判定的方向性**：`Absurd` ⇒ 不可达、其余 ⇒ 可达（F3）；"探测的上近似"（scratch 实例化 + meta 回滚）在**能读到判定语义的层级之外**没有分歧。
4. **卡住 match 的 R1/R2/R3/R4 四条比较规则**（F4）。
5. **force/frcs 的骨架**：读点展开、scratch 推进、槽位纪律、β 的新实参不包 σ（F5）。
6. **三档诊断的消费方式**（覆盖义务 `k != Absurd`、臂内 Unreachable/Undecided 分流）——只要 P0 维持，它就把"算不出来"和"矛盾"分开了。

**（二）有条件正确的部分**：

1. **P0（`Absurd` 默认档纪律）**：当前出口表全绿（我逐点枚举），但默认值是 `Absurd` ⇒ 任何新失败臂都可能破。**这是本设计最该改的一个决定**（默认 `Undecided`，强制显式 note 才 Absurd）。
2. **T1/T1'**：σ 只是"覆盖型合一子"，不是方程组的解；方向安全，但不是文档写的那个命题。
3. **T4b 规范形判等**：依赖 `lossy_readback` 的完整性，当前漏 `frcs` fuel 与 `lvl2ix`（F11）。
4. **T4c case-tree 组合**：需要 C0–C4；当前 C0 违例（⇒ 完备性回归）、C1 只查长度、外层 pending 被丢弃（F16）。**默认启用**在 unify 侧。
5. **Q2 缓存 / Q3 meta 逃逸**：机制成立、可达性未证。
6. **`project` 卡住**：机制成立、可观测性被实测反证（S3）。

**（三）真实缺陷（应修）**：

| 级别 | 缺陷 | 最小补丁 |
|---|---|---|
| **S2（当下就有害）** | unify 侧 case-tree 组合操作数错 ⇒ 可证情形被打成 Undecided（F16 缺陷 1） | 改操作数为整个对方 Match —— **必须同批**加 `env_eq` + pending 检查，否则变 S1 |
| **S1（一改就出现）** | 组合的前提只查长度（F16 缺陷 2） | `env_eq(env_I, env_A)` + 外层 pending 空/等值（或 provenance 位）；未钉前两侧都默认关闭 |
| **S1 候选** | 臂内 meta 解逃逸（F17） | 臂边界还原臂前 meta 的解 |
| **S1 候选** | `lossy_readback` 漏 2 点（F11） | frcs fuel + `lvl2ix` 各补 `set(true)` |
| **S1 候选** | `head_ty_quote` 键太弱/不持有 Rc（F18） | 键加 lvl、缓存持有 Rc |
| **S2** | P0 默认档（结构性风险） | 默认改 `Undecided` |
| S3 | `project` 不 force（F12） | project 先 force typ（防御） |
| S3 | force 侧组合默认关闭 vs unify 侧启用（口径不一致） | 两侧同开关 + 同一前提检查 |
| S4 | README §7.1"6 个降级点"（实为 8 处且有漏）、§7.4"probe 与臂内可能不同步"（应写成"探测更保守"）、`compose` 方向措辞 | 三处改文案 |

## 6. 已验证为好的部分（避免误伤）

1. **2026-12-05 的三条修复我都独立复核了**（读码）：#1 Match×Match 三处结构失败已显式 `note(Undecided)`（`unification.rs:1258-1272, 1276-1286, 1306-1318`），并额外覆盖 icit 不齐；#2 模式比较已全面换成 `alpha_eq`（`mod.rs:317-328`、`struct_eq.rs:193-197, 334-338`、`unification.rs:1205, 1277`）；#3 `lossy_readback` 有 `set(false)`/`get()` 配对（`unification.rs:1242, 1247`）。**三条都真修了**；#3 的**覆盖面**不足（F11）是另一回事。
2. **`test_unify_kind_separates_absurd_from_undecided` / `test_arm_order_does_not_fake_absurd` / `test_occurs_transitive_chain` / `test_struct_eq_compares_match_pending_values`** 四个回归钉正好钉在本文最担心的三条通道上（默认档、臂序、occurs、pending），说明作者对这些风险有正确直觉。
3. **`force_arg` 的存在与用法**（`mod.rs:1137-1151`）：把"参数视角"和"求值视角"分开，是这套设计里最少被讨论但最必要的一刀。
4. **`bind_count` 三方同序同数**（编译期 bind / 运行时 prepend / `bind_cxt`）+ 单测，是卡住 match 慢路径唯一可能正确的前提，做对了。
5. **`Subst::lookup_hit` 的条件包裹**（`mod.rs:569-574`）：零分配读点同时保持"解值引用更新解时仍能看到"的语义，是正确的惰性替换实现（它也顺带是 F12 不可观测的原因）。
6. **覆盖探测每个 ctor 独立充值**（`pattern_match.rs:408`）：把一个真实可观测 bug（后探 ctor 假 absurd）消掉，方向正确。

## 7. 未能验证 / 后续

1. **F16 的反例没有接成 `False`**：需要构造 B 使 `A' ≡ B` 而 `A ≢ B`。建议 empirical 走"两个同源 def 的卡住值在 `Eq` 下比较 + 外层 env 不同值"的方向。
2. **F17 没有构造出可达程序**：需要"外层 meta + 臂内 σ-归约解"。建议从"期望类型是洞（meta）+ 臂体用被精化变量"的方向试。
3. **F18 的地址复用**：需要观测 `Rc::as_ptr` 是否真的复用（需要 `cfg(test)` 钩子，留给有写权限的人）。
4. **F11 的可达性**：用 `TYPORT_UNIFY_FUEL` 把池压到很小，再跑"两张 env 长度不同的卡住 match 相等"的用例。
5. **`mul_succ_left` 的当前状态**：本文只判定它属完备性（分配律 + 规范形），没有实跑；且 unify 侧的组合**默认启用**（虽然按 F16 缺陷 1 它只会判不出），所以"仍然失败"这个结论需要 empirical 重新实测（文档写于 2026-12-04，12-05 又改了内层 env 检查）。
6. **with-K 的"真能推 False"**：我只给了构造路径（with-K 的 refl 消去 + cong/trans），没有写出程序。
7. **传递 occurs 的真实两跳用例**：我未能用源码构造（附录 A 的 G 不是两跳），这一档仍只有代码推导。
## 附录 A：探针源码与输出（`tests/review_theory_probe.rs`，**已删除**）

### A.1 方法与命令

```powershell
# 只编 L07 层（#[path] 引入 list/parser_lib/L07 mod），不编 LSP/L02-L06/L13
cargo test --test review_theory_probe -- --nocapture
```

判据：`Ok(输出)` 即接受（`def` 无 `println` 时输出为空串）；`Err(文案)` 即拒绝。所有用例在 64 MB 栈线程里跑。

### A.2 探针源码（最终版）

```rust
#[path = "../src/list.rs"] mod list;
#[path = "../src/parser_lib.rs"] mod parser_lib;
#[path = "../src/parser_lib_resilient.rs"] mod parser_lib_resilient;
#[path = "../src/L07_sum_type/mod.rs"] mod L07_sum_type;

fn run(src: &str) -> Result<String, String> {
    let input = src.to_owned();
    std::thread::Builder::new().stack_size(64 * 1024 * 1024)
        .spawn(move || L07_sum_type::run(&input, 0).map_err(|e| e.to_string()))
        .unwrap().join().unwrap()
}

const PRELUDE: &str = "
enum Nat {
    zero
    succ(x: Nat)
}
enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}
enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}
def add(x: Nat, y: Nat): Nat =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }
";

#[test]
fn theory_probe() {
    let cases: Vec<(&str, String)> = vec![
        ("A_ctl_literal_proj", format!("{PRELUDE}
def c: Nat = (cons zero nil).len
println c")),
        ("B_refined_proj_expect", format!("{PRELUDE}
def b1(t: Vec[Nat] zero): Eq (t.len) zero =
    match t {{
        case nil => refl zero
    }}")),
        ("C_refined_proj_body", format!("{PRELUDE}
def b2(t: Vec[Nat] zero): Nat =
    match t {{
        case nil => t.len
    }}")),
        ("D_occurs_order1", format!("{PRELUDE}
def bad(m: Nat, e: Eq m (add m zero)): Nat =
    match e {{
        case refl(a) => zero
    }}")),
        ("E_occurs_order2", format!("{PRELUDE}
def bad(m: Nat, e: Eq (add m zero) m): Nat =
    match e {{
        case refl(a) => zero
    }}")),
        ("F_two_hop", format!("{PRELUDE}
def two(m: Nat, k: Nat, e: Eq m (succ k), f: Eq k m): Nat =
    match e {{
        case refl(a) => zero
    }}")),
    ];
    for (name, src) in cases {
        match run(&src) {
            Ok(out) => println!("[{name}] OK  {:?}", out),
            Err(e) => println!("[{name}] ERR {}", e.replace('\n', " | ")),
        }
    }
}
```

第二轮（G/H/I）只是把 `cases` 换成：

```rust
        ("G_nested_two_hop", format!("{PRELUDE}
def g2(m: Nat, k: Nat, e: Eq m (succ k), f: Eq k m): Nat =
    match e {{
        case refl(a) =>
            match f {{
                case refl(b) => zero
            }}
    }}")),
        // 投影出现在嵌套 match 的 scrutinee 类型里（预测：无法判定；实际：接受）
        ("H_proj_in_scrut_ty", format!("{PRELUDE}
def deep(t: Vec[Nat] zero, v: Vec[Nat] (t.len)): Nat =
    match t {{
        case nil =>
            match v {{
                case nil => zero
            }}
    }}")),
        ("I_proj_scrut_ty_zero_only", format!("{PRELUDE}
def deep2(t: Vec[Nat] zero, v: Vec[Nat] zero): Nat =
    match t {{
        case nil =>
            match v {{
                case nil => zero
            }}
    }}")),
```

### A.3 输出（原样）

```text
[A_ctl_literal_proj] OK  "Nat::succ(Nat::zero)\n"
[B_refined_proj_expect] OK  ""
[C_refined_proj_body] OK  ""
[D_occurs_order1] ERR 分支不可达：模式 refl(a) 与被匹配类型不相容
[E_occurs_order2] ERR 分支不可达：模式 refl(a) 与被匹配类型不相容
[F_two_hop] OK  ""
test result: ok. 75 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.48s
```

```text
[G_nested_two_hop] OK  ""
[H_proj_in_scrut_ty] OK  ""
[I_proj_scrut_ty_zero_only] OK  ""
test result: ok. 75 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.52s
```

### A.4 读法（含两次失败的前置修正，留作方法记录）

- **第一次运行全部 "parse error"**：我把 `enum` 的构造子与 `match` 的臂写在同一行。本层**臂/构造子分隔符是 `EndLine+`**（README §6），同一行多个臂不合法。改成每臂一行后正常。
- **第二次运行 B/D/E/F 报 `can't unify U == Nat`**：我写了 `Eq Nat m (add m zero)`。`Eq` 的 `A` 是无标注隐式方括号参数（域被钉为 `U`，README §6 三轮修复），所以 `Eq` 的**第一个显式**实参是 `x`；把 `Nat` 放在那里 ⇒ `A := U`、`y := m : Nat` ⇒ `can't unify U == Nat`。改成 `Eq m (...)`（A 由 x 推断）后正常。这一条顺带印证了"位置显式实参只能供给显式绑定器"的口径。
- **`75 passed`**：探针 crate 通过 `#[path]` 引入 `mod.rs`，因此整章 lib 测试一并跑 = **74 基线 + 本探针 1**。这是对 Lead 基线计数的一次独立复现（口径是"探针 crate 内"，不是 `cargo test --lib`）。
- **G 的读法要小心**：它**不是**两跳环（见 F13 表注）；我未能用源码构造出真正需要"传递 occurs"的形状，因此 F7 里"预算 2048 漏检"这一档仍然只有代码推导。
