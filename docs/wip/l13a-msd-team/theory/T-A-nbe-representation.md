# T-A：NbE 表示论 —— `Val::Match` 不是「值」：quote 左逆的前提与「差一步展开」的结构必然性

> task-8 · theory-a · 2026-12-10 · 源码只读
> 证据基线：`docs/wip/l13a-msd-team/COMPARE-L13-vs-L13a-2026-12-10.md` **§16**（合法最小复现
> `target/tmp/prefix_20.typort`：L13 参考 Ok / L13a Err）。§15 的结论跑在非法输入上，本文只借它描述
> **机制形状**并逐处标注，不作为判据。代码基线：`src/L13a_hybrid/`（HEAD）。

## 0 结论速览

1. `Val::Match` 是 **closure-neutral**，但被表示成 **intensional / 带策略洞** 的对象：scrutinee、env、pending 是语义值，`cases: Rc<Vec<(PatternDetail, Tm)>>` 是**源码语法**（mod.rs:593）。它成为合法语义值需要两条纪律：(a) 分支体只在 quote 时以「捕获 env + fresh rigid」打开**一次**；(b) 打开所用的全局解释（δ 表）与值其余部分**相同且不随位置变化**。本仓满足 (a)，违反 (b)。

2. `quote∘eval = id` 需要 H1–H6（§2）。本仓在 H1/H2 上**恰好**在 `quote_arm` 的 Match 节点失效：`mod.rs:2508` 取 `declb`，而 `mod.rs:2526/2528` 的 scrutinee/pending 取 `decl`。于是 quote 不是任何一个 eval 函数的左逆，而是「按语法位置拼接的两个解释器」；一切以 `Q∘E` 为前提的论证都不适用。

3. 「同一 match 的两份副本差一步展开」不是比较分支的疏漏，而是**表示未商化**的结构后果：表示带「展开史」维度（σ 读点 `frcs_env:1704` 每次 `Rc::new(VSub)` 逐槽复制；`frcs:1677-1688` 重建 Match），而 `≡_δ` 商掉了这个维度。不存在可计算、全、保义、δ-不变的 nf（§3 Thm 1），故任何有限闸门/预算只能把比较截断在某个展开深度 ⇒ **必然复发**（§3 Prop 2/3）。

4. 使「同源副本」按构造消失的表示 = **共享 `MatchVal` + 单表 quote + 逐值 partiality 标记**（§5 R1/R3）；它删得掉 readback gate 的判等工作与 `MATCH_CMP_BUDGET` 的副本下潜作用，删不掉「真正不同的两个 match」所需的 δ 规则（那是 T-B 的 provenance 规则）。

## 1 标准 NbE 的 neutral 形态；`Val::Match` 属于哪一类

标准 NbE 值域（Berger–Schwichtenberg / Abel–Coquand–Dybjer；本仓注释引 dpm-nbe `eval.rs:347-372`）：

    v ::= Rigid(x)·sp | Flex(m)·sp | Lam(x,clo) | Pi(x,a,clo) | Con(c, ⃗v) | U | … | Ne(head,sp)

neutral 的形态要求（按重要性排序）：

- **N1 头原子**：头 ∈ {变量, meta, 不透明全局常量}。不存在「同一个全局头，有的消费者展开、有的不展开」的
neutral：δ 是**理论的属性**，不是值的**位置属性**。
- **N2 消去子是值**：spine 存语义值（应用实参、投影），不是「项 + 环境」。
- **N3 分支体是 closure 且只用开体**：若 neutral 携带 case 树，每支 `Clo(env,body)`；quote 用 fresh 变量
打开（`quote(Clo(e,b)) = Lam(x, quote(eval(e.x,b)))`——本仓 `Val::Lam` 正是如此，mod.rs:2458-2462），**从不直接比较 body**。
- **N4 解释固定**：值的指称在构造时确定；eval/quote 的全局表与值无关。

对照 `Val::Match(scrut: Rc<Val>, env: Env, cases: Rc<Vec<(PatternDetail, Tm)>>, pending: Vec<(Val,Icit)>)`：

- 满足 N3 的开体纪律：quote 在 2509-2521 用 `env + fresh vvar(l+i)` 打开每支；unify 慢路径 1568-1574 同。
- 违反 N1/N4：`cases` 是源码 `Tm`（**唯一**的创建点是 eval 的 `Tm::Match` 臂 2197/2205，克隆源码 cases；
此后没有任何站点把 body 变成值），其全局名解释由**消费方**在打开时选择的表决定（quote: 2514 `declb`；unify: 1573 `declb`；scrutinee: 2526 `decl`）。故同一个 `Val` 的指称是 `λ(表). …`，**不是固定值**。
- 违反 N2 的稳定 identity（见 §3.3）：env 槽在 σ 读点被逐槽重包，identity 不稳定。

**分类**：closure-neutral 的 intensional 表示（neutral 头 + 惰性消去帧 + 语法体 + 策略洞）。与文献对象对偶：

| | 语法在项层/值层 | δ 策略 | 强归一 | 卡住 match 怎么比 |
|---|---|---|---|---|
| Agda | `Case` 是 `Term` 构造子（项层） | 全局透明、按需 | termination/positivity 检查 ⇒ δ 强归一 | 归约到 WHNF 后按项/子句 |
| Coq kernel | 项层 | 全局透明、按需 | guard 检查 ⇒ 强归一 | 同上，只比项 |
| 标准 NbE / dpm-nbe | 值层只有闭包，闭包只开体 | 固定 | 假设成立 | neutral 按头+spine；分支按开体后的值 |
| **本仓 L13a** | **`Tm` case 树进值层** | **按位置切换（D / simpl(D)）** | **无终止检查 ⇒ 无** | 三闸门全在**表示**上（§2/§3） |

三者同时成立才出问题；缺任一条都尚可：语法留在项层（Agda/Coq）无碍；语法进值层但单表 + 有 SN 的原型也无碍；无 SN 但 δ 全不透明（把递归当常量）也无碍——本仓 `simpl_decl` 就是这条，**但它只在分支体位置生效**。

## 2 quote 是 eval 左逆的条件与失效点

**Theorem (QE)** 固定解释 D、层级 l。对 D-正规形 n（βιη-正规且良构于 l）：`quote_l(eval_D(n)) = n`。
归纳证明 + 开体引理，需：

- **H1 eval 同态**：`eval_D` 是项代数的同态；全局名有唯一解释规则。
- **H2 quote 同态/一致**：`quote_D(v)` 只依赖 v；对所有子值递归使用**同一个 D**；无隐藏参数（位置、预算、
可变状态）。
- **H3 正规形唯一**：D 合流且（在被比较的项上）强归一；否则退化为「相对某固定策略的正规形」。
- **H4 闭包纪律**：闭包只经开体使用；开体在 l 产生 l+1 的值；body 的解释与其余部分相同。
- **H5 全性**：quote 终止（由 H3+SN，或有界且**逐值可判**地标记 partial）。
- **H6 保义/回缩**：`eval_D(quote_D(v)) ≡_D v`——比较器用它把「读回相同」证成「值同义」
（unification.rs:1483-1484 的注释即此主张）。

本仓逐条：

- **H1 违反**：eval 实为 `eval(decl, env, tm)`；更糟的是 quote 在**同一节点内切换表**：
`quote_arm` Match 臂（mod.rs:2502-2530）：

    declb = simpl_decl_cached(decl)                 // 2717-2749: 非 Sum 全局 → Decl(自身,[])
    cases_i = (p, quote(&declb, l+n, eval(&declb, env+ξ, b)))   // 2514 / 2519
    Tm::Match(quote(decl, l, scrut), cases_i)                  // 2526  ← 真实表
    pending.fold(Tm::App, |u| quote(decl, l, u))               // 2528  ← 真实表

于是 `Q` 不是 `eval_D` 的逆，而是 `eval_D` 与 `eval_{D'}` **按语法位置拼接**后的「逆」；没有任何一项曾在这个拼接解释下求值。
- **H2 违反（非同余的精确位置）**：同一个子值 u 出现在 `cases` 槽时按 D' 规范化（`Decl(f,sp)` 保持折叠），
出现在 scrutinee/spine 槽时按 D 规范化（`quote` 入口 mod.rs:2233 `force(decl,·)` 把 `Decl(f,sp)`δ-展开一层）。故 `Q` 是 `Val` 上的函数，**不是 `Val/≡_D` 上的函数**：它依赖值的表示（cases 的语法、env 槽 identity、出现位置）。
- **H3 全局违反**：项目无终止性检查，`def` 递归无约束（`simpl_decl` 的存在理由，2711-2714 注释：
「防止递归定义在求值分支体时被重展开」）。完整正规化因此不可计算（§3 Thm 1）：实现只能在「partial（fuel，诚实报 Fuel）」与「incomplete（D' 不透明）」之间选；本仓两者都用，但**表切换是静默的**（不记入 lossy）。
- **H4 违反**：开体纪律满足（2513 的 fresh `vvar(l+i)`、`p.bind_count()`），但 body 的解释是 D' ⇒
「同一解释」条款不成立。
- **H5 未守住**：有界（UNIFY_FUEL=4096，mod.rs:1102；MATCH_CMP_BUDGET=64，mod.rs:1129），但 partiality
记在**全局 `Cell<bool> lossy_readback`**（mod.rs:1047；置位 1404/1408/1455/1548/1559/1597；清位仅unification.rs:1528），不是逐值/逐次读回的。一次 lossy 只让**当前**读回放弃；此前/此后的读回以及**表切换本身**都不记账 ⇒ H6 的成立条件没有被表示守住。
- **H6 未证明**，只在注释里被断言。若 H6 成立（每个 D'-中性都 D-等值于其展开；D' 只删 δ 信息，不删 β/ι
信息），「读回相同 ⇒ 值同义」仍 sound；若某条降级路径（fuel、meta 环、半展开 VSub）改变了指称，则sound 也不成立，而当前实现无法区分两者。

**回答第 2 问**：左逆不是在某个「比较分支」上失效，而是在**值的表示**上失效——`Val::Match` 的指称是
`λ(表). …`；`Q` 对它是「带位置参数的规范化」，不是「逆」。因此所有以 `Q∘E` 为前提的定理（含「读回相同 ⇒ 同义」的 soundness 论证）都不适用；当前的 soundness 只是经验事实，不是定理。

## 3 为什么「两份副本差一步」必然反复出现

### 3.1 不可能性

**Thm 1（无完整 nf）** 假设：(A1) 精化器接受无终止检查的一般递归 def，故可用闭项编码任一 TM 的格局与
步进（`def run c = match c { case halted => zero; case rest => run (step c) }`）；(A2) 存在全可计算`nf: Val → Tm`，δ-不变（`v ≡_δ w ⇒ nf v = nf w`）且保义（`eval(nf v) ≡_δ v`）；(A3) 理论一致：`zero` 不与发散格局的 `run c₀` δ-等值。则判定 `nf(run c₀) = zero` 即判定停机，矛盾。故这样的 nf 不存在。
**推论**：quote 要么不全是（fuel），要么不 δ-不变（D' 不透明），要么不保义；三者至少居其一。本仓是前两者
（外加一个未验证的 H6）。

### 3.2 表示的非商性

**Def** `v ≈_impl w` = 本仓 unify 的值判定：结构快路径（1439-1453）∨ 读回（1527-1536）∨ 慢路径
（1554-1599），受预算约束；`v ≡_D w` = δβιη 等值。

**Prop 2（表示带「展开史」维度）** 在 (A1) 下，对任意 n 存在 `v_n ≡_D w_n`，其表示相差**恰好一步** δ
（或 δ 后紧跟的一步 ι），且该步落在 `cases` 槽内。此时：

- 结构快路径必 miss：cases 的 `Tm` 不同（`tm_eq` 1439-1445 false）或 env 槽不同（`env_eq` 1440）；
实测 §16.4 那对的唯一差异（A: `case true => Boolean::false`；B: `case true => match (match false …) …`）就是这「一步」的见证。
- 读回（若触发）必 miss：按 H2，`Q` 在 cases 槽用 D'，**恰好不收缩这一步**。
- 慢路径每下潜一层就打开一次分支体，层级 l 随臂 binder 递增（§15.3 的「每 4 帧一周期、l +4」——该 dump
来自非法输入，只作机制形状证据），新的 fresh binder 又产生新的卡住 match，于是同构的失败对出现在更深处。

因此 `≈_impl` 对固定预算/闸门只能覆盖「展开深度 ≤ k」的见证，而用户程序的递归深度由**数据长度**决定（`vec_adder` 的递归深度在列表上，不是编译期常数）：任意有限 k 都可被击败。这就是「加预算/放宽闸门只会把截断点推远」的表示论理由（§16.2 的 100k 预算 ⇒ 仍 Err；§15.3/§15.4 在**非法输入**上抬到 10 万仍跑到 5183 层无结果——形状证据，非判据）。

**Prop 3（副本的产生位置）** 表示层里同一来源的 `Val::Match` 可被复制成多个值：

1. **σ 读点**：`frcs` 的 Match 臂（1677-1688）重建 `Val::Match`；`frcs_env`（1700-1705）把**每个 env 槽**包成 `Val::VSub(Rc::new(v.clone()), sub)`——每次读点都是新 Rc、新包裹节点。同一变量的值「本来一份」，经 σ 后在 env 中出现多份，各自在各自读点被 force，展开态可不同（一次在真实表下、一次在 D' 下）。

2. `v_app`（2061-2064）共享 cases Rc 但重建 pending `Vec`；`quote→eval` 往返（2502-2530 → 2191-2211）把 quote 产物再变成 `Val::Match`，其 cases 是**已规范化的 Tm**，与源码 cases 不同。

于是「同一 match 的两份副本」不必是同一 `Rc`：它们是**同来源、不同表示史**的两个对象；结构快路径与`env_eq` 看到的是表示而非指称，必然区分它们。

**Corollary（复发）** 只要 (i) `Val::Match` 带语法 cases / 可被 σ 重建，(ii) `Q` 的 δ 策略按位置切换，
(iii) 无终止检查，则对任何有限闸门集合，都存在 `v ≡_D w` 而 `≈_impl` 判不出（报 Undecided）。这不是比较器的疏漏，而是**关系比表示粗**：`≡_D` 是表示上的商，`≈_impl` 直接比表示；不商化就永不完整，而完整商化由Thm 1 不可计算。唯一出路是只在**可判片段**上用商（δ 不透明 + provenance 规则），其余诚实报 Undecided。

（严格化备注：Prop 2 的「任意深度见证」以 A1+A3 为前提；若连 H6 也拿掉，则「判不出」的语义失去定义。本文以 H6 成立作为 soundness 前提。）

## 4 可证伪观测

若本文成立，观测上必然出现下列 X；现状 Y 若与之相反，本文即被证伪。

- **P1（最关键，分辨副本来源）** 在 §16.4 那对（l=259、env 8/8、非 lossy、1813 vs 2541）打
`Rc::as_ptr`：scrut、cases、pending、env 逐槽。**预测**：至少一个字段两侧指针不同。否则 quote 是确定性函数，同一表示必给同一 Tm，与实测差异矛盾。若 cases 同而某 env 槽不同 ⇒ 病因是 σ 逐槽复制（Prop 3-1）；若 cases 不同 ⇒ 病因是 quote→eval/重建（Prop 3-2）。若所有指针全同而 Tm 仍不同 ⇒ 本文 §2 的「quote 是函数」前提被推翻（受全局可变状态影响），需改按顺序敏感重推。**现状 Y**：尚未插桩（这是 T-C 的第 3 问）；在它落地前本文 §2/§3 只是可从实测差异（1813 vs 2541、非 lossy、env 8/8）与 quote 的确定性反推出的结论。

- **P2（修法预测）** R1（共享 `MatchVal`、不再逐槽 `Rc::new(VSub)`）后，`prefix_20` 判 Ok、`prefix_19`
仍 Ok、`examples/adder_proof.typort` 判 Ok；`tests/l13a_compose_regression.rs::stuck_match_pending_args_are_not_dropped` 仍绿；无其它 Err→Ok。若 `prefix_20` 仍 Err 但失败对的指针显示两侧确为**不同来源**的两个 match ⇒ R1 只消「副本」类，不消「真不同但 δ-等值」类，剩余部分必须由 T-B的 provenance 规则补。
- **P3（删闸门判据）** R1 落地后 `L13A_READBACK_GATE=never` 对全部语料的判定应与默认**逐例相同**（读回
不再承担判等工作）。若不同 ⇒ R1 未消除副本，本文对「副本来源」的判断过强。
- **P4（健全性反向）** R1 只做指针合并（指针相等 ⇒ 同一对象 ⇒ 同义），**不可能**把确定不等的两个值判等。
若出现任何新的 Err→Ok（除 P2 三条），说明实现引入了非指针合并，必须回退。

## 5 表示方案与代价

**R1（最小、直接消「副本」）** 把 Match 做成共享对象：

    struct MatchVal { scrut: Rc<Val>, env: Rc<Env>, cases: Rc<Vec<(PatternDetail, Rc<Tm>)>>,
                      pending: Rc<Vec<(Val,Icit)>> }
    Val::Match(Rc<MatchVal>)

不变量：(I1) 每个 `MatchVal` 只由一个站点构造（`eval` 的 `Tm::Match` 臂；`compose_case_trees` 产生的新函数；别无其它），一切「复制」都是 `Rc::clone`；(I2) σ 不重建 Match、不逐槽 `Rc::new(VSub)`——要么像L13 那样把精化写回 env 槽（`update_cxt`，elaboration.rs:689-719；其注释 697-711 明说 eager carrier 必须在臂体检查之前生效），要么对 `(槽值,σ)` 做带共享/缓存的惰性应用（同 `(v,σ)` 只产生一个节点）；(I3) pending 共享。效果：快路径的 `ptr::eq`（struct_eq.rs:47-53）对同源副本**立即成功**，不再进入读回/慢路径；§16.4 那对若确为副本则直接 Ok。**可删**：readback gate 的判等工作（unification.rs:1515-1536 整体）；`env_eq` 不再需要充当触发条件（1440/1520）；`MATCH_CMP_BUDGET` 的「副本下潜」作用消失（预算仍需保留给真不同 match的逐分支比较，或由 T-B 规则替代后删除）。**不可删**：Match 仍带 `Tm` cases、`Q` 仍按位置切换 ⇒ 完整性仍局部，真不同但 δ-等值的一对仍报 Undecided。代价：`Env` 需 `Rc`（或 `Rc<List<Val>>`）字段；约 20 个 Match 构造/匹配点（mod.rs:2197/2205/1448/1496/1679/2063、unification.rs:1340/1387/1397/1529/1705、struct_eq.rs:192、typeclass.rs:362、observe.rs:76、shape.rs:43）全改；`frcs` 是热路径，必须重跑 BENCH-COMPARE/PERF 剖面；按 AGENTS.md 逐章 copy-forwardL07–L12 与 L13 孪生（若 `bump_spine_iter` 的 V 表示同步改，`--features twins,l13a` 必须 parity）。

**R2（表示 + 解释统一，代价大）** 在 R1 上再要求 Q 单表：Match 臂不再选 `declb`，而用**值自己的代**
（`Decls::ver` 已被 `simpl_decl` 继承，2728-2733）；更进一步，eval 永不对 `Decl` 做 δ，`Decl` 在值层恒中性，δ 只在**独立 conversion 层**按需展开（T-B 的 provenance/coinduction 规则）。此时 H1–H4 恢复（对可完全求值的值），readback gate 与 `MATCH_CMP_BUDGET` 可删除；但显示/nf 会保留全局名（用户可见变化），且闭计算（`add 2 2`）仍需一段有界 δ（fuel + 逐值 partial 标记），否则定义等值丢失。这是章级重写，不是本 bug 的最小修法。

**R3（partiality 进表示）** 把全局 `lossy_readback`（mod.rs:1047）改成**每个 Val 带 `complete: bool`**
（或在 MatchVal/Closure 上带），按构造规则传播；quote 只对 complete 值断言「读回 = 规范形」，比较器遇incomplete 一律 `Undecided`（不是 Absurd，也不是 Ok）。这把「三档」从散落 flag 变成表示的一部分，直接回应 §2 H5/H6 的漏洞；可删 6 处置位 + 1 处清位的簿记。代价：Val 每个构造子带标记或加包装层，需实测性能。

**推荐**：R1（消副本，立即可证伪）+ R3（partiality 诚实化）+ T-B 的 δ 规则（补真不同 match）。**不建议**
本轮做 R2：架构级，且改变所有 `nf` 的用户可见输出。

**必须重跑的测试**：`cargo test --lib`；`cargo test --features l13a --lib`；`cargo test --features
twins,l13a --lib`；`tests/l13a_compose_regression.rs`（闭合假定理守卫）；`tests/l13a_into_dispatch.rs`；L13 `test_stuck_match_application_does_not_panic`；`examples/` 与 594 例语料（`tools/l13a_manifest.tsv`）；`docs/wip/l13a-msd-team/E-verify.md` 的全部验收闸门。

## 6 soundness vs completeness 判词

- 本缺陷是 **completeness 缺口**：`v ≡_D w` 为真而 `≈_impl` 报 Undecided。`UnifyKind::Undecided` 与
`unify_catch` 的尾注（unification.rs:2551-2566）是诚实分档的**正确方向**，问题只在分档太晚、太局部。
- 修它不得改变 soundness 方向：R1 的指针合并 sound（同一对象）；任何「两侧都展开到某深度再判等」若把
**不同**的两个 match 判等，就是把 Absurd 放宽成 Ok——被回退的 unify 组合规则（unification.rs:1369-1378）踩过这个坑（闭合假定理 `Eq (succ zero) (succ (succ zero))` 曾被接受）。修法必须是「合并表示」或「有证明的 δ 规则」，不是「加闸门」。
- 本文**不**主张「读回总是规范形」（Thm 1 说不存在）。本文主张：当前表示让「同一指称的多份表示」成为常态，
从而把 completeness 缺口放大成**必然复发的**一族。

## 7 与其它轨道的关系 / 不确定性

- **T-B**：Thm 1 是 T-B「不可全量 nf」的表示论版证明；R2 的「δ 只在独立 conversion 层」即 T-B 的分层。
- **T-C**：§4 P1 就是 T-C 第 3 问的可执行插桩判据；本文只给「必须看到什么」，不给站点结论。
- **T-D**：Prop 3-1 的 σ 逐槽复制（frcs_env:1704）与 L13 的 eager `update_cxt`（elaboration.rs:713/718）
是同一分歧的表示论表述。注意 L13 也**有** `Val::VSub`（mod.rs:1089），故「L13 无 σ」不准确；可检验的差别是「精化写回槽位」vs「每次读点新建包裹节点」——它决定**副本数**，不决定表示类型。
- **不确定性**：(a) §16.4 的 1813/2541 差异究竟来自 env 槽复制还是 cases 重建，本文无法从现有证据判定
（P1 才能）；(b) §15.3 的层级序列来自非法输入，只用于说明机制形状；(c) 若 P1 发现两侧指针全同而 Tm不同，则 §2 的确定性前提被推翻，全文对 quote 的「函数性」假设需重写。
