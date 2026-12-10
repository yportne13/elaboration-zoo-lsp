# T-B：转换性判定（conversion）的边界 —— 无强归一之下的可判定片段、三闸门错位与 provenance 的 soundness

> 轨道 B（类型论 / definitional equality）。源码只读；事实基线 = `COMPARE-L13-vs-L13a-2026-12-10.md` §16。
> **结论先行**
> **B1** L13a 无终止性检查 ⇒ 有一般递归 ⇒ 无强归一 ⇒ 「两侧 nf 再比」不可计算；可实现的目标只有 *可靠 + 全 + 不完备*（判不出必须报 Undecided）。
> **B2** 三闸门各只实现了 conversion 规则的一个**半区**；缺的是 **R5 designator 对齐** 与 **R0 的 ιδ-完备半**，所以「只差一步」类比较在结构上不可能收敛（§3）。
> **B3** 实测 witness（§16.4：`false` vs `match (match false …) …`）落在**可判定片段内**（Boolean、非嵌套模式、一步 ι），是*规则漏用*而非不可判定界的实例 ⇒ 本缺陷是 **completeness 缺口**；按 §4.1 的不变量修不引入 soundness 风险（§5）。

## 1 无强归一：精确论证与被排除的方案

### 1.1 准入面（两个引擎都不在 SN 片段）
- **L13a** = L13 parser + L12 elaborator + bridge；`src/L13a_hybrid` 全目录**没有**终止性检查（`check_def_termination` 只在 L13 命中），自引用在作用域内（`pow2`/`vec_adder` 即证）⇒ **一般递归**。CLI 自述："Guards against non-terminating definitions (the engine has no termination checker)"（`src/bin/cli.rs:233-235`）；`--max-infer-ms` 就是给它的超时保险。
- **L13 参考有** `check_def_termination`（`src/L13_namespace/elaboration.rs:182`；孪生 `bump_spine_iter/termination.rs:99`），但它自标 **不健全**（`termination.rs:5`「判据（启发式，**不健全**）」），显式放行「构造器包裹可增」（`:17`，即 `bad (succ k)`）与 allowlist（`:30-40`）。
⇒ L13 参考过 `prefix_20` **不能**归因于它有终止性检查（那是 T-D 轨的 σ/精化解释）；任何「先 nf 再比」的修法在两个引擎上都不成立。

### 1.2 定理 B-1（conversion 不可判定 ⇒ nf 不 total）
对任一图灵机 M，用 Nat 结构递归编码
$$\texttt{run}_M\,n \;=\; \texttt{match}\ \texttt{halts}(M,n)\ \{\ \texttt{true}\Rightarrow\texttt{true};\ \texttt{false}\Rightarrow \texttt{run}_M\,(\texttt{succ}\,n)\ \}$$
（`halts` 为可计算的有限步停机判定；Bool/Nat 足够编码）则 $\texttt{run}_M\,\texttt{zero} \equiv \texttt{true} \iff M$ 停机。若存在**全可计算且完备**的 `conv`（对任意两项判定 $\equiv$），它即判定停机 ⇒ 矛盾。
推论：不存在全函数 `nf` 使 `nf t ≡ t` 且 `nf t` 无 βδι-redex（取 M 不停机时的 $\texttt{run}_M\,\texttt{zero}$：任何归约序列都不达范式）。故「两侧都 nf 再 `tm_eq`」**不是可计算策略**，只能是被 fuel 截断的部分函数；且截断不是判定（截断点两侧"相等"或"不等"都不成立）。

### 1.3 引擎自己已承认这一点
- 求值与合一共用一池：`UNIFY_FUEL = 4096`（`mod.rs:1102`）。δ（`force` 的 `Decl` 臂展开，`mod.rs:1527`）、ι（Match 臂选支，`1454`）、prim、投影都 `burn` 同一池；耗尽即置 `lossy_readback`（`1407-1409`/`1547-1549`）。
- `force` 针对 **decl 自引用**的唯一护栏是**裸自引用**检查：`e.val = Decl(自身名,[])` 且 spine 空 ⇒ 按中性返回（`mod.rs:1523-1524`）——另有 meta 展开环守卫（`1400-1406`），与 δ 无关。它只挡 `def p = p`；`def loop(n) = loop (succ n)` 的 `e.val` 是 `Lam`，δ 会展开到 fuel 尽。**可证伪预测 O5**：L13a 接受 `loop`（elaboration 无检查），求值 `loop zero` 烧尽 fuel 并 lossy；L13 参考也接受（Level A 允许构造器包裹的模式变量实参），同样不保证归一。

### 1.4 Theorem B-1 直接排除的「看起来能修」方案
| 方案 | 排除理由 | 本仓实测对应 |
|---|---|---|
| 入口/兜底全量 nf 两侧再比 | 需 total 且 ιδ-完备的 nf（Thm B-1），不存在 | §15.6 顶层读回兜底只吃掉两条假阴，仍剩 2158 vs 7030 |
| 预算/fuel 抬到"够大" | 对每个界 k，存在需 $>k$ 步的 witness（M 在第 $K\gg k$ 步停机）；对不 halt 者无界可用 | 预算 100k 下 `mm#5183`、**无 fuel 尾注**仍失败（§13.1） |
| `quote` 分支体改用真实表 | = 把 nf 局部化到分支体；递归 def 每层再展开 ⇒ 发散 | 实测**栈溢出**（§13） |
| 让 `quote` 同表/同余/幂等（stub 表、δ-free 重锚、`simpl_decl` 留规范值） | **表选择与缺失的规则正交**：stub 解释只做 β/ι、无 δ ⇒ stub-等式 $\subseteq$ 真等式，只能漏不能错，证不出一个「差 δ 步」的等式 | §16.6 三条消融判词**完全不变**（与推导一致） |
| 组合规则（compose/fixpoint） | 分配律是合法 ι-重写，但丢外层 `pending` 时**不健全**（自述 `unification.rs:1369-1373`）；且不产生缺失的证据 | `L13A_UNIFY_COMPOSE=1` 文案不变；`COMPOSE_MODE=fixpoint` 更早失败（`add_assoc` 不在作用域） |
| 放宽读回闸门（`always`/env 不等） | 闸门只决定"试不试"，规则本身仍不 ιδ-完备 | `READBACK_GATE=always` 只改文案，判词仍 Err（§16.2） |
⇒ 合法目标只剩 **sound + total + incomplete**，并把「算不出」与「确定不等」分档（本仓已有 `UnifyKind::{Absurd,Undecided,Fuel}` 与尾注 `(undecided: stuck-match comparison)`）。这正是 AGENTS.md「有界防护三条」的理论依据。

## 2 可判定片段：规则分层与三闸门映射

### 2.1 判定系统（值层、类型定向）
记 $v \mathrel{\doteq_A} w$ 为「在类型 A 上判定两值同义」。规则：
- **(R0 whnf)** 头部归约到弱头范式：β（`v_app` 的 Lam 臂）、**ι 规范化**（`eval_aux` 命中构造子）、δ（`force` 的 `Decl` 臂）、投影、prim。有界。
- **(R1 cong) 结构同余**：同头逐槽——Rigid 同级＋spine、Flex 同 meta＋spine、`Decl` 同名＋spine、`Obj` 同名、`Sum`/`SumCase` 同构造子、`Lam`/`Pi` 域余域、`Prim` 同名＋spine、字面量。
- **(R2 η)** 函数/积按 η 展开；match 只允许**严格 η**（每臂通配且体 = scrutinee，`unification.rs:1610-1620`）。
- **(R3 covering) 卡住项比较·有限型**：中性 $n:D$、$D$ **有限非递归归纳**（`Boolean`/enum/struct）⇒ $M\,n \doteq N\,n$ 当且仅当对每个构造子 $c$ 有 $M\,c \doteq N\,c$（实例上 ι 必触发 ⇒ 有限、完备）。**需要类型**。
- **(R4 guard) 卡住项比较·递归型**：`Nat`/`Vec` ⇒ 只在有**结构下降证书**（模式位置）时逐层展开；无证书不进。
- **(R5 designator)** 同 designator ⇒ 相等（§4）。
- **(R6 undecided)** 两侧中性且 R3/R4/R5 均不适用 ⇒ `Undecided`（**不得**落回 `Absurd`）。
- **(R7 absurd)** 不同刚性头/不同构造子/不同全局名 ⇒ 不等（唯一可报「确定不等」的档）。

### 2.2 分层与可判定性
| 层 | 内容 | 可判定性 | 完备性 |
|---|---|---|---|
| L−1 | 表示同一（`val_eq`/`env_eq`/`tm_eq`，`struct_eq.rs`，`EQ_BUDGET=20000:36`） | 可判定（有界） | 只在「两侧同一次推导」时完备（**内涵式**） |
| L0 | R0+R1（WHNF 同余） | 头部归约终止则可判定 | 该片段上完备 |
| L1 | R3（有限 covering） | 可判定 | **完备**（Boolean/enum/struct） |
| L2 | R4（guard 下降） | 有证书则可判定 | 该片段完备 |
| L3 | R2（η） | 可判定 | 完备 |
| L4 | R5（designator） | 可判定 | 只覆盖「同一 redex」 |
| L5 | R6 | 一定回答 | 不完备（诚实报 Undecided） |
L0–L3 合起来就是 dpm-nbe 那类「依赖模式匹配 + η」的可判定片段（前提是 SN）。本引擎比它大（无 SN ⇒ 必有 L5），故实现只能是「L0–L4 判等、其余 Undecided」，不可能是「全判」。

### 2.3 三条闸门 ↔ 规则半区（本轨核心诊断）
| 闸门 | 位置 | 对应规则 | 实现的半区 | 缺的半区 |
|---|---|---|---|---|
| 结构快路径 | `unification.rs:1439-1453` | R1(cong)/L−1 | **sound 半**：表示逐字相同 ⇒ 必然同义 | **denotation 半**：同余应对子项 modulo $\equiv$，而 `env`/存储分支体 `Tm` 不是等式意义上的可观测量 |
| 预算+读回 | `1515-1518`（先烧 `MATCH_CMP_BUDGET`）、`1527-1536`（`quote` 两侧+`tm_eq`+`lossy` 守卫） | R0 +「同向展开到同深度」 | **sound 半**：正解可靠（`lossy` 时放弃） | **ιδ-完备半**：`quote` 分支体用 `simpl_decl` 存根表（`mod.rs:2508-2519`、`2717-2734`），δ 被禁用 ⇒ 只证 stub-等式 |
| 慢路径 | `1540-1604`：scrutinee → 逐臂在 fresh rigid 下用存根表重求值（`1555`/`1573-1574`）→ pending | R3/R4（covering/descent） | **sound 半**：每步都是同余的合法前提 | **guard + assume + type**：无测度（不终止）、无 designator（不闭合）、无类型（不能有限枚举；`unify` 签名无类型参数 `1024-1032`） |
| 单侧 Match | `1610-1620` | R2（严格 η） | 正确 | 无（补宽了即不健全） |
> 闸门 2 正解可靠还有一个前提：`quote` 在值域上**单射**（相同读回 ⇒ 相同值）。这与 `quote` 的**完备性**是两件事——缺的是后者（canonicity/ιδ-完备），不是前者。
⇒ 缺的正是 **(i) R5 designator 对齐、(ii) R0 的完备半（分支体内的 ιδ）、(iii) R4 的 guard、(iv) R3 需要的类型信息**。四者都不是「加特判」：R5 是一条新等式规则（§4 给 soundness），其余是把已有规则用对位置。

### 2.4 关键事实：实测 witness 在 L0/L1 就可判
§16.4 的最后差异是 `case true => Boolean::false` vs `case true => match (match false {…}) {…}`。Boolean 的 case 树非空、模式非嵌套 ⇒ `eval_aux` 对 `false` **必命中**（选支不需要 δ；只要 `typ` 归一到 `Sum`，§12 已修）；无论该残式是 §16.4 读法的 `not (not false)`（`not` 见 `src/prelude/core/bool.typort:24-28`）还是文本所示的两层恒等 match，链长都只有 1–2 步、实参是构造子且 `typ` 可归一到 `Sum` ⇒ 该 ιδ 链**终止**。故这一对属于 R0（甚至 R3），**不属于不可判定界**。
这与 §16.5 的实测相容：`force` 的 Match 臂 161 次合法卡住去重后只有嵌套模式 `[zero|succ(zero)|succ(succ(tail))]`，**没有** Boolean 上的这个形态 ⇒ 那个残式必然是在**未经 force 的位置**被读取/物化的（见 O1）。意义：不可判定性解释的是「类」，不解释这个 witness；用 Thm B-1 为 witness 开脱是错的，用 witness 断言「只修一处就够」也是错的。

### 2.5 一个结构性前提：`unify` 是**无类型**的
`unify(decl, l, cxt, t, u, spec)`（`unification.rs:1024-1032`）不带类型 A，而 R3（有限 covering）与 R4（guard）都需要 $D$ 的构造子集合与结构。当前唯一可得的「类型」是 `SumCase.typ` 与 `cxt` 的局部类型——只覆盖「已经是构造子」的值，覆盖不到**中性** scrutinee（正是卡住比较的对象）。故 L1/L2 落地的前提是判定按「值 + 类型」成对工作（或在卡住 match 处保留 scrutinee 类型）。这不是性能问题，是规则能否写出来的问题。

## 3 为什么「只差一步」不能靠更深的比较解决

### 3.1 两条候选，各自死在哪
- **同向展开**（两侧各自 nf 到不动点再比）：死在 Thm B-1；实例化即 §16.6-1 的栈溢出。
- **互相同步展开**（A 展开 k 步、B 展开 k 步，逐步比）：必须知道两侧在同一**位置**上各欠几步。**这个偏移不是常量而是位置的函数**：一侧的分支体在 `simpl_decl` 存根表下重求值（δ 冻结，`mod.rs:2508`），另一侧在真实表下已展开并**物化进存储的 `Tm`**（重锚往返）。同一棵树里有的位置折叠、有的展开（§16.4 的读回文本正是「逐位置」差），故「同步」必须逐位置猜偏移——相当于先知道两侧范式，循环。

### 3.2 不收敛的机制：每层产生**新鲜**的对
被比较的一侧是递归全局在**中性**实参上的残式（`vec_adder ci a b`，`examples/adder_proof.typort:61-71`；`pow2 n`，`:36-40`）。逐分支重求值每下潜一层就构造**新的**卡住 match：fresh rigid 层级是 `l + bind_count`（`unification.rs:1568-1572`），捕获 `env` 逐层变长（§15.3 实测 203→207、`l` 每周期 +4），实参变成 `project(a,"arest")` 这样的**新中性**。于是 $(M_k,M_k') \neq (M_j,M_j')$（$k\neq j$，按指针/值同一性），既无环可检测，也无测度可用——引擎拿到的是**值**不是类型，`unify` 连类型参数都没有，无从知道 `arest` 在 `a` 的结构里更小。**这是生产性发散**：每步都产生新对 ⇒ 任何有界的「更深/更同步」都只能把发散截断成 `Undecided`。
§13.1 正是这条论断：预算 10 万后下潜 **5183 层**、**没有 fuel 尾注** ⇒「逐分支重求值本身在不收敛地下钻」。

### 3.3 代价上界（为什么「深度」不是可调参数）
- `double n = n + n`（`src/prelude/core/nat.typort:227`），而 `pow2 (succ m) = double (pow2 m)`（`adder_proof:39`）⇒ 每次 δ 展开把递归调用**复制成两份**；不共享工作则深度 $k$ 处最多 $2^k$ 个对。`vec_adder` 每层还要再展开 `full_adder`（`:46`，每侧 3 个布尔运算）与 `to_nat`（`:52-56`）。
- 共享只能靠**同一内容**的 memo；孪生的 `conv.memo` 是 `(u64,u64)` **指针**级（`bump_spine_iter/unify.rs:55-56,634`），对新鲜对无效 ⇒ 孪生即使有 memo 也不会闭合这类漂移（它通过 `adder_proof` 是 T-D 的解释：其精化不产生两份副本）。
**可证伪观测 O3**：若深度是欠缺量，预算 100k + fuel 20M 应使 `prefix_20` 收敛；实测 `mm#5183` 且无 fuel 尾注 ⇒ 否。

## 4 provenance：形式化、soundness 与覆盖边界

### 4.1 设计子（designator）与规则
**定义** designator $d=(f,\vec\sigma,p,\vec u)$：$f$ 全局名；$\vec\sigma$ 已收实参（值 spine）；$p$ 进入 $f$ **源体**的臂路径（`BranchIdx*`）；$\vec u$ 卡住期累积的应用实参。**指称** $\lbag d\rbag = (b_f|_p)[\vec\sigma]\,\vec u$（$b_f$ 为 $f$ 的体，$p$ 处子项，$\sigma$ 替换形参；臂模式变量由 $\sigma$ 唯一确定 ⇒ $d$ 闭合）。`tag(v)=d` 表示「$v$ 是 $\lbag d\rbag$ 的残式」。
**(R5 PROV)** 若 `tag(v)=d`、`tag(w)=d'`，且 $f$ 与 $f'$ 相同、$p$ 与 $p'$ 相同、$|\vec u|=|\vec u'|$、$\vec\sigma \eqsim \vec\sigma'$（逐点，$\eqsim\ \subseteq\ \equiv$ 且可判定）、$\vec u \eqsim \vec u'$，则 $v \doteq w\ \text{Ok}$。

**定理 B-2（sound）** 在 (I1)–(I5) 下 R5 的每次 `Ok` 都是真等式。
*证明草图*：由 **(I2) 标签不变量** $\text{tag}(v)=d \Rightarrow v \equiv \lbag d\rbag$（$w$ 同理）；由 $\lbag\cdot\rbag$ **是设计子的函数**（同一 $d$ 决定同一项）与**应用/替换的同余**（$\vec\sigma \eqsim \vec\sigma' \Rightarrow f\,\vec\sigma \equiv f\,\vec\sigma'$）得 $\lbag d\rbag = \lbag d'\rbag$；于是 $v \equiv \lbag d\rbag = \lbag d'\rbag \equiv w$（对称+传递）。◻
**要点：本规则不需要 confluence、强归一、eval 确定性**——两侧是**同一个项**的残式，「共同归约目标」由构造给出。代价是把这些以不变量形式前置：
- **(I1) 全局环境在比较期间固定**：同一 $d$ 不能指称两个体。`Decls` 版本化、`simpl_decl_cached` 按 `Decls::ver` 缓存（`mod.rs:2740-2749`）；若 L12 typeclass 的 **Val 级重写**在比较中途改写条目，标签跨时间失效。这**就是**「$f$ 确定性」的落点。
- **(I2) 标签只在 δ-unfold 的单一 chokepoint 产生**（`force` 的 `Decl` 臂，`mod.rs:1507-1531`），且 $\forall$ 路径 $\text{tag}(v)=d \Rightarrow v \equiv \lbag d\rbag$。**折叠类操作一律不得造标签**：`collapse_stuck_match`、`compose_case_trees`、`lookup_function_by_cases` 式「按 case 树形状反查」（`mod.rs:3786-3803`，只比模式不比体）——它们是 δ 的逆，不是 $\equiv$ 的推论。
- **(I3) 一切值操作要么保 $\equiv$、要么丢弃标签**：`frcs`/`VSub` 推入是替换、保 $\equiv$，可继承；`quote→eval` 重锚只有**同表**时才保 $\equiv$，跨表（真表→存根表）**不得**继承。
- **(I4) $\eqsim$ 可靠且终止**：$\eqsim\ \subseteq\ \equiv$，且不得回调 Match×Match 慢路径（否则把发散引回来）；用有界结构比较（`struct_eq` 级）即可。这是「spine 判等的终止性」的落点。
- **(I5) 求解场合禁用**：`spec ≠ None` 时不得启用 R5（沿用既有同名规则纪律 `unification.rs:1064-1065`：捷径 = 绕过求解器把「判不出」当「相等」，泄漏用例 D1）。

### 4.2 与已有实现的关系：这不是新发明，而是下沉
本仓**已有一条 provenance 规则**：`unification.rs:1057-1081`「同名全局调用的结构判等」——两侧都是 `Val::Decl(a,\cdot)`、同名、spine 合一（`spec=None`）⇒ Ok。它的前提是**调用身份还在**，而代码注释自己写了病因：`force` 会把 `Decl` 展开成**匿名** `Match`，**调用身份随之丢失**（`:1061-1062`）。⇒ R5 = **把已有调用身份规则下沉到 Match 层**：在 δ-unfold 点挂 $d$，随 `force/frcs` 传播，`quote`/`struct_eq` 忽略它。
与 §13 第 2 条的区别必须说清：§13 的 `id` 是**创建事件 id**（两份副本当然不同，救不了漂移）；$d$ 是**指称身份**（两份副本本来就相同，正是漂移解法）。前者要求「同一次创建」，后者要求「同一个 redex」。

### 4.3 覆盖边界（为什么它不是终局）
R5 只判「**同一个 redex 的两个残式**」。不覆盖：
(a) **残式 vs 它的 ι-正规形**：§16.4 的 A 侧 `false` 是 B 侧残式的 ι-收缩（不同 designator，B 有 $d$、A 没有）⇒ R5 不触发，要靠 **R0 的完备半**（而它在 Boolean 上可判，§2.4）。
(b) 两个 designator 指称相等（δ-别名、`let` 两条路径、外延相等）⇒ 需 R4/更深，最终落 L5。
(c) 同一 $f$、spine 只是**可合一**而非相等（`?m` vs `zero`）⇒ R5 故意不触发（求解场合另论）。
(d) 值被部分消费后（已选臂、已应用 pending）若 $d$ 未带 $p/\vec u$ ⇒ 指称不再是原 redex ⇒ 必须丢弃标签，不得猜。
⇒ **终局方案是分层四步，R5 只是第二层**：
**S1** 比较入口做**完备 WHNF**：只允许 **guarded δ**（scrutinee 构造子头且递归实参是模式下降）与 ι，其余冻结（替换「整棵分支体一律存根表」这个粗粒度开关）；
**S2** R5 designator 对齐，闭合「同一 redex 不同展开深度」；
**S3** R4 有 guard 的逐层下降，只在可证测度内；
**S4** 其余 `Undecided`（保留 `note_unify_kind`；按 §17.1 判据删掉变成死代码的 `MATCH_CMP_BUDGET`/读回闸门）。
**可证伪预测 O4**：只加 R5 时 `prefix_20` 仍 Err（(a) 类对 R5 无效），Err 位置会前移/变形；R5+S1 后应 Ok。若只加 R5 即 Ok，则 §16.4 的差异其实落在同一 designator（我的覆盖分析错）。

### 4.4 标签怎么生成才不伪造
最小实现：在 `force` 的 `Decl` 臂展开处（`mod.rs:1527`）挂 $d=(f,\vec\sigma,[],[])$；每次 ι 选臂由该臂结果继承并把 index 追加到 $p$；每次 pending 应用把实参追加到 $\vec u$；`frcs` 包裹 `VSub` 时把 $\vec\sigma$ 一并包裹（不物化）；`quote`/`struct_eq`/`rename` 忽略 $d$（证明无关元数据，不入 Tm 表示）。算不出 $d$ 的路径就**不挂**——缺标签只丢完备性。**禁止**在 `collapse_stuck_match`/`compose_case_trees`/跨表重锚里「补算」：那些点是 δ 的逆，补算即伪造（违反 I2/I3）。

## 5 soundness 还是 completeness？修它引入什么风险

### 5.1 定性
**是 completeness 缺口，不是 soundness 缺口。** 三闸门只在**正解**时 `return Ok(())`，读回有 `lossy` 守卫（`1527-1535`）；`Undecided`/`Absurd` 已分档（`1516`、`1551`、`1565`、`1590`、`1618`），尾注 `(undecided: stuck-match comparison)`。即：**它把真等式报成「判不出」，但没有把假等式报成「相等」**。§15.5 的错误文案自相矛盾（打印用的规范化器认为两侧相同，`unify` 却说判不出）不是 soundness 矛盾，而是**两套规则集不一致**的 completeness 症状。
边界要说精确：**witness 在可判定片段内**（§2.4），所以它甚至不是「不可判定的代价」，而是「规则没被用/代表层把残式烘焙进值」；其余 74 对是否都在片段内，要靠 §6-O1 的分类插桩回答。

### 5.2 修它的风险（三类错误修法）
1. **只比 $f$ 名 / 创建 id / case 树形状**：会判等不同 spine、不同 $p$、不同体的值（`x ++ y ≟ x ++ z`、`succ zero ≟ succ (succ zero)`）⇒ **破坏 soundness**。必须 (I2)+(I4)。
2. **在 `spec≠None` 的求解场合启用 R5**：绕过求解器把「判不出」当「相等」（已有泄漏用例 D1 的教训，`1064-1065`）⇒ 必须 (I5)。
3. **把折叠/组合当成 $\equiv$-保持**：折叠是 δ 的逆；`compose` 丢外层 `pending` 已被实测证明能把闭合假定理判真（`unification.rs:1369-1373` 与 `tests/l13a_compose_regression.rs::stuck_match_pending_args_are_not_dropped`）⇒ 必须 (I2)。
正确实现下 **R5 是 fail-closed 的**：标签缺失/不匹配只是判不出（丢完备性），绝不新增等式 ⇒ **不引入 soundness 风险**。这满足 AGENTS.md「有界防护三条」：失败诚实分档、边界写进文档、有回归钉。

## 6 可证伪观测清单
| # | 若推导成立，观测上必然 X | 现在是 Y | 结论/动作 |
|---|---|---|---|
| O1 | §16.4 的 B 侧值必经 `force`；构造子头 Boolean 非嵌套 match 必被 `eval_aux` 选中 ⇒ 读回文本**不该**出现未归约的 `match false {…}` | 出现了，且 §16.5 的 161 次 force-卡住去重后无此形态 ⇒ 该残式在**未经 force 的位置**被读取/物化，或 `eval_aux` 在 `mod.rs:2197` 的 `None` 分支上选中失败（§12 类缺陷复发） | 给 `eval` 的 Match 臂（`mod.rs:2191-2211`，当前**无**插桩）与 `quote` 分支体重求值点打标，按 (a) 未经 force / (b) 选中失败二分；两者都在可判定片段内 |
| O2 | 表选择与缺失规则正交 ⇒ §16.6 消融**不改变判词** | 三条消融判词不变 | 与推导一致：不要再在「选哪张表」上花预算 |
| O3 | 深度不是欠缺量 ⇒ 抬预算不收敛 | `mm#5183`、无 fuel 尾注（§13.1） | 与推导一致：排除「更深/同步」 |
| O4 | 只加 R5 时 `prefix_20` 仍 Err（(a) 类）；R5+S1 时应 Ok | 未实现，可检验 | 采纳前必须过 §17.1 判据（`prefix_20` Ok、`prefix_19` Ok、`adder_proof` Ok、闭合假定理守卫绿） |
| O5 | L13a 无终止检查 ⇒ 接受非结构递归 `loop`，求值烧 fuel 并 lossy；L13 参考 Level A 亦不健全（允许 `bad (succ k)`） | 代码面已证（`cli.rs:233-235`、`termination.rs:5/17/30-40`、`src/L13a_hybrid` 无 `check_def_termination`） | 排除「先 nf」路线；两引擎都不在 SN 片段 |

### 一句话
> 缺陷是 **completeness**（且实测 witness 落在可判定片段内）；正确修法是「**分层判定**：guarded-WHNF + designator 对齐 + 有 guard 的下降 + 其余 Undecided」，而不是更深、更久、更松地比较。
