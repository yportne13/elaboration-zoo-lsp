# T-C：Val::Match 的实现考古 —— 每个创建点、每条副本路径、以及 2197 号静默站点

> 角度：代码考古（不是抽象理论）。全部行号对当前 HEAD 的 `src/L13a_hybrid/` 与
> `src/L13_namespace/`。源码只读，未改动任何 `src/`、`tests/`。
> 证据来自本仓已有 trace（`target/tmp/rbA.txt` / `rbB.txt` / `rb_stderr.txt`，75 次读回），
> 以及 `docs/wip/l13a-msd-team/COMPARE-L13-vs-L13a-2026-12-10.md` §14.4 / §16.4。

---

## 0. 结论（先给一句话根因）

\[
\boxed{\text{两份副本的差别不是「求值了几次」，而是「由哪个求值器物化」：real 表 vs }\texttt{simpl\_decl}\text{ 存根表。}}
\]

`Val::Match` 的分支体是**裸 `Tm`**（`mod.rs:593`），每次比较/读回都要用一张被调用方选定的
decl 表**重新求值**；而 `simpl_decl`（`mod.rs:2717-2734`）把**所有非 `Val::Sum` 全局值**换成
中性 `Val::Decl(k, [])`——这包括`elaboration.rs:511-561` 登记的**构造子条目**（nullary 构造子的
值就是 `Val::SumCase`，n-ary 的是 `Val::Lam(...→SumCase)`）。于是同一个臂体
`Tm::Decl("false")`（源码裸名构造子，见 `elaboration.rs:557-561` 的裸名别名）在 real 表下
求值出 `Val::SumCase{Boolean,false}`、在 declb 下求值出中性 `Val::Decl("false")`；后者所在的
外层 match 永远选不中、也永远不会再归约。两份副本因此永久停在「SumCase 态」与
「卡在 `Decl(ctor)` 的 match 态」。

**二选一：是 (a)**（同一 denotation 被物化成两份展开态），但必须给 (a) 加限定：
不是「同一个值被复制后各自求值」，而是 **同一份源码 denotation 经过两个不同求值器
（real / declb）各物化一次**，且 `eval` 的 2197 号分支把一次「选不中」的结果**固化成值**。
(b)（两个不同来源被误判应相等）被 §4 的三条证据排除。

---

## 1. `Val::Match` 的全部创建站点（`src/L13a_hybrid/`）

约定：`env` = 捕获环境；`cases` = `Rc<Vec<(PatternDetail, Tm)>>`；「表」= 求值分支体/scrutinee
用的 decl 表。**没有站点把分支体存成闭包**——全部是「裸 Tm + 捕获 env」。

| # | 站点 | 行号 | env 来自 | 分支体 Tm 来源 | 表 |
|---|---|---|---|---|---|
| 1 | `eval` `Tm::Match`（scrutinee 已是 `SumCase`，`eval_aux` 选不中 ⇒ **静默 Match**） | `mod.rs:2194-2203`（构造在 **2197**） | 当前 `eval` 的 `env.clone()`（**非**被匹配值的 env） | `Rc::new(cases.clone())`：**该 `Tm::Match` 节点的源码臂体** | 调用 `eval` 时传的 `decl`（可能是 declb） |
| 2 | `eval` `Tm::Match`（scrutinee neutral） | `mod.rs:2205-2209` | 同上 | 同上 | 同上 |
| 3 | `force` Match 臂，scrutinee 已是构造子、`eval_aux` 命中后**选中**分支 | `mod.rs:1453-1502`（`eval_aux` 1458，`eval` 1463） | 原值 env | 选中的源码臂体，real 表求值后直接返回**值**（不是新 Match） | **real**（调用方传入的 `decl`） |
| 4 | `force` Match 臂，Eager compose（默认关） | `mod.rs:1440-1451`（构造 1446-1448） | **内层 match** 的 env | `compose_case_trees(inner_cs, cases)` ⇒ 新 Tm | 调用方 `decl` |
| 5 | `force` Match 臂，选中分支后又卡住、再 compose 一层（默认关） | `mod.rs:1486-1499`（构造 1494-1497） | 新值内层 match 的 env | `compose_case_trees(inner_cs, cases_in)` ⇒ 新 Tm | 调用方 `decl` |
| 6 | `force` Match 臂，仍是卡住（重抛） | `mod.rs:1505` | 原 env | **共享原 `cases` Rc** | 调用方 `decl` |
| 7 | `frcs`（σ 推进到 Match） | `mod.rs:1677-1688`（构造 1679-1687） | `frcs_env(sub, env)`：逐槽 `Val::VSub(v,σ)` | **共享原 `cases` Rc**（只 move） | 随后 `self.force(decl, …)`，即调用方 decl |
| 8 | `v_app`（卡住 match 收实参） | `mod.rs:2061-2064` | 原 env | **共享原 `cases` Rc** | 无（纯值构造） |
| 9 | `quote` Match 臂（**只产 Tm，不产值**） | `mod.rs:2502-2530`（`declb` 2508；fresh rigid 2513；`eval(declb)` 2514；`quote(declb)` 2519） | 原 env + `bind_count` 个 `vvar(l+i)` | **重新求值后 quote 出的 Tm**（被 `declb` 规范化过一次） | 分支体 **declb**；scrutinee/pending **real**（2526、2527-2529） |
| 10 | `rename` Match 臂（只产 Tm，供 meta 解） | `unification.rs:650-681`（`eval(declb)` 671） | `env.clone()` + 每臂 lift | 重新求值 + rename 出的 Tm | 分支体 **declb**；scrutinee **real**（653） |
| 11 | `unify` Match×Match 读回（只产 Tm 就地比较，不持久） | `unification.rs:1529-1536` | 原 env/cases | 交给 `quote`（同上第 9 条） | 顶层 real，分支体 declb |
| 12 | 实验性 fixpoint / compose 折叠 | `unification.rs:1340-1351`、`1691-1705` | 内层 match env | `compose_case_trees` ⇒ 新 Tm | 调用方 decl |
| 13 | 显示层（不产值） | `shape.rs:41-52`、`observe.rs:59-111`、`pretty` | 只读 | 只读 | — |

要点：
- **只有第 1 条会在「scrutinee 已经是构造子值」时仍建 `Val::Match`**。它违反
  `mod.rs:589-593` 明写的不变式（「scrutinee 不是构造子值」），而 `force` 的 Match 臂探针
  （lead 实测 161 次）看不到它——探针只在 `force` 重试时触发，这个值可能再没被 force 过。
- 分支体来源只有三种：**(i) 源码 Tm**（1、2、3、8），**(ii) 共享 Rc**（5、6、7、8），
  **(iii) 被 declb 重写过的 Tm / 由 `compose_case_trees` 新拼的 Tm**（4、5、9、10、12）。
  两份副本的差异必然来自 (i)↔(iii) 或两边 (iii) 的折叠代数不同。

---

## 2. 复制/重建路径：谁能让两份副本的分支体处于不同展开态

| 路径 | 是否共享 `cases` Rc | 能改变分支体吗 | 能改变 env 吗 | 产生「不同展开态」的必要条件 |
|---|---|---|---|---|
| `frcs`（σ 包裹，`mod.rs:1677-1688`） | **是**（move 同一 `Rc`） | 否 | 是：逐槽 `VSub` | 同一 match 一份被 σ 包、一份没有；且两者都被比较。入口 `force` 会解 VSub，**只有 fuel=0 / meta 环守卫命中时才残留**（`mod.rs:1400-1409`、`1545-1549`；lossy_readback 标记这些窗口） |
| `v_app` pending 追加（2061-2064） | 是 | 否 | 否（只加 pending） | pending 顺序/数目不同。quote 把 pending 摊成 `Tm::App` 链（2527-2529），eval 再收回 pending，**顺序保持**，所以 quote→eval 往返本身不制造差异 |
| `eval` of `Tm::Match`（2191-2211） | 否（`cases.clone()` 深拷） | 否（原样复制 Tm），但**逐次求值** | 是（当前 env） | 两个 `Val::Match` 分别由 **不同代** 的 `Tm::Match` 节点 eval 出来：一个是源码臂体，另一个是 quote/rename 产出的「已规范化臂体」 |
| `quote` → 再 `eval` 往返（2502-2530 → 2191） | 否 | **是**：臂体在 declb 下重求值后被 quote，得到的是 declb 意义下的规范形 Tm | 否（捕获 env 原样带入） | 这个 Tm 之后被 `eval` 回值（reanchor / meta 解 / trait_wrap）。**这是「同一 denotation 两个 Tm 形态」的唯一生产性来源**；条件 = 另一份副本没有经过同一次往返 |
| `rename` → `lams` → `eval`（`unification.rs:650-681, 744-746`） | 否 | **是**（同上，且 rename 再改名） | 否 | **每一个 meta 解都会走这里**：解值里的卡住 match 被 declb 规范化后烘进解 Tm，再 `eval` 成解值。另一份直接 eval 的副本就与它不同代 |
| `compose_case_trees`（`mod.rs:3712-3727`） | 否（新 `Vec`） | **是**：外层臂体被 `shift_tm` + 包成 `Tm::Match(b1, shifted_outer)` | 是（取内层 env） | 两侧折叠层数不同（一侧已组合、一侧未组合）。默认三处开关全关（`FORCE_COMPOSE_MODE` 2950、`COMPOSE_FIXPOINT` 2973、`L13A_UNIFY_COMPOSE` 1377-1378），所以**默认跑不到** |
| `typeclass.rs:362-373` `vals_eq_ground` | — | **不比分支体**（只比 scrutinee/env 长度/pattern） | — | 这是类型类实例匹配里的独立健全性缺口：注释说「分支体共享 Rc 指针即可靠判同源」，实现却连指针都没比。**与本 bug 无关，但不要再在别处引用它当判等依据** |

跨表事实（关键）：
```
                                          eval_real(Tm::Decl("false")) = Val::SumCase{Boolean,false}
Tm::Decl("false")  ──┬─ eval_declb(Tm::Decl("false")) = Val::Decl("false",[])      （simpl_decl:2721-2724）
                     └─ quote_declb( ... ) = Tm::Decl("false")   → 打印 "false"
quote_declb(Val::SumCase{Boolean,false}) = Tm::SumCase{typ:Tm::Sum, "false"} → 打印 "Boolean::false"
```
因此 `eval_declb` **不是** Tm 上的同余：它把「构造子」与「同名全局」压成同一中性形态，
`Tm::Decl("false")` 与 `Tm::SumCase(Boolean,false)` 在 real 表下同义、在 declb 下不同义；
而 match 的可归约性恰恰取决于「scrutinee 是否被识别为构造子」（`eval_aux_arm` 的
`force(typ)==Sum` 门，`pattern_match.rs:897-900`）。两者一旦分家，
`match false { case false => … }` 就**永远**停在 declb 里。

---

## 3. 2197 号站点是否就是 §16.4 那个残式的来源？（含一处需要一锤定音的张力）

- **内层 `match false { case false => false; case true => true }`**：唯一「在构造子上建 Match」
  的站点是 `mod.rs:2194-2203`。其触发 = `eval` 已把 scrutinee force 成 `Val::SumCase`，
  而 `eval_aux` 返回 `None`。对 Boolean 两个 nullary 臂，`eval_aux` 返回 None 只可能因为
  `eval_aux_arm` 的 `force(typ)` 失败（fuel=0 时 `frcs` 原样返回 `VSub` ⇒ 不是 `Sum`；
  或 typ 被物化成 `Decl`），或子模式数不匹配。**这是唯一能解释「scrutinee 是构造子却卡住」的
  代码路径**；只要该值不被 force 重试，它就永久卡住。
- **外层卡住是合法的**：外层 scrutinee 是内层 Match（非构造子），`force` 的 SumCase 分支
  不会触发，`Val::Match` 在此是正确形态。
- ⚠ **表示层张力（必须实测）**：`quote` 的 SumCase 臂（`mod.rs:2488-2501` → `pretty.rs:210-241`
  + `sum_head_name` `pretty.rs:275-282`）对 `Val::SumCase` 的 scrutinee 打印的是
  `Boolean::false`，**不是** `false`。而 `rbB.txt` 的内层 scrutinee 逐字是 `false`
  （裸名，且它的臂体是裸 `false`/`true`——这正是 `Val::Decl` 的 quote 像）。所以：
  **要么内层不是 2197 造的（而是 declb 里 eval 冻出来的 `Val::Decl("false")`），要么 lead 看到
  的是值级 `SumCase` 而 rbB 文本来自另一次 declb 重物化。** 这不是修辞分歧，见 §4 的 C2 探针：
  打印 scrutinee 的 tag（`SumCase`/`Decl`/`Rigid`/`Match`）即可二分。**我倾向后者：
  文本里的 `false` 是 declb 物化痕迹，不是 2197 的 SumCase。**

---

## 4. 最小、可证伪的插桩方案（不改源码，只给方案）

目标键（全部是 O(1) 可得的指针/长度，无需改 `Val` 布局）：

```
K1 = (Rc::as_ptr(cases) as usize, cases.len())          // case-tree 身份
K2 = (Rc::as_ptr(scrutinee) as usize, tag(scrutinee))    // tag ∈ {SumCase(ctor), Decl(name), Rigid, Flex, Match(K1')}
K3 = (env.len(), hash(slot_ptr[i], tag(slot_value[i])) )  // 捕获 env 指纹（槽位顺序固定）
K4 = per-branch: (tm_hash(body), count_of(Tm::Decl(ctor)) in body, count_of(Tm::SumCase) in body)
MID = 单调递增 u64，在 1/2/3/7/8/12 每个构造点分配；4/5/9/10 在 compose/quote 处记 parent MID
```

探针（伪代码）：

```
// C1：2197 站点（唯一必须新增的探针）
if let Val::SumCase{..} = &val {
    if eval_aux(...) == None {
        log!("[m2197] mid={new_mid} cases={K1} scrut_tag=SumCase({ctor}) env={K3} typ_tag={tag(typ)} fuel={fuel}");
        // 并把 new_mid 存进该 Match 的旁路表（side table，按 Rc::as_ptr 索引）
    }
}
// C2：quote 的 Match 臂（两侧各打一次，在 tm_eq 之前）
log!("[q] side={A|B} mid={side_table.get(ptr)} cases={K1} scrut_tag={K2.tag} env={K3} body_fp={K4}");
// C3：`unify` Match×Match 每次读回/slow-path 分支体比较前，对 (cases1,cases2) 做
//     structural diff：沿相同结构路径找第一个 tag 不同的叶子，报 (path, tagL, tagR, midL, midR)
```

**报告出现什么才算假设成立 / 被否证**（每行都是可判定的）：

| 观测 | 判定 |
|---|---|
| C1 日志里出现一个 `mid`，且 C2 里 B 侧内层 match 的 mid 与之相同 | 2197 是残式来源（lead 的假设成立）；且 `scrut_tag` 必为 `SumCase` |
| C2 的 `scrut_tag` 在 8 个叶位上 A=`SumCase`、B=`Decl("false")` 或 `Match` | **§2 的「两个求值器物化」机制成立**（(a) 成立），且 B 是 declb 产物 |
| C3 的 8 个分歧点全部是「A=`SumCase` / B=卡住 match」，其余路径逐字相同 | 同一 denotation、两份展开态（(a)），不是 (b) |
| C3 显示两侧的 `case` 骨架（pattern 树）不同 | 是 (b)：两个不同来源，此时失败是**诚实**的（Undecided 正确） |
| `cases1`/`cases2` 的 `tm_hash` 只差「Tm::Decl(ctor) vs Tm::SumCase」这 8 处 | 直接证明 declb 在**物化**阶段丢了构造子身份 |

**最小化运行代价**：只跑一次 `l13a check target/tmp/prefix_20.typort --prelude`（35–40 s），
用 `TYPORT_*`/新建 `L13A_MID_DUMP` 环境变量控制输出；不需要改判等逻辑。

---

## 5. 二选一的证据（(a) 而不是 (b)）

1. **同骨架、只差归约**：`rbA.txt`(1813 字符) 与 `rbB.txt`(2541 字符) 逐字节只有 **8 处**替换
   （我用脚本对拍：A 侧 8 个 `Boolean::false`，B 侧 8 个 `match false { case false => false; case true => true }`；
   其余上下文逐字相同）。若 (b) 成立（两个不同来源），差异不会呈「同一位置换一个构造子值 ↔
   同义 redex」的整齐 8 对。
2. **§14.4 实测**：快路径 miss 的直接原因是捕获 env 的 slot0 不等，而两侧 slot0 浅形态完全相同
   （`Match(scrut=Rigid(254),env8,arms2,pend0)`）⇒ 差异在**存储分支体 Tm**（`cases` 的 `Rc`
   指针不同、`tm_eq` 不等）。这正是「同一 match 树的两代物化」，不是两个不同函数。
3. **失败点的归一性质**：合法复现只差 `vec_adder_correct` 一条（prefix_19 两引擎 Ok，
   prefix_20 只有 L13a Err），且 B 的残式在**源码里不存在**（`grep "match false"`
   `examples/adder_proof.typort` 无命中；该文件也没有 `not`/`and`/`or` 的本地定义，Boolean 运算
   全来自 prelude 实例体）⇒ 它只能由某个**非源码的物化器**产生：即 declb 重求值 / 2197 固化。
4. **为什么不是「求值次数不同」**：(a) 的通常读法「同一值复制后各自求值」在这里也不成立——
   `frcs`、`v_app`、`force` 重抛、`compose` 都共享同一 `cases` `Rc`，**不会**改变分支体；
   真正改变分支体的只有经过 **quote/rename（declb）→ eval** 的那条往返。换句话说，
   副本的「展开态」在**物化时刻**就被写死，之后 refold 多少次都不会收敛——这与
   §16.2 的旋钮矩阵（always/budget/fuel/compose 全部无效）严格一致。

**结论**：(a)，且根因收窄为：**`simpl_decl` 对构造子不是同余 + `quote`/`rename` 用它把臂体
物化成持久 Tm（2197 是同一病灶的「值级固化」形态）**。健全性没有被破坏（没有把不等判成相等），
破坏的是**完备性**：判不出应报 Undecided（当前 `unify_catch` 已分档，`mod.rs:2560-2565`），
但根因不是「预算/闸门」，所以放松闸门不可能修好。

---

## 6. 修法方向（设计级；不接受特判/加预算/放闸门）

- **F1（治 2197 的静默固化）**：`eval` 在 scrutinee 已是 `SumCase` 而 `eval_aux` 选不中时，
  不得返回一个「看上去像卡住 match」的值。两条合法出口：(i) 若这是构造子身份/typ 门的不变量
  违例，修那个门（`pattern_match.rs:897-900`）本身；(ii) 若只是暂时判不出（fuel/typ 未展开），
  把原因记进 `Val::Match` 的显式状态并让 `force`/`quote` 重试，而不是烤成一个永不重试的值。
  对照：L13 孪生在**同一点直接 panic**（`bump_spine_iter/eval.rs:369-371` 注释
  「SumCase + eval_aux 命中给分支体（None 即 panic）」），说明该情形在 L13 是不可达的；
  L13a 把它变成可静默构造，正是分歧点之一。
- **F2（治 declb 非同余）**：`simpl_decl` 只应中性化「可能递归展开的 def」，**不应中性化
  构造子**（自由代数，无展开环）。判定入口：`DeclEntry.ty` 归一后是 `Val::Sum` 且
  `val` 是 `SumCase` 或 `Lam(clo.body 为 SumCase)`。这不是特判：它把 δ-free 从「全部全局」
  收窄到「递归 def」，恢复 quote/rename 在构造子上的同余性。
  （注：§16.6.3 只保留 `Val::SumCase` 失败过，但 n-ary 构造子是 `Lam`，且若中性已进入
  **捕获 env** 则任何表都救不回——所以 F2 必须配 F3 才闭合。）
- **F3（治两份物化）**：`Val::Match` 增 provenance = `(def 名, 已收 spine, 物化表种类)`；
  比较时「同 provenance + env 逐槽 denot 等价」是**充分条件**可短路；不同 provenance 才走
  逐分支重求值。等价判定一律用 **real 表**求值分支体（declb 只留作显示），因为 declb 不是同余。
  代价：递归 def 的分支体比较需要**终止性证据或守卫**，否则会发散。注意别高估孪生：
  L13 有 Level A 检查（`src/L13_namespace/elaboration.rs:182 check_def_termination`、
  `bump_spine_iter/termination.rs`、`termination_check_tests.rs`），但该检查**自标不健全**
  （`bump_spine_iter/termination.rs:5`「判据（启发式，**不健全**）」；已知放行：换参
  `weird b k`、构造器包裹增参 `bad (succ k)`、经 `Obj` 派发的方法自调用，见同文件 :14-19）。
  **它是「L13 有一道 L13a 没有的启发式」，不是 SN 保证**——所以 F3 不能建立在「L13 已在强归一片段」
  的假设上，只能靠显式的终止证据/可报告的守卫；也不能只靠 `MATCH_CMP_BUDGET=64`（`mod.rs:1129`）
  兜底，否则 Undecided 会复发。

---

## 7. 一句话给下一轮

先做 §4 的 C2/C3（只读插桩、一次运行）：**如果 8 个分歧点的 tag 是
`SumCase` vs `Decl(ctor)`，则 F2+F3 是唯一自洽的修法；如果 C1 的 mid 对上了 B 侧，
则 F1 是必须先修的那一层（否则任何表/预算修正都会被这个固化值绕过）。**
当前证据（90 处文本差可归约为 8 对同义替换、§14.4 的 cases 内容不等、源码无该残式）
足以把问题定性为 **(a) 同一 denotation 的两代物化**，而不是两个不同来源的误判。
