# T-D：L13 参考通过 / L13a 失败的分歧点——「及早精化 Cxt」对「惰性 σ」

> 轨道 D（task-11），源码只读。行号 = 2026-12-10 HEAD；证据面只采 COMPARE §16（合法复现
> `target/tmp/prefix_20.typort`：L13 `ref`=Ok / L13a `check --prelude`=Err）与 §16.4 的读回差异。
> 本文不复述旋钮矩阵（§16.2 已证八类手段全负），只做机制推导。lead 提供的两条补充事实已逐行核实：
> 「L13 的 quote 用真实表 / L13a 两步都用存根表」写入 §2 末（P1 的精确分歧点）；「L13 的 Level A
> 终止检查」经 lead 更正后写入 §3.1——结论是**该解释被否**（检查自身不健全，L13 也不在强归一片段）。

## 0 结论

**根因**：L13a 把「精化」留成**惰性 σ 包裹**（`Val::VSub`），于是**同一指称在比较点上同时存在多份
互不 `val_eq` 的表示**（包裹态 / 物化态 / 存根表态 / 不同锚定长度）；而它的转换判定**建立在
「表示 = 指称」上**（快路径结构判等 + 慢路径每层在 `declb` 与新层级上重建副本），所以两份表示永远
判不等、且每轮比较又造出新副本 ⇒ 只能由预算认输。L13 把 σ **在臂边界消费干净**：
`update_cxt`→`refresh` 逐槽 `quote@Lvl(env.len())`→`eval@env`（同长度总传输 ⇒ 物化 + 同锚定，
VSub 不残留），两侧求值史被压成同一层同一表 ⇒ 快路径命中，不进那条发散的慢路径。
支撑（行号见 §1/§3）：L13 臂上下文 = `check_pm_final` 的**精化后 Cxt**、σ **丢弃**；
L13a = `subst_cxt(σ)`（只包不推）+ 只对期望类型重锚；`frcs` 对槽位**只包裹不物化**，与那条重锚对撞。
（§3.1 记录一条被否掉的第四层解释，供止谣。）

## 1 两个实现的臂上下文构造：逐行对照

| 步骤 | L13 参考（`L13_namespace`） | L13a（`L13a_hybrid`） |
|---|---|---|
| 走查产出 | `walk_pat` → `(detail, cxt_walk)`（`pattern_match.rs:594`） | `walk` → `Walk::Matched(detail, cxt_arm)`（`pattern_match.rs:220`） |
| 特化方程 | `check_pm_final(cxt_walk, raw, typ, target)`（`:614-619`） | 解累积进 `self.sub`（`unification.rs:1152,1174`；`pattern_match.rs:774,835`） |
| 臂上下文 | **`check_pm_final` 内部**：`check_pm` → `unify_pm` → 每解 `update_cxt`（`:695,713`；`cxt.rs:1432`） | `cxt_arm.subst_cxt(&self.sub)`：**全槽 VSub，lvl 不动**（`pattern_match.rs:243`；`cxt.rs:489,504`） |
| 精化载体 | env 槽被**改写并 refresh 重锚**（`cxt.rs:1453,1455`）；σ 仅作形式返回 | σ 不写入 env，env 槽仍是**解前值**；σ 只在读点 `frcs` 展开（`mod.rs:1574,1677`） |
| σ 的去向 | `Ok((_, cxt, _sigma)) => cxt`——**σ 丢弃**（`pattern_match.rs:620-624`） | σ 活到臂体检查期；`wrap_sub` 逐处包期望/域类型（`pattern_match.rs:666,677,688,756`） |
| 期望类型重锚 | `quote(cxt_arm, lvl, ret_type)` → `eval(cxt_arm.env, ·)`（`pattern_match.rs:652-653`） | `force(wrap_sub(σ, expected))` → `quote`@`cxt_arm.lvl` → `eval`（`:252-257`） |
| 臂体检查 | `check(&cxt_arm, body, &ret_type)`（`:658`） | `check(&cxt_arm, body, ret_type)`（`:261`） |

**三项直接后果**（不是性能差异，是表示差异）：

- **(a) 长度**：L13a 的 `subst_cxt` 保 lvl、只换槽内容 ⇒ 臂 cxt 的 `env.len()` 与父 cxt 相同，
  但**槽里是父作用域"解前"的旧值**（VSub 包着）。L13 的 `update_cxt` 改槽后 `refresh` 逐槽
  `fresh_val(from=self.env,to=env')`（`cxt.rs:1488,1328-1334`），`from/to` **同长度** ⇒ 层级守恒。
- **(b) 物化**：L13a 的 `frcs` 对 `Match(s,env,cases,pending)` 只推 scrutinee、`frcs_env` 把每个
  env 槽包成 `VSub`（`mod.rs:1677-1688,1700-1705`）⇒ **槽位永不被物化**。L13 的 `refresh` 是物化
  （`eval(to,quote(from,·,Lvl(from.len()),·))` ⇒ 产出求值结果，不是包裹）。
- **(c) 捕获 env 长度可以不同**：`Val::Match` 的 env 在**创建点**捕获（`eval(Tm::Match)` 用当时
  `cxt.env`）。L13a 中一个值的两条来源——δ 展开顶层 def（其在 prelude cxt 求出，`elaboration.rs:330`）vs 臂
  cxt 内 eval——长度天然不同（实测见过 **232 vs 8**）；`VSub` 条目在 `lookup_hit` 还会被**再包一层当前 σ**
  （`mod.rs:638-651`），包裹实例数随读点数增长。L13 的同名值只经 `refresh` 一条路，anchor 唯一。

## 2 表示层命题：一个指称，多种表示（L13a 独有的失败机制）

记 `fast(v,w)` 为 `unification.rs:1439-1453` 的结构快路径判据：

```
fast(v,w) ⇔ val_eq(s1,s2) ∧ env_eq(env1,env2) ∧ |cases1|=|cases2|
            ∧ ⋀(p1 α_eq p2 ∧ tm_eq(b1,b2)) ∧ |pending1|=|pending2| ∧ ⋀val_eq(u1,u2)
val_eq(VSub(x,σ), VSub(y,σ')) ⇔ Rc::ptr_eq(σ,σ') ∧ val_eq(x,y)     (struct_eq.rs:82-87)
val_eq(VSub(..), _) = false                                       (struct_eq.rs:88)
val_eq(L13 侧：VSub 落进兜底 `_ => false`，同样一票否决)           (L13 struct_eq.rs:10-13,231)
```

由此立刻得到：**任何经过 σ 的值都不可能与其推净/物化形态结构相等**。于是：

- `fast` 对「σ 包裹的一侧 + 物化的另一侧」**恒为 false**（定义上的必然，不是概率问题）；
- 掉进慢路径后，`unification.rs:1554-1584` 用 `declb = simpl_decl_cached(decl)` 重求值两侧分支体，再在
  层级 `l+count` 递归 `unify`（`:1573-1578`）。`declb` 把**所有非 Sum 全局值换成中性 `Decl(自身名,[])`**
  （`mod.rs:2717-2727`）⇒ 求值得一批**新的、与输入不同的**值（构造子常量中性化、递归 def 不再展开）；其
  捕获 env 长 `env.len()+count`，而递归层级 `l+count`——仅在 `env.len()==l` 时一致。实测末次 `l=259` 而
  env 长 8 ⇒ **每次重求值都换一种锚定** ⇒ 快路径永远追不上 ⇒ 靠 `MATCH_CMP_BUDGET`（`:1129`=64）与
  `UNIFY_FUEL`（`:1102`=4096）兜底。
- 于是有**已实测的收敛性指纹**：预算 64 → `(undecided: stuck-match comparison)`；放大到 100k →
  `(fuel exhausted)`（§16.2）。**若两侧只是"固定差一步 ι"，加倍预算必然收敛**；事实是预算越大走得
  越深、最终仍耗尽 ⇒ 比较过程在**制造**差异，不是在**走完**差异。这条否掉全部"加预算"变体。

§16.4 的 75 次读回失败是同一机制的**读数**：读回（`unification.rs:1527-1536`）也用 `declb` 的
`quote` ⇒ 输出是「declb 规范形」。观测到的
`A: case true => Boolean::false` vs `B: case true => match (match false {…}) {…}` 就是**同一指称的
两张表规范形**：A 已是 `Val::SumCase`（quote 走 `quote_deep` → `Tm::SumCase`，打印带类型名
`Boolean::false`）；B 是 declb 下无法 δ 归约的中性 `Decl("false")`（打印裸 `false`）+ 其上卡住的 Match。
**这不来自 `eval` 的 `None` 分支**（lead 的假设 (2)，已核实排除）：L13a `mod.rs:2191-2211` 与 L13
`mod.rs:4386-4427` 是**同一句**静默 `None => Val::Match(...)`（`:2197` / `:4402`），其 scrutinee 是
`SumCase`（若命中这条，quote 会打印 `Boolean::false`）。B 的 scrutinee 打印**裸** `false` ⇒ 它只能是
`declb` 下 eval 出来的中性值，即产生点是 **quote 分支体在 declb 下的那次求值**（L13a `:2514` / L13 `:4628`）。
**L13 与 L13a 的布线差异就在下一步**：L13 的 quote 用**真实表**（`mod.rs:4629`，其入口 `force` 会把
`Decl("false")` 展开成 `SumCase` ⇒ 残式消失）；L13a 两者都用 `declb`（`mod.rs:2508,2514,2519`）。

## 3 L13 为什么能过（载体侧三个必要条件）

1. **单锚定**：臂 cxt 的唯一来源是最后一次 `update_cxt` 的 `refresh`：`env[i] = eval(env', quote(env, Lvl(env.len()), env[i]))`
   （`cxt.rs:1488` + `1328-1334`）。`|from|=|to|` ⇒ 层级守恒；产出是**求值结果**而非包裹 ⇒ env 无 VSub
   残留（`quote` 的 VSub 臂 `mod.rs:4642`；`force` 的 VSub 臂 `mod.rs:3365` 把它推净）。
2. **σ 不进入比较**：`pattern_match.rs:624` 把 σ **直接丢弃**，臂上下文只用精化后的 Cxt。L13 里
   `VSub/frcs` 是**备用路径**——`cxt.rs:1471-1475` 明写「σ 不随 update_cxt 累积…使 force 的 VSub 分支
   与 frcs 成为**无调用者**的备用路径」。所以 `val_eq` 可以合法删掉 VSub 臂。
3. **规范器强且可负担**：L13 的 quote 分支体用真实表（会 δ 展一层），能这么写是因为 `force` 带
   **结果记忆化 + 污染代数**（`mod.rs:178-265,275,301`）。L13a 的 `force` 无记忆化，于是用 `declb` 换性能
   ——代价正是「quote 不再是真实表的规范形」。

**反事实检验**：L13 `check_pm_final:713` 是 `unify_pm(...).unwrap_or(cxt)`——若那条精化方程失败，臂 cxt
退回 `check_pm:821` 的 `subst_cxt(&spec.acc)`（VSub 仍在），L13 也会落进「两份表示」。所以
**L13 的通过依赖「方程成功 + update_cxt 把 σ 洗掉」这个运行时事实，而非它没有 σ 类型。**

### 3.1 一条被否掉的解释（lead 提供、已核实并更正）：L13 的 Level A 终止性检查

`elaboration.rs:136` 有 `TERMINATION_ALLOWLIST`，`:182 check_def_termination` 在 def 精化后执行
（调用点 `:1547-1551`，文案 `cannot prove termination of recursive call to '…'`；孪生 `machine.rs:3782`
+ `termination.rs:99`）。**L13a/L12/L11/L07 完全没有这道检查。** 但它不能解释 L13 的通过：

1. **该检查自标不健全**：`termination.rs:5`「判据（启发式，**不健全**）」；判据只是「每个自调用至少
   一个实参是结构位置模式变量」，不做测度/序数分析；`:14-19` 明列已知放行——ping-pong 换参
   `weird b k`、构造器包裹**可增参** `bad (succ k)`、经 `Obj` 派发的方法自调用（头不是 Decl-spine，
   逃出判定范围）；`:30-40` 还有引擎侧 allowlist（`nat_div`/`gcd`/`combReach`/`log2Up` 等真非结构递归）。
2. **所以 L13 也不在强归一片段**，它同样靠 fuel 截断比较：`mod.rs:1871`「预算耗尽（fuel 池 / 卡住 match
   比较次数 / 展开重试）：判定不可信」、`:1945-1970` `unify_fuel_budget()`、`:2811-2817 burn_fuel`。
3. **结论**：删掉「L13 因为强归一所以能过」这条解释——它既不能从该检查推出强归一，也会诱导出
   「给 L13a 补一条终止检查就能过」的错误修法（不会过：失效点在载体与规范器，不在终止性）。
4. **唯一有用的残余信息**：L13 的物化并非无界——它被 `force` 的 fuel 自然截断（`burn_fuel` `:2812`）。
   因此 §5 的物化也必须走**同一条有界通道**，越界按 `Undecided` 诚实分档；L13a 无终止检查，不得
   假设物化会终止。

## 4 关键问题：把 σ 在臂边界全部推开（eager）会不会把副本合并成一份？

**答：会合并"同一来源的两份"，不会合并"两个独立求值事件的产物"；且还需三条假设。**

把 σ 一次性推净（`v ↦ frcs(σ,v)` 并递归物化槽位）后，`VSub(v,σ)` 与 `frcs(σ,v)` 归约为同一个物化
值 ⇒ **这两份合并**（`force` 已在做）。但 §16.4 的 A/B **不是**「包裹态 vs 推净态」：它们是两次独立
求值（臂体 `check` 与期望类型重锚各一次）在不同表/不同锚定下的产物。要让它们结构相等，必须另有：

- **H1（同锚定）**：所有进入比较的值，其捕获 env 与 `Rigid` 都按**消费层级 l 的绝对层**解释
  （`env.len() ≤ l`、槽内自由层级 `< l`）。这就是 §6 的 I1。
- **H2（规范器是投影）**：`quote_l` 在真实表下幂等（`quote_l(eval_l(quote_l v)) = quote_l v`），否则
  "读回相同"不等于"同义"。当前 `declb` 版 quote **不是**投影：它把 `SumCase` 与中性 `Decl(构造子名)`
  分开、把带 redex 的 Match 冻住。
- **H3（一次消费）**：σ 只在该边界被消费一次，且消费结果是**唯一**被下游使用的那份（不能既保留
  包裹态又生成物化态，再在别处比较）。L13a 现在恰好违反 H3：`subst_cxt` 保留包裹态进臂体，只有期望
  类型被重锚成物化态 ⇒ 两份同时活到 `unify`。

**反例/风险**：(1) 物化 = `quote→eval`，若 quote 用真实表，递归 def 的卡住 match 每层多展开一层
（L13a 用 `declb` 的理由，`mod.rs:2515-2519`）⇒ 物化须配 L13 的 force 记忆化，或「`declb` 求值 + 真实表
quote」分工 + 深度上限（有界防护，非特判）。(2) 总传输是 `O(|env|)` 次 `quote→eval`：L13 每次解付一次
（全量 prelude 7.4s vs L13a 6.4s，−13% 即该纪律现价），L13a 只需臂入口付一次 ⇒ 比 L13 便宜一个「解数」因子。
(3) 物化只加 completeness：不得让 `val_eq` 对 VSub 放行、不得丢 `pending`（`…pending_args_are_not_dropped` 仍绿）。

## 5 可落地的修法边界：哪一步之后必须 subst 干净

**规则**：σ 的作用面收窄到「**同层写点 → 该臂上下文被物化**」的窗口，跨越下列三条边界即必须已消费完
（σ 为空、值中无 VSub、所有槽位 `env.len() == l`、槽内层级 `< l`）：

- **边界 ①（写点，`pattern_match.rs:774,835`；`unification.rs:1152,1174`）**：σ 条目值在 `Subst::extend`
  之前必须已锚定在**当前 cxt**（现在存 `wrap_sub(&self.sub, v)`，即**未推开的包裹**——"多份表示"的种子）。
- **边界 ②（臂入口，`pattern_match.rs:241-258`）**：这就是"哪一步之后必须 subst 干净"的答案。后置
  条件写成断言而非注释：
  ```
  after arm_entry: σ = ∅ ∧ ∄VSub in (env ∪ expected ∪ pending)
                   ∧ ∀slot: 是求值结果 ∧ env.len() = cxt_arm.lvl ∧ 槽内层级 < cxt_arm.lvl
  ```
  实现 = 把 `subst_cxt`（只包）+ `wrap_sub(expected)`（只包）换成 L13 的**总传输**：
  ```
  transport(v) = eval(cxt_arm.env, quote(cxt_arm.decl, Lvl(cxt_arm.env.len()), frcs(σ,v)))
  env' = env.map(transport)   -- 长度不变，层级守恒
  expected' = transport(expected);  pending' = map transport pending
  ```
  （与 `cxt.rs:1328-1334 fresh_val` 同构；`frcs` 先推净，`quote→eval` 负责物化。）
- **边界 ③（比较入口）**：`unify(decl, l, …)` 每次调用前必须 `l == 值的锚定长度`；否则慢路径
  `unify(l+count)`（`:1578`）会把"锚定漂移"再生产一次，回到发散。先做成**断言**（`quote` 的 Match 臂 +
  `unify` 的 Match×Match 入口各一条），把静默误锚变成确定失败。

**不做**：不动预算、不放宽 `readback gate`、不加 case-tree 组合特判（§16.2 已证全负；它们都不改变
"两份表示"这个事实，只改变谁先放弃）。**新增约束（§3.1）**：物化必须走**有界**通道（L13 的 `force` 自身靠 `burn_fuel` 截断，`mod.rs:2811-2817`），越界按 `Undecided` 分档；L13a 无终止检查，不得假设物化终止。

## 6 L13 依赖的那条未写明的额外不变量（I1）

**I1（绝对层锚定）**：任何在层级 `l` 被 `quote`/`unify`/**存根表求值**消费的值 `v`，其内所有捕获 env
长度 `≤ l`，且槽内自由 `Rigid(y)` 满足 `y < l`。违反下场不是"慢一点"：`quote` 的分支体用
`(0..count).fold(env, prepend(vvar(l+i)))`（L13a `mod.rs:2513` / L13 `mod.rs:4627`）把 `Ix(count+j)` 映射到
`env[j]` 的**绝对层级**；env 若来自别的作用域，读回的项虽"良作用域"但**指称换了变量**；`y ≥ l` 则
`lvl2ix` 命中 `debug_assert!(false)` / release 静默 `Ix(0)`（`mod.rs:864-873`）。

- **L13 满足 I1**：每次解都经 `update_cxt`→`refresh`（`from/to` 同长度 ⇒ 层级守恒）；σ 在臂边界被丢。
  所以 `struct_eq.rs:10` 那句「L13 没有 `Val::VSub`（精化载体是 `update_cxt`，值层无 σ 包裹）⇒ 删掉
  VSub 两条臂」在 L13 的**执行路径上是事实**，但它是**架构假设**，不是被强制的不变量。
- **L13a 不满足**：`frcs_env` 保长度但换内容（`mod.rs:1700-1705`）、`subst_cxt` 保 lvl 不保槽、
  `unify` 以 `l+count` 递归而锚定是 `env.len()+count`（`:1578`）⇒ 实测末次比较 `l=259` 而两侧捕获 env
  均 8，I1 已破。**目前无任何断言**，只有 `lvl2ix` 兜到 `Ix(0)` 的静默降级——"同一 bug 换输入再长出来"
  的温床。

## 7 可证伪观测（推导成立时必然观测到 X；现在是 Y）

| # | 预测 | 现在 | 判据 |
|---|---|---|---|
| P1 | quote 分支体换**真实表**（eval 仍 `declb`，逐字对齐 `L13 mod.rs:4628-4629`）后，`READBACK_GATE=always` 下 75 次读回的差异消失/后移（`Boolean::false` vs 裸 `false` 不再成对） | 未测 | 差异/计数完全不变 ⇒ §2 末的「两表规范形」解释错，副本全在 σ（§3/§4 更强） |
| P2 | `quote` Match 臂与 `unify` Match×Match 入口加 `env.len()==l` 断言：`prefix_20` 必命中（预期 l=259/env=8），`prefix_19` 与 prelude 必 0 命中 | 无断言（静默） | 若合法语料普遍命中仍 Ok ⇒ I1 只影响命中率不致命；若 `prefix_19` 也命中且 Ok ⇒ I1 非必要条件 |
| P3 | L13 参考在 `vec_adder_correct` 的同一比较上**快路径命中**（`env_eq` 成功），不进慢路径 | 未测 | 若 L13 也大量走慢路径却 Ok ⇒ §3 单锚定解释不足，需另解释其慢路径为何收敛 |
| P4 | 臂入口改 `transport`（§5 边界②）后：`prefix_20`=**Ok**、`prefix_19`=Ok、`adder_proof`=Ok、`theorem_proving`=Ok，pending 守卫仍绿 | 未实现 | 若仍 Err 且文案同 ⇒ 修法方向错（σ 不是（唯一）原因） |
| P5 | 把 `frcs` 的 Sum/SumCase **槽位**改成物化（逐槽 force 到 WHNF）后，快路径命中率结构性上升（即使判词不变） | 未测 | 命中率不变 ⇒ 槽位包裹不是快路径失败原因；坏 `invert` ⇒ 证实须整侧物化而非逐槽 |
| P6 | `let (x,y)` 拆平只改文案（§16.3） | 已实测：文案变、判定不变 | 与推导一致：σ 写点随 let 组形态变，副本机制不变 |
| P7 | 拿 `termination.rs:14-19` 的已知放行形态（ping-pong `weird b k`、`bad (succ k)`、经 `Obj` 派发的方法自调用）：它们被 L13 **接受但不终止**。若「终止检查」是主因，L13 在这些形态上也应不收敛 | 未测 | 若 L13 仍 Ok ⇒ 收敛来自载体/规范化而非终止性（§3 成立）；若 L13 也失败 ⇒ 该解释复活，且需解释 `prefix_20` 上为何只有 L13 过 |
| P8 | 把 L13 侧 `MATCH_CMP_BUDGET` 压到 1（或 0）后仍应 Ok（若它靠快路径/规范化而非截断判等） | 未测（需一次小改 L13 侧） | 若 L13 也要靠大预算 ⇒ 单锚定只省「走慢路径的时间」，不能解释全部通过 ⇒ 需补一条 L13 侧机制 |

## 8 soundness 与 completeness 分开写

- **快路径是 sound 的**：层级绝对化 ⇒ 结构相等 ⇒ 指称相等；且它**保守**（VSub 一票否决、`tm_eq` 只作
  结构比较），从不把"不等"判成"相等"。
- **读回判等（`unification.rs:1527-1536`）是「有条件的 sound、明显不 complete」**：sound 靠
  `lossy_readback` 守卫（`:1503-1507,1528`：fuel 耗尽 / meta 环 / 顶层 VSub 未推开时放弃）；但 `declb`
  让 quote **弱于真实表规范形** ⇒ 可定义相等但差一步 δ/ι 的一对被判 `Undecided`（§16.4 正是读数）。
- 所以 `prefix_20` 的 `Err can't unify (undecided: stuck-match comparison)` 是**诚实的 completeness 失败**，
  不是 soundness 失守。§5 三条边界只加 completeness，一条也没放宽判等——这是它们与「加预算/放宽闸门」
  阵营的分界线。有界防护（`MATCH_CMP_BUDGET`/`UNIFY_FUEL`）若被修法变成死代码，必须删掉并更新 §7。
- **反向风险**：L13 的 `struct_eq` 在**嵌套** `Val::Match` 臂用 `zip` 比 pending、**不查长度**
  （`L13 struct_eq.rs:216-221`；L13a `:193,211` 与快路径 `:1446,1588` 都查）⇒「L13 通过」可能混有**少判
  pending** 的 soundness 缺口。只对齐**载体纪律**，不得对齐判等弱化，否则 `refl : Eq (succ zero) (succ (succ zero))`
  那一族假定理会回来。

## 9 本轨道明确排除的解释

1. 「预算/燃料给少了」：否（§16.2：预算 10 万 → `(fuel exhausted)`；这是"制造差异"的指纹）。
2. 「少了一条归一化规则（delta/case 组合/fixpoint）」：否（三种组合规则全负；改形状不改表示）。
3. 「readback 选表/重锚写法」：部分否——§16.6 测的两种写法都是"往 `declb` 方向加强"，能改变 P1 的是
   **相反**方向（真实表 quote），尚未测。
4. 「`let (x,y)` 拆平」：否（P6 已实测：只改文案）。
5. 「嵌套模式卡住是 bug」：否（§16.5：161 次全是合法卡住；非法只有"空构造子枚举上的卡住"）。
6. 「L13 有终止检查 ⇒ 强归一 ⇒ 所以能过」：否（§3.1：该检查自标不健全、已知放行；L13 同样靠 fuel 截断）。
