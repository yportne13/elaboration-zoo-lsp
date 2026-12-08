# C 队 · 参考版 L13 机制对照（task-4）

日期：2026-12-08 · 作者：c-ref · 只读 src/**，只写 tests/team_c_ref.rs 与本文件。

## 0. 一条命令复现

    cargo test --features l13a --test team_c_ref -- --nocapture

测试结构：父测试跑 L13 参考版（不依赖 env），并对每个 L13a 配置 spawn 自身 test
二进制（因为 force 开关是 LazyLock，每进程只读一次）。配置：
a_default / a_force_off（L13A_FORCE_COMPOSE=off）/ 以及 force-off 同进程内再叠
L13A_NO_COMPOSE=1（该开关逐次 unify 读 env，可运行时切换）。

mini 语料：Nt/z/s + 纯 def 的 gadd/gmul（无 nat prim、无 prelude），
gmdl 与 src/prelude/core/nat.typort:141 mul_distrib_left 同形：
match b { z => rid; s(k) => trans (cong (gadd n) (gmdl n a k)) (trans ... ) }。

## 1. 结果矩阵（原始输出摘要）

L13_REF|base_only=OK conv3=OK ctl=OK gmdl=OK deep1..deep6=OK eta=ERR
L13_PRELUDE|Ok("OK")                    ← L13 参考版权威 prelude 全绿

L13a default:  DIAGALL=38, NAT=3:
  #18 mul_distrib_left  unify 失败。错误文案里直接出现**组合后的 case tree**：
    (match (match k { case zero => a; case succ(n) => succ (nat_add a n) })
      { case zero => match zero {...}; case succ(n) => match (nat_add n (nat_mul n n)) {...} })
  #19 mul_assoc  name not in scope: mul_distrib_left
  #40 pow_add     name not in scope: mul_assoc
  R|gmdl|ERR, R|conv3|OK, R|ctl|OK, R|deep1..6|OK, R|eta|ERR
L13a force_off: DIAGALL=35, NAT=0; R|gmdl|OK；deep1..6 全 OK；conv3/ctl OK；eta 仍 ERR
L13a force_off + NO_COMPOSE=1: gmdl 仍 OK（unify 侧组合规则对本形状非必要）

结论 1：lead 的 force-off 结论在**独立 mini 源**上复现：同一源 L13a 默认 Err、
force-off Ok，且 nat #18 级联消失（3→0）。错误文案中的组合 case tree 是
force 侧组合重写真实发生的直接证据。

## 2. 源码对照（L13 参考版 vs L13a）

(a) force 对 Val::Match：
- L13：**完全没有 Match 臂**。参考版 src/L13_namespace/mod.rs:3351 force_inner 的
  臂集是 VSub/Flex/Nat/Obj/Call/Decl/Sum/SumCase，Match 落到 :3576 的
  _ => t.clone()；即卡住 match 是 WHNF 叶：不重选分支、不下钻 scrutinee、
  不组合。孪生引擎同一语义：bump_spine_iter/force.rs:570-601（XCell::Match
  就地 return v0，:593）。全仓 grep：L13 只有 Subst::compose（mod.rs:1165、
  3732），**没有 compose_case_trees**。
- L13a：mod.rs:1268-1338 有 Match 臂：先 force(scrutinee)，若为 SumCase 则
  eval_aux 选臂、值层应用 pending（1274-1296），随后两条规范化：
  (i) 同 scrutinee 嵌套 match 再选一次；(ii) **force 侧单层组合**
  mod.rs:1318-1332（受 FORCE_COMPOSE_MODE 开关控制，:2632-2637），把
  Match(Match(u,inner),outer) 重写成 Match(u, compose(inner,outer)) 并重入 force。
两版差异的因果：L13 从不产生组合形态；L13a 在「类型值先创建、参数在分支里被
精化后再 force」的场景下产生**等式两边不同嵌套深度**的形态（见下）。

(b) Match×Match 判等：
- L13：unification.rs:1511-1595。结构快路径 1529-1542（s/env/cases/pending
  逐项结构相等）→ 预算 1547 → unify scrutinee 1554 → pending 1557 → 逐分支在
  fresh rigid 上重求值再 unify 1588-1591。无 compose、无 quote 回读。
- L13a：unification.rs:1279-1557。先做 case-tree 组合快路径（含 L13A_NO_COMPOSE
  开关），再结构快路径，再 quote 回读——但回读触发门是
  **env1.len() != env2.len()**（unification.rs:1454-1483；comparison 1481）；
  本形状两侧 env 等长 ⇒ 回读被跳过，随后 unify scrutinee（1488）失败。
  L13 的慢路径里 scrutinee 先比、env 不参与；L13a 的完备策略被 env 长度门控。

(c) quote 对 Match：
- L13：mod.rs:4591-4623，pending 非空 debug_assert!（4595）；每个分支体在
  simpl_decl + fresh level 上 eval 后 quote，产 Tm::Match。
- L13a：quote（mod.rs:1965-1980）先 force 再 quote_arm；同时用
  lossy_readback（mod.rs:917 等）标记「读回不完整」，作为回读判等的健全性闸门。
  两版 quote 都能给 Match 造项层表示；差别不在 quote 本身，而在 L13a 只在
  env 长度不等时才调用它（见 b）。

(d) Match×非-match：
- L13：unification.rs:1596-1641，只接受严格 eta（每臂 wildcard 且体是 Var(0)），
  否则 Undecided。eta probe（split x vs x）实测 L13 Err，L13a 也 Err。

## 3. 假设判定：**部分成立，需精确化**

原假设：「L13 能过是因为它从不构造组合形态；L13a 的 force 单层组合重写制造了
不对称。」逐项：

- 「L13 从不构造组合形态」= **成立（结构性事实）**：force 无 Match 臂
  （mod.rs:3576）、无 compose_case_trees、unify 只在结构/逐分支层面比，
  Match×非-match 只认严格 eta。源码与 grep 都不存在第二条产生组合形态的路径。
- 「force 单层组合重写制造不对称、是失败充分原因」= **在能复现的形状上成立**：
  mini gmdl 默认 Err / force-off OK（唯一差异），错误文案含组合 case tree，
  nat #18 的失败面与 force-off 后 nat 全绿完全对应。
- **但「三层形状本身」不足以触发**：lead 指定的最小 rfl 形状
  conv3 : Id (gmul n (gadd a (s k))) (gadd n (gmul n (gadd a k))) = rid
  在 L13a **默认也 OK**（force-off 亦 OK）。纯 eval 产生的两侧同形，force 的
  组合分支根本没被触发（它要求「刚选中构造子分支且臂体又是卡住 match」，而
  conv3 的类型值在求值时一次性 ι-归约完，没有先建后精化的 stale match）。
  真正的触发条件 = 声明类型里含「对参数的 match」（gmul n (gadd a b)），
  且该声明类型在 case b 分支里先被创建、随后参数被精化再 force。
  所以正确的归因是：**L13a 的模式精化使类型值成为 stale match，force 重选
  分支时触发单层组合；L13 的 force 不重选/不组合，两侧停在同一个未组合规范形。**

- C2（L13 自己的边界）：deep1..deep6（嵌套 gadd 链 + 同一 s-展开形状）在
  L13、L13a 默认、force-off 下全部 OK。**在 1..6 层内 L13 没有开始失败**；
  这个 family 里深度不是变量（两侧都由 eval 归约到同一未组合值，走结构快路径）。
  能找到的 L13 真实边界不是深度而是 eta/match-vs-stuck（eta probe 被拒）。
- C3（能否在 L13 里出现组合形态）：**不能**。源语言没有 case-tree 语法，
  唯一制造组合形态的是 L13a force 的 compose_case_trees；L13 对应行为就是
  force_inner 的 Match 缺臂（:3576，_ => t.clone()）+ 孪生 :593 return v0。
  因此「L13 不构造组合形态」不是巧合，而是它没有该重写、也没有 stale-match
  重选机制的必然结果。

## 4. 被证伪/被修正的说法

1. 证伪：「三层形状（conv3）本身就能复现 mul_distrib_left 失败」——L13a 默认
   对 conv3 判 OK。必须带 case b 分支里的 stale match（gmdl）才复现。
2. 修正：文档 §6.1j「不是 case-tree 组合，是分支上下文/替换」——本次实验表明
   两者其实是同一件事的两面：分支上下文（模式精化）是前提，force 的
   case-tree 组合是把不对称**物化**的机制；关掉组合即恢复 L13 行为。
3. 修正：「L13 靠逐分支重求值/quote 回读化解不对称」——不是：L13 在 gmdl 上
   大概率走结构快路径（两侧未组合值同形）；它的 Match×Match 慢路径确实存在，
   但没有 quote 回读，也没有 compose。

## 5. 未解问题

1. 为何 force 单层组合在「臂体 Match(scrutinee=Match)」时产生的 G 与证明侧
   P 在 unify 的单层组合规则下不能对齐（组合方向/结合顺序问题？）——需要
   L13A_DBG_MM=1 在 prelude #18 上的逐节点 trace 才能定论。
2. force-off 后剩余 35 条失败（首败 bool #6，其余与 inherent impl 有关）是另一
   机制，与本 bug 无关，未在本文件覆盖。
3. L13A_READBACK_GATE=always 未测（LazyLock 无法与 force_off 同进程切换；
   需再加一组子进程配置）。若 always 能救 gmdl，则说明回读门控也是可修点。
4. deep>6 与「递归证明深度」family 未测；当前 deep family 不进分支精化，
   不能代表 proof-term 深度。
