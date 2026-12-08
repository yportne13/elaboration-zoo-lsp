# L13a prelude 解析：阻塞点定位（2026-12-04，Round 4）

## 结论（本轮最重要的一条）

**"L13a 解析所有 prelude" 与 "L07 卡住匹配判等" 是同一个问题。**

\`src/prelude/core/nat.typort\` 里的 \`mul_succ_left\` 正是那个需要
case-tree 组合（分配律）才能判等的定理。它在 prelude 里，所以：

- L13a 单文件：35 个 prelude 只有 **4 个通过**（缺跨文件依赖）；
- L13a 带 prelude（本轮新增 \`--prelude\`）：**0/35**，
  且第一个失败点就是 \`prelude: nat: can't unify Eq[… (mul_succ_left 的两侧)…]\`；
- 其余 34 个文件的错误在 \`nat\` 之后，都是 \`name not in scope: Nat\` 之类的级联。

⇒ 只要 \`nat.typort\` 过不去，prelude 就整体装不起来。
⇒ 修好 case-tree 组合 = 同时解决这两个目标。

## 本轮已落地的内容

1. \`L13a_hybrid::prelude_cxt\` / \`check_with_prelude\`：按 L13 权威顺序
   （\`PRELUDE_CORE\` → \`PRELUDE_HDL\` → \`PRELUDE_SHOW\`）装载，复用 \`check\` 的精化循环。
2. \`l13a check --prelude\` 开关（\`matrix\` 保持旧语义，不默认开启）。
3. L13a verdict 现已纳入 parse error / bridge dropped（Round 1 修复）。

## 已知障碍

\`nat.typort\` 的 \`mul_succ_left\` 需要 \`match (match u {inner}) {outer}\` 与
\`match u {compose(inner, outer)}\` 判等。Round 3 已实现该重写并修好
\`shift_tm(b2, |p1|, |p2|)\` 的位移，但接回 \`force\` 后仍报结构不等
（不再 panic，因为加了 \`env.len() == env2.len()\` 守卫）。

## 下一步（收敛到一条线）

1. 在 \`L07_COMPOSE=1\` 下逐步打印 \`nat.typort\` 中 \`mul_succ_left\` 的
   归一化形态，确认还缺哪几条重写（很可能是"scrutinee 已是构造子时的 ι 归约"
   在组合路径里被跳过）；
2. 全部用 prelude 里的真实片段做回归，而不是造玩具用例；
3. 打通后用 \`--prelude\` 重跑 35 个文件，作为"prelude 全通过"的验收证据。

---

## 2026-12-08 更新（**`mul_succ_left` 已解决**，前沿后移）

> **上面「已知障碍」一节的状态已过期。** L13a 现在**通过** `mul_succ_left`。

**修法**（提交 `a9410f00`，与 L12 同一套）：

1. 移除本章**休眠**的 `Tm::Call` / `Val::Call`（它们从不被构造，是 L13 的显示外衣；
   `force` 对 `Call` 是「推进体但仍包外壳」，外壳**挡住归约**——`n * (succ m)` 本该
   归约成 `nat_add n (nat_mul n m)`，被挡住后与右侧已归约的值判不等）；
2. 在 `unify` 入口、`force` 之前加「同名全局 + 实参逐对相等」的判等捷径
   （仅 `spec = None` 的常规转换启用）。

两项**缺一不可**：只做其一，`mul_succ_left` 仍 `name not in scope`。

**新的前沿**：`nat.typort` 首个失败点前移到 `mul_distrib_left`（nat.typort:141，第 19 条），
`mul_assoc` 随之级联。**注意：不是 case-tree 组合问题**——实测同一份证明链在
「无 match 的上下文」里能过，失败只在 `case succ(k)` 分支内触发；详见
`docs/l07-msl-degree-analysis-2026-12-04.md` §6.1j（含 S1–S5 逐步验收表、
H3 对照、以及失败处 meta spine 非 pattern 的白盒证据）。

**所以本文件末尾「下一步」第 1 条（在 `L07_COMPOSE=1` 下打印归一化形态、
找「scrutinee 已是构造子时的 ι 归约」）在当前证据下不再是首选方向**；
应先查「分支上下文里替换为何未推开、meta spine 为何混入构造子值」。

---

## 2026-12-09 更新（前沿已清空，上述归因作废）

`mul_distrib_left` 已解决，**根因既不是「分支上下文 / 替换」也不是 Nat 表示差异**：
L13a `force` 侧「分支刚选中→臂体又是卡住 match→组合一层」的重写会在比较的一侧
预先组合，使同一值的嵌套深度不同；`unify` 侧组合只各做一层且 miss 即丢弃，
回读策略又被 `env1.len() != env2.len()` 门控。修复 = 两条组合重写默认关闭。

- `nat.typort` 现 **45/45 全绿**；用户代码 `mul_distrib_left n a b` Ok；
- 同族另修一个健全性缺陷：unify 侧组合丢弃外层 pending ⇒ 闭合假定理曾被接受；
- 余下 35 个 core prelude 失败属于 inherent impl 缺陷簇（与 nat 无关）。

证据、矩阵与复跑：`docs/wip/l13a-msd-team/FINAL.md`。
