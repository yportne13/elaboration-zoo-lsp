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
