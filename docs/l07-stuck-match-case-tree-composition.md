# 卡住匹配的定义相等：推导与本轮边界

> 2026-12-04。本文是**未完成**的理论工作记录，不是已完成修复。

## 1. 已确认的事实（可复现）

\`mul_succ_left\` 在 L07 上失败，且**不是预算问题**：

\`\`\`
TYPORT_UNIFY_FUEL=400000   （默认 4096，约 100 倍）
→ 3.06 ms 返回 Err，错误里**没有** (fuel exhausted)
\`\`\`

⇒ 判等算法不完备（结构比较 + WHNF 归约覆盖不到该形态）。

## 2. 形态分析

对中性 \`k\`：

\`\`\`
A = Match( Match(k, cs_mul), cs_add )     -- 外层卡在「卡住值」上
B = Match( k, compose(cs_mul, cs_add) )    -- 分支表已组合
\`\`\`

A ≡ B 是 \`match\` 对 \`match\` 的**分配律**。L07 的 \`force\` 只在 scrutinee 归约成
**构造子**时才重选分支；scrutinee 是卡住匹配时不做组合，两侧停在 A/B 两个形态。

## 3. 环境语义（本轮实测确定）

\`eval(Tm::Match(tm, cases))\` 在环境 \`env\` 下求值，产出：

\`\`\`
Val::Match(scrut, env, cases, [])      -- 捕获的就是**当前求值环境** env
\`\`\`

⇒ 内层 Match 作为 scrutinee 时，其捕获 env **必然等于**外层 env（同一个 clone）。
因此组合**不需要跨 env 重定位**，理论上只需把外层臂体上移 \`|p1|\`。

## 4. 为什么本轮没做成

按第 3 节推导实现后仍触发 \`unbound de Bruijn index\` panic。已排除的方向：

| 尝试 | 结果 |
|---|---|
| 两侧 env 长度不等才平移 | panic |
| 双向平移（shift / shift_down） | panic |
| 统一用外层 env 求值 | panic |
| 只上移 outer、b1 原样 | panic |

**残留疑点**：\`p1.bind_count()\` 与实际臂体使用的槽数是否一致。仓库里
\`PatternDetail::Con\` 的 \`bind_count = 1 + Σ子模式\`，而运行时 \`eval_aux\` 对
\`Con\` 先 prepend head 再逐字段 —— 若某处少算一槽，组合后的位移就会整体偏 1。
这是下一步必须先钉死的不变式（可用单测直接断言
\`bind_count(p) == 运行时实际 prepend 次数\`）。

## 5. 结论

组合规则（分配律）在理论上是对的、也应当是可靠重写，但**本轮没有成功落地**。
相关实验代码已 \`git stash\`（\`case-tree-composition-wip\`），未进入主干。

下一步必须先建立「bind_count ≡ 运行时槽数」的不变式测试，再在**单测层面**
（而非整机 6 分钟编译）验证组合的层级正确性，最后才接回 \`force\`。

---

## 2026-12-08 状态提示

本轮实测表明：**`mul_succ_left` 的判等失败并不需要本设计**——它已由
「移除休眠 `Val::Call` + 同名调用短路」修复（`a9410f00` / `bcd0059b` / `50eca356`）。

且 `nat.typort` 的下一个卡点 `mul_distrib_left` 也**不是**组合问题：
同一份证明链放在「无 match 的上下文」里能通过，失败只在 `case succ(k)` 分支内触发。
详见 `docs/l07-msl-degree-analysis-2026-12-04.md` §6.1j。

本设计若继续推进，请先确认它要解决的目标问题仍然存在；否则建议先关掉
`L07_COMPOSE` 相关实验开关，避免与「分支上下文/替换」这一真实堵点混在一起。
