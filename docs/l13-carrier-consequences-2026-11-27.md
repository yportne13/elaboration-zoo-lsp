# 载体分叉的**实际后果**清单（2026-11-27 R19）

> 目的：把「49 条 CARRIER 到底意味着什么」从**抽象的分类**变成**具体的、可引用的事实**。
> 每条都给代码位置或实测读数。

## 1 L13 为 update_cxt 载体付出的**显式代价**（代码里自己写的）

| # | 位置 | 原话（注释） | 含义 |
|---|---|---|---|
| 1 | pattern_match.rs:185-186 | 「L13 的 unify_pm 走 update_cxt（lvl2ix），层超出上下文会**直接 panic**（L12 的 σ 口径无此约束）」 | 探测期必须把 binder 绑进**探测器自己的** cxt，不能用超上下文 scratch 层 |
| 2 | pattern_match.rs:19-21 | 「只有 Matched 要求覆盖，Unreachable 与 Undecided 都不产生覆盖义务（update_cxt 精化载体下臂上下文可能解出探测期判不出的方程）」 | 覆盖检查第三态的存在理由就是载体 |
| 3 | pattern_match.rs:73-76 | 「L13 的精化载体是 update_cxt（解进臂 Cxt 的 env 槽，不是 σ）…嵌套位置的索引精化在 check_pm 期就已写进」 | 两段式嵌套记账是载体决定的 |
| 4 | cxt.rs:1471-1474 | 「σ **不随 update_cxt 累积**：三轮实验证明它与 env 槽的传播时序不可并存…使 force 的 VSub 分支与 frcs 成为**无调用者**的备用路径」 | **注释说的「无调用者」不准确**（R19 实测）：`frcs` 有 7 处引用、`Val::VSub` 有 20 处构造、`subst_cxt` 有 1 个真实调用者（`elaboration.rs:811` 的 `check_pm`）。准确说法是：**σ 只在 `check_pm` 的臂边界生效，不随 `update_cxt` 累积** |

## 2 与 known-diff #19 的关系

#19 的 panic 在 `mod.rs:4437` 的 `quote_inner` 的 `Val::Rigid` 臂：

    Val::Rigid(x, sp) => self.quote_sp(decl, l, Tm::Var(lvl2ix(l, *x)).into(), sp, nat_dec),

即「深层上下文的变量出现在浅层 quote 里」。根因是 `Val::Match` **没有 pending 字段**
（L12 有），应用时走项层 splice，把外层实参塞进分支体。

⇒ **#19 不是独立 bug，是载体分叉的一个具体表现**（同在 `Val::Match` 的形状差异上）。

## 3 修 #19 的实测改动面（供决策）

| 项 | 数量 |
|---|---:|
| `Val::Match(` 出现处 | 35 |
| `XCell::Match {` 出现处 | 22 |
| 合计 | **57** |

多数可以 `..` 忽略新字段，真正要改的是构造点 + `v_app`/`force` 的 Match 臂 + 孪生同步。

## 4 这些事实的用途

它们回答了「为什么不直接按 L12 写」这个必然会被问到的问题：

- L13 的代码里**自己写着**「L12 的 σ 口径无此约束」；
- σ 的两条路径在本层是**死代码**（`frcs`/`VSub` 分支无调用者）；
- 一个已知 crash（#19）就是这条分叉的产物。

⇒ `CARRIER` 不是「我们懒得改」，是「改了要换内核，且代价已被记录在案」。
