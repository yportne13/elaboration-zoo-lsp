# case-tree 规范化：设计与形式化（2026-12-04，Round 11）

> 本文是**设计文档**，不是已完成实现。

## 1. 问题的精确陈述

`src/prelude/core/nat.typort` 的 `mul_succ_left` 要求判定两个**结构不同但定义相等**
的卡住匹配。完整实测对照：

```
L = match k { zero   => match zero { ... }
              succ n => match (nat_add (succ n) (nat_mul (succ n) n)) { ... } }

R = match (match k { zero => zero
                     succ n => nat_add (succ n) (nat_mul (succ n) n) }) { ... }
```

两者是同一个函数在两级 case split 下的不同组织：L 先 split `k` 再 split 派生值；
R 先 split `k` 得到值，再对该值 split。

## 2. 为什么再加一条重写规则不够

| 规则 | 效果 |
|---|---|
| `match(match u{i}){o} ≡ match u{compose(i,o)}` | R 可归一为 `match k{...}`，但**不等于 L** |
| 组合后重入 unify | 会再次触发组合、无限重组（已回退） |
| 组合后立即判等 | R 归一后的臂体与 L 的臂体仍不同构 |

根因：**两侧 case 树骨架不同**。单侧改写无法让它们相等，需要把两者投影到同一规范形。

## 3. 规范形定义

`nf(cs)`：把臂体里对**同一 scrutinee 派生值**的 match 全部下推到该臂，
直到每个臂体都是不再含顶层 match 的值。

需要证明的性质：
1. 存在性：嵌套深度递减 ⇒ 有限步终止；
2. 唯一性：nf 在同构意义下唯一 ⇒ 判等 = 比较 nf；
3. 保语义：nf 与原文对任一实例化归约结果相同（ι 分配律）。

## 4. Lean 形式化骨架

```lean
inductive CT where
  | leaf : Val → CT
  | node : Var → List (Pat × CT) → CT

def derived (v u : Var) : Prop := isDerivedFrom v u

def nf : CT → CT
  | .leaf v => .leaf v
  | .node u cs =>
      .node u (cs.map (fun (p, b) => (p, match b with
        | .node v cs' => if derived v u then nf (.node u (merge cs' p)) else b
        | _ => b)))

theorem nf_idempotent (t : CT) : nf (nf t) = nf t := by sorry
theorem nf_sound (t : CT) (σ) : whnf (subst σ t) = whnf (subst σ (nf t)) := by sorry
def ctEq (a b : CT) : Bool := nf a == nf b
```

（未机械化；这是下一步起点。）

## 5. 实现边界

| 位置 | 改动 |
|---|---|
| `Val::Match` 表示 | 增加派生链信息，或改扁平 case 树 |
| `force` Match 臂 | 选分支后对臂体派生 match 做 nf |
| `quote` Match 臂 | 回读输出 nf，保证往返一致 |
| `unify` Match/Match | 两侧先 nf 再比较 |
| `struct_eq` | 同步 |
| L08–L12 + L13a | 各自副本，需独立镜像并逐层验收 |

**风险**：quote/unify 往返一致性是现有不变量（有回归钉）。必须在 L07 单层
先保住 1274 个测试，才允许向下传播。

## 6. 本轮确定结论（可用于决策）

- 卡住点**唯一且精确**：`nat.typort` 的 `mul_succ_left`。
- 移除不可行：`mul_comm` 直接引用它（实测 `name not in scope: mul_succ_left`）。
- 因此 prelude 装载必须先解决该定理，无法绕开。
- 其余 34 个文件全部依赖 `nat`，故 prelude 整体 0/35。

## 7. 建议推进顺序

1. L07 单层：为 `Val::Match` 增加派生信息 + nf，保住 1274 测试；
2. 用 `mul_succ_left` 单点验收；
3. 跑 prelude 全量（预期 0/35 → 接近 35/35）；
4. 逐层镜像 L08→L12→L13a，每层跑该层 parity 套件。
---

## 2026-12-08 状态提示

本轮实测表明：**`mul_succ_left` 的判等失败并不需要本设计**——它已由
「移除休眠 `Val::Call` + 同名调用短路」修复（`a9410f00` / `bcd0059b` / `50eca356`）。

且 `nat.typort` 的下一个卡点 `mul_distrib_left` 也**不是**组合问题：
同一份证明链放在「无 match 的上下文」里能通过，失败只在 `case succ(k)` 分支内触发。
详见 `docs/l07-msl-degree-analysis-2026-12-04.md` §6.1j。

本设计若继续推进，请先确认它要解决的目标问题仍然存在；否则建议先关掉
`L07_COMPOSE` 相关实验开关，避免与「分支上下文/替换」这一真实堵点混在一起。
