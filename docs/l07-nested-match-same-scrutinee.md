# 同一 scrutinee 的嵌套 match 合并（2026-12-04，Round 8）

## 实测差异（`nat.typort` 的 `mul_succ_left`）

两侧第三个参数：

```
L = Nat::succ(match k { zero => nat_add n (nat_mul n k)
                        succ n => succ (nat_add (nat_add n (nat_mul n k)) n) })
R = Nat::succ(match k { zero => match (match k {…}) {…}
                        succ n => … })
```

**R 对同一个 `k` 多 split 了一次**，L 没有。两者的内层 match 的 scrutinee **都是
同一个中性变量 `k`**。

## 缺失的规则（第二条分配律）

```
match u { zero => match u { cs₁ } ; succ n => body₂ }
  ≡  match u { zero => <cs₁ 的 zero 臂> ; succ n => <cs₁ 的 succ 臂> }
```

即**外层 match 的每个分支体里若又对同一个 `u` 做 match，可以就地合并**：
外层已选定构造子，内层对同一 u 的 match 必然走对应臂。

形式化：若外层 `cs` 的某臂模式是构造子 `c(ā)`，且臂体是
`match Var(u) { cs₂ }`，则该臂体可替换为 `cs₂` 中 `c` 对应的分支体
（按 ā 代入）。这**不是**猜测，是 ι-归约在「scrutinee 已由外层确定」时的
标准合并（Agda/Lean 的 case-tree 优化正是这条）。

## 与第一条分配律的区别

| | 形态 | 规则 |
|---|---|---|
| 已实现 | `match (match u {i}) {o}` | `match u {compose(i,o)}`（外层卡在**内层值**上） |
| **缺失** | `match u { ... => match u {i} ... }` | 外层已定 u 的构造子 ⇒ 内层直接选臂 |

前者是「scrutinee 是卡住值」，后者是「scrutinee 与外层同一个变量」。

## 实现要点

在 `force` 的 Match 臂：scrutinee 归约为构造子后，选分支、求值臂体；
若臂体又变成 `Val::Match(same_var, …)`，应立即用该构造子再选一次分支。
这条其实是**现有的分支重选逻辑的自然延伸**——目前只在外层做，没有对
「臂体内部的同 scrutinee match」做。

## 下一步

1. 在 `force` 的 Match 臂记录「本次选中的构造子」；
2. 臂体求值后若得到 `Val::Match` 且其 scrutinee 仍是同一变量，用同一构造子再选；
3. 用 `nat.typort` 验收。
