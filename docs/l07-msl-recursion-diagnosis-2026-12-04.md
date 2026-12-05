# L07 `mul_succ_left` 递归失败：诊断记录与后续方向

> 2026-12-04。本文是**诊断记录**，不是修复记录。目标问题**未解决**。
>
> 读者请注意：本文档多数结论来自「构造用例 → 观察报错」的实验，
> 其中**若干次因用例本身非法而得出错误结论**。§5 专门记录了这些错误，
> 以避免后人重蹈覆辙。

## 1. 问题陈述

`src/prelude/core/nat.typort:115-124` 的 `mul_succ_left`：

```typort
def mul_succ_left(n: Nat, m: Nat): Eq ((succ n) * m) ((n * m) + m) =
    match m {
        case zero => rfl
        case succ(k) =>
            let p1 = cong (nat_add (succ n)) (mul_succ_left n k);
            let p2 = add_succ_left n ((n * k) + k);
            let p3 = symm (cong succ (add_assoc n (n * k) k));
            trans p1 (trans p2 p3)
    }
```

**这个证明本身是正确的**（详见 §2 的验证）。它在 L07 上失败。
整个 prelude 因此崩塌（`nat` 不完整 → 6 个 `hdl-*` 失败）。

## 2. 证明正确性的手工推导（已核对）

在 `succ(k)` 分支，记 `A = nat_add (succ n)`、`D = nat_mul n k`、`C = nat_add n D`：

| 步骤 | 类型 |
|---|---|
| `p1 = cong A (mul_succ_left n k)` | `Eq (A (mul (succ n) k)) (A (D + k))` |
| `p2 = add_succ_left n (D+k)` | `Eq (A (D+k)) (succ (n + (D+k)))` |
| `p3 = symm (cong succ (add_assoc n D k))` | `Eq (succ (n + (D+k))) (succ (C + k))` |

终点 `succ (C + k)`；目标 `nat_add C (succ k)` **按定义规约**到 `succ (C + k)`。

⇒ 证明链条在数学与定义层都成立。

## 3. 实验证据：各段单独均通过（L07 实测）

| 用例 | 结果 |
|---|---|
| `add_succ_left` 自身（match + `cong succ` 递归） | **Ok** |
| `add_assoc` 自身 | **Ok** |
| `cong (nat_add (succ n)) ih`（`ih` 为**假设参数**） | **Ok** |
| 完整三段 `trans` 链（`p1` 由**参数**提供） | **Ok** |
| `let p1/p2/p3` + `trans`（同上，参数版） | **Ok** |
| `trans` 隐参自动推断（无显式 `[...]`） | **Ok** |
| `trans` 嵌套（`trans a (trans b c)`） | **Ok** |
| `trans[Nat, m, m, m] (refl[Nat] m) (refl[Nat] m)` | **Ok** |
| 卡住值自比较（`mul (succ n) k` vs 自身） | **Ok** |
| `nat_mul (succ n) (succ k)` 展开 | **Ok** |
| `nat_add x (succ k)` 展开 | **Ok** |
| `nat_add n (nat_add x k)`（卡住值参与） | **Ok** |

⇒ **每一段都能通过**，只有「把 `p1` 换成递归调用」才失败。

## 4. 失败点的精确形态（来自 `check` 的 `expected` vs `inferred` dump）

在 `elaboration.rs` 的 `check` 一般臂（推断 + `unify_catch`）加临时探针，
对失败的那次比较导出两侧（`quote` 后）：

```
EXP = Eq[Nat,
        match(match k {zero=>zero; succ n=>nat_add (succ n) (nat_mul (succ n) n)}) {…},
        succ( match k { zero   => nat_add n (nat_mul n k)
                        succ n => succ (nat_add (nat_add n (nat_mul n k)) n) } ) ]

INF = Eq[Nat,
        <第一个参数完全相同>,
        succ( match k { zero   => match( match k {zero=>zero; succ n=>nat_add n (nat_mul n n)} ) {…}
                        succ n => … } ) ]
```

**第一个参数完全相同；第三个参数差一层 `match`。**

## 5. 已证伪的假设（请勿重复尝试）

| # | 假设 | 证伪方式 | 结论 |
|---|---|---|---|
| 1 | `trans` 隐式参数无法推断 | 用**合法** `refl` 重测 `trans (refl) (refl)` | **假**：全部 Ok |
| 2 | `cong` 偏应用本身有缺陷 | `cong (nat_add x) e`（`e` 为参数） | **假**：Ok |
| 3 | 期望类型重锚（`force→quote→eval`）改变形态 | 探针 dump 往返前后 | **假**：均为 `Sum` |
| 4 | `add` 的卡住嵌套形态有问题 | `nat_add n (nat_add x k)` | **假**：Ok |
| 5 | `match` 分支里不能用 `trans` | 用合法参数版重测 | **假**：Ok |
| 6 | 需要 case-tree 规范化（第 8–12 轮的主力假设） | `compose_case_trees` 实测从未触发（消融后错误不变） | **假**：规则无效 |
| 7 | 需要原生 `Val::Nat`（第 28 轮） | 已按要求回退，且 L13a 仍失败 | **假**：非根因 |

### 5.1 我自己犯的用例错误（教训）

1. **`rfl[Nat] m` 非法**：`rfl` 的两个参数 `A`/`a` **都是隐参**，
   写 `rfl[Nat] m` 只填了 `A`，`m` 落到 `Eq a a` 的空位上 ⇒ 报
   「函数类型 vs Eq」。**这是正确的报错，不是缺陷**。
   正确写法：`refl[Nat] m`（`refl` 的 `a` 是显式）或 `rfl`（全隐式）。

2. **递归调用的类型必须与分支期望精确匹配**。常见错误：
   ```typort
   def q1(x: Nat, m: Nat): Eq[Nat] (nat_add x (succ m)) (nat_add x (succ m)) =
       match m { case zero => rfl; case succ(k) => q1 x k }   -- 非法！
   ```
   期望是 `Eq (add x (succ (succ k))) …`（两层 `succ`），
   而 `q1 x k : Eq (add x (succ k)) …`（一层）⇒ 差一层，应写 `cong succ (q1 x k)`。

3. **`match` 不能出现在类型位置**：
   `def f(...): Eq[Nat] (match k {…}) …` ⇒ `parse error: leftover token`。
   因此**无法用源码直接构造值层 `match` 形态的对照用例**——这是本轮卡住的直接原因。

4. **多 `def` 写在同一行**会 `parse error`；`def` 签名不能折行。

## 6. 当前状态

| 项 | 状态 |
|---|---|
| `cargo test --release --lib` | **1274 passed** |
| 默认构建 / `--features l13a` | 均通过 |
| prelude 未被改动 | ✅ |
| 工作区改动 | 20 项（11 源文件 + 9 文档），均为前几轮已验收的修复 |

## 7. 建议的下一步（按证据强度排序）

### A. 换观察手段（最直接）

现在用 `quote` 后的 **`Tm`** 观察值层形态，信息已被抹平。建议改为在
`unification.rs` 的 `(Val::Match, Val::Match)` 臂里**直接 dump `Val` 结构**：

- `scrutinee` 的形态标签（`Rigid` / `Match` / `SumCase`）
- `cases` 臂数与每臂模式的 `bind_count`
- `env` 长度

这样能直接看到「多的一层」到底是什么，而不是靠字符串猜。

### B. 对照 `EXP` / `INF` 的构造路径

`EXP` 来自 `trans` 的终点类型（经 `p2`/`p3` 化简）；
`INF` 来自递归调用 `mul_succ_left n k` 的类型。
需要确认：**`wrap_sub`/`force` 在展开 `nat_add (nat_mul n k) k` 时，
是否对 `nat_mul n k` 内部的中性 `k` 又做了一次 case split**。

### C. 暂缓并接受现状

`mul_succ_left` 是 prelude 中唯一失败的 decl；若接受它失败，
则 prelude 其余部分可用（`Nat`/`Bool`/`Eq`/算术/`String +` 均 Ok）。

## 8. 相关文档

| 文档 | 内容 | 状态 |
|---|---|---|
| `DELIVERY-l13a-prelude-2026-12-04.md` | 交付说明（11 项修复 + 未达成项） | 有效 |
| `case-tree-normalization-design.md` | case-tree 规范形推导 + Lean 骨架 | **结论已证伪**（见 §5 #6） |
| `l07-stuck-match-case-tree-composition.md` | 第一条分配律分析 | **实现无效**（见 §5 #6） |
| `l07-nested-match-same-scrutinee.md` | 第二条分配律（同 scrutinee 合并） | **未验证**（无法构造合法用例） |
| `l13a-prelude-round13.md` | 继续型精化 + meta 回滚 | 有效 |

## 9. 已确认修复的清单（供交接）

见 `DELIVERY-l13a-prelude-2026-12-04.md` §3，共 11 项，其中 3 项为**健全性**修复：

1. `quote` 有损读回被当作判等证据（L07 `lossy_readback` 护栏）
2. L13a verdict 无视 parse error / 桥丢弃声明
3. 命名隐参被擦成位置隐参（`id[NoSuchBinder = Nat] zero` 被假接受）

其余 8 项为功能修复（α-等价、`bind_cxt` 槽位、预算次序、`String +` 投影、
prelude 继续型精化、meta 泄漏、归约重试等）。