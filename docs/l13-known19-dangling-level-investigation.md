# known-diff #19 定位报告（L13 panic：卡住 match 被外层变量实参应用）

> 2026-11-27（R7）。来源：L12 `tests.rs::test_stuck_match_applied_with_outer_binder`
> 回灌到 L13 后直接 panic。本文件记录**二分定位**结果与当前结论。
> 结论先给：**L13 有、L12 没有**的真回归（L12 的同名测试今天仍通过，见 §4）。

## 1 症状

```
thread '<unnamed>' panicked at src/L13_namespace/mod.rs:1676:9:
lvl2ix: level 1 is out of scope for a context of level 1 — a dangling
elaboration-time variable leaked into a quote (see docs/l13-typeclass-instance-nat-param-bug.md)
```

触发程序（最小形态，`run(&src, 0)` 无 prelude 口径）：

```
enum Nat {
    zero
    succ(x: Nat)
}

def pick(n: Nat): Nat -> Nat =
    match n {
        case zero => k => k
        case succ(k) => k => succ k
    }

def test(m: Nat, j: Nat): Nat = (pick m) j
```

## 2 二分结果（全部实测）

| 变体 | 程序要点 | 结果 |
|---|---|---|
| A | `def test(m: Nat): Nat -> Nat = pick m`（部分应用） | **Ok** |
| B | `let p = pick m; p`（部分应用 + let 绑定） | **Ok** |
| **C** | `(pick m) j`（完全应用，实参是**变量**） | **panic** |
| D | 单臂 match（`case zero => k => k`）+ 完全应用 | `Err`（非穷尽，属另一条信息） |
| E | 完全应用，但分支体**不使用** binder（`k => zero`） | **panic**（⇒ 与"用不用 k"无关） |
| F | 完全应用，实参是**常量** `(pick m) zero` | **Ok** |
| G | 三层应用 `((pick m) j) h` | **panic** |

⇒ 触发条件收敛为：**卡住 match（来自参数化 def）被外层以「变量」实参完全应用**。
"部分应用"与"常量实参"都不炸。

## 3 与 L12 的对照

L12 的 `v_app` 对 `Val::Match` 有 **pending 累积**臂（`mod.rs:422-423` 的
`Match(Rc<Val>, Env, cases, pending)`）：分支选中前先把应用实参存进 `pending`，
选中后在值层逐个应用——注释里写明"项层 splice 会把实参自由变量引到错误上下文"。

L13 的 `Val::Match(_, _, _)` **没有 pending 字段**（孪生 `XCell::Match` 同样没有），
应用时走的是**项层 splice**（`v_app` 把 `App(body, quote_l(u), i)` 拼进每个分支体）。
这正是 L12 注释里警告的那条路径——**实参的自由变量被引到分支体上下文**，
于是在 `quote` 时算出越界层级 → `lvl2ix` panic。

**精确的 panic 行（R19 定位）**：`mod.rs:4437` 的

```rust
Val::Rigid(x, sp) => self.quote_sp(decl, l, Tm::Var(lvl2ix(l, *x)).into(), sp, nat_dec),
```

即 `quote` 在层级 `l` 下遇到一个 `Rigid(x)` 且 `x >= l` —— **深层上下文的变量出现在浅层
quote 里**。splice 把外层实参（在 `l+1` 层）塞进分支体（在 `l` 层），于是分支体里那个
变量被当作 `l` 层引读，`lvl2ix` 下溢。这不是 `lvl2ix` 的判断错，是**值层上下文错位**。

> 注意：这是**机制差异**（L13 少了 pending 机制），不是"L13 忘了修某个小 bug"。
> 它同时解释了为什么 L13 孪生 `XCell::Match` 也没有 pending（两版一致地少）。

## 4 证据：L12 今天仍然通过

```
cargo test --release --lib L12_canonical::tests::test_stuck_match_applied_with_outer_binder
→ test result: ok. 1 passed
```

## 5 修法方向（未实施，需产品决策）

**方案 A（对齐 L12）**：给 `Val::Match` 加回 `pending: Vec<(Val, Icit)>`，`v_app` 命中
Match 时先累积、分支选中后再在值层应用。**改动面实测（R19 清点）**：

| 项 | 数量 |
|---|---:|
| `Val::Match(` 出现处（参考版） | **35** |
| `XCell::Match {` 出现处（孪生） | **22** |
| 合计需改的 Match 相关点 | **57** |

其中真正要改的是：`Val::Match` 的**构造点**（加 `pending: Vec::new()` 或传实参）、
`v_app`/`force` 的 Match 臂（累积/消费 pending）、`quote`/`rename`/`unify` 的 Match 臂
（多数只需 `..` 忽略新字段），以及孪生 `XCell::Match` 的对称改动。
**这是 B 级改动**（动值表示），且必然改 `normalize` 的中间形态。

**方案 B（局部兜底）**：`lvl2ix` 越界时降级成"打印索引/退化形态"而不是 panic。
好处是 LSP 不再崩（用户可见收益），坏处是把"值层上下文错位"藏起来——**不建议单独做**：
报告里 `lvl2ix` 的注释已经点明"越界 = 悬空 elaboration 变量"，压掉 panic 等于掩盖它。

**方案 C（先不修）**：登记为 known-diff（现状），等 HDL/prelude 路径真被这个形态打到
再动。当前 625 个 lib 用例与 5/5 examples 都不触发它。

> 建议：**先做方案 C**（本轮已登记），并把 §2 的二分表钉成测试
> （`tests/l13_probe_known19.rs`，带 `#[ignore]` 的期望失败），这样一旦有人修好，
> 测试会立刻提醒"可以翻绿了"。

## 6 复现命令

```powershell
cargo test --release --test l13_probe_known19 -- --nocapture
cargo test --release --test l13_inherited_from_l12_b -- --ignored test_stuck_match_applied_with_outer_binder
```
