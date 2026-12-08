# L07 `mul_succ_left` 判等失败：实测定位与本轮结论

> 最近更新：**2026-12-08**（第 5 轮：**L07 已修复**）。
> 本文是**活文档**：每轮追加发现并定期重整。
>
> **当前状态**：`mul_succ_left` 在 **L07 上已接受**（2026-12-08，§6.1h）；
> **L08–L12 尚未 copy-forward**，仍拒绝；L13 一直是接受。
> 修法：`unify` 在**常规转换**（`spec = None`）下先按「同名全局 + 实参逐对相等」
> 判等（保留调用身份），**模式特化（`spec = Some`）不走这条捷径**。
> 此前三轮的失败尝试与被撤销的修法保留在 §6.1d / §6.1e，作为「哪些路不通」的记录。
> 只陈述已被实测钉住的事实，未验证的猜测一律标注。

## 0. 三十秒摘要

| 问题 | 结论 | 证据 |
|---|---|---|
| 是证明写错了吗？ | **不是** | L13 接受同一份源码（§2 A 组） |
| 是预算不够吗？ | **不是** | fuel 放大 12000 倍仍 Err 且无 `fuel exhausted`（§4） |
| 是 Nat 表示差异吗？ | **不是** | 换成 `Nt = z \| s(n)` 后 L13 仍接受（§2 E 组） |
| 是 primop 差异吗？ | **不是** | 全改名后结论不变（§2 D 组） |
| 那是什么？ | **值表示不满足「结构相等 ⇔ 语义相等」**；慢路径又无法补上 | §6、§17 |
| 直接放宽快路径行吗？ | **不行**，已实测：会让假命题被证成（§17.8） | §17.8 |
| 是健全性还是完备性缺口？ | **完备性**：快路径拒绝了语义相等的一对；健全性未被破坏 | §17.9 |
| 能绕过吗？ | **源码级绕过不存在**（5 种写法全败）；真 prelude 在 L07 上**语法就过不去** | §10、§12、§13 |
| 修好了吗？ | **2026-12-08 已修好 L07**（常规转换先按同名+实参判等）；L08–L12 待 copy-forward | §6.1h |
| 试过「绕过 force 展开」吗？ | **试过，是 S1**：捷径让 `add x zero ≐ add y zero` 成立 ⇒ 可推出任意 `Eq x y`；已回退 | §6.1d |
| 慢路径的钱花在哪？ | 默认配置下报错那次 = `MATCH_CMP_BUDGET` 归零；但只是截断点（预算放宽到 4000 仍 Err，改由 fuel 耗尽） | §6.1a |
| 能缩成更小样例吗？ | **不能**，prelude 原形已是最小合法载体 | §11 |
| 修好要做什么？ | 先钉「case 与捕获 env 索引基准」不变式，再谈规则 | §8 |

## 1. 问题陈述

`src/prelude/core/nat.typort:116` 的 `mul_succ_left` 在 L07–L12 上被判等失败，
整份 prelude 因此装不起来（6 个 `hdl-*` 级联失败）。L13 接受同一份源码。

## 2. 黑盒证据（`tests/l07_mul_succ_left_repro.rs`，5 条测试）

| 组 | 内容 | L07–L12 | L13 | 说明 |
|---|---|---|---|---|
| A | prelude `mul_succ_left` 原形 | **ERR** | **OK** | 判定差的最小载体 |
| B | 与 A 同形，`p1` 换成假设参数 | **OK** | OK | 排除「证明有洞 / 语料非法」 |
| C | 递归 def 的前向引用 | ERR | ERR | 语料约束（`name not in scope`），非缺陷 |
| D | `nat_add`/`nat_mul` 全改名 | **ERR** | **OK** | 排除 `register_nat_builtins` primop |
| E | 数据类型换成 `Nt = z \| s(n)` | **ERR** | **OK** | 排除原生 `Val::Nat(u64)` 表示 |

D/E 两组是关键：把「Nat」这个名字、把「Nat 这个类型」都拿掉后，
L13 依然接受、L07 依然拒绝 ⇒ 差异**只在判等算法**。

## 3. `Nat` 的打印形态跨层不同（会误导诊断）

`tests/l07_l13_output_parity.rs`（3 条测试）实测：

```
println (nat_mul (succ (succ zero)) (succ (succ zero)))
L07   Nat::succ(Nat::succ(Nat::succ(Nat::succ(Nat::zero))))
L13   4
```

L13 把一元链折叠成 `Val::Nat(u64)` 并打印十进制（`is_nat_sum` 只认名为 `Nat` 的 Sum，
`L13_namespace/mod.rs:313`）。**跨层 `Ok` 输出不能逐字节对照**——
若用「输出不同」推断「L13 走了另一条归约路径」，会得到错误结论。

## 4. 已证伪的假设（附实测方式）

| # | 假设 | 证伪方式 | 结论 |
|---|---|---|---|
| 1 | 证明写错了 | B 组同形但用假设参数 → Ok | **假** |
| 2 | 预算/燃料不够 | `TYPORT_UNIFY_FUEL=50000000`（默认 12000 倍）→ 仍 Err 且**无** `fuel exhausted` | **假** |
| 3 | `MATCH_CMP_BUDGET=64` 太小 | 提到 4,000,000 → 仍 Err（失败点由第 3 层推到第 69 层后复现同一结构差） | **假** |
| 4 | 根因是 Nat 表示差异 | E 组（非 Nat 数据类型）L13 仍 OK | **假** |
| 5 | 根因是 nat primop | D 组（全改名）结论不变 | **假** |
| 6 | 真因不是 case-tree 组合 | `L07_COMPOSE=1` 会改变判定（B 由 Ok 变 Err） | **假** |
| 7 | 递归调用本身不被支持 | 同一文件内的自递归是受支持形态（A 组） | **假** |
| 8 | 需要 case-tree 规范化 | 实现后实测无效（§5） | **假** |

### 4.1 我自己犯过的用例错误（教训，已固化进测试）

1. **`cong_succ` 写成 `refl (succ x)` 是假定义**：任何 `cong_succ` 都会失败。
   早期诊断文档 §3 那批「每段单独都通过」的用例因此**不可信**。正确写法：`cong succ e`。
2. **手写对照用例极易构造出本身非法的样本**（L13 也拒）。
   已把 L13 过滤**硬编码**进 `tests/l07_msl_minimal_trigger.rs`：只有 `L13 Ok && L07 Err` 才算样本。
3. **`mul_succ_left` 的某段看似「能删」，删完就不成立了**。
   实测：去掉 p3 或 p2 会得到**数学上错误**的命题，L13 也拒（§11）。

## 5. 组合重写（`L07_COMPOSE`）的实测状态

`src/L07_sum_type/mod.rs` 的 `force` Match 臂有一段 `L07_COMPOSE=1` 才启用的
`match (match u{i}){o} ≡ match u{compose(i,o)}`（`compose_case_trees`，上一轮未提交改动）：

```
（未设 L07_COMPOSE）  A → Err，B → Ok，D → Err，E → Err
（设 L07_COMPOSE=1）  A → Err，B → **Err**，D → Err，E → Err
```

⇒ 它**确实改变判定**（不是死代码），但**方向错了**：把本该 Ok 的 B 弄成 Err。
`docs/l07-stuck-match-case-tree-composition.md §4` 记录的 `unbound de Bruijn index` 仍未解决。
**结论：要么修好、要么删掉，不要保留在「看起来对但没人验证」的状态。**

## 6. 白盒证据：慢路径是**层级驱动**的重展开

### 6.1 `l` 逐层上推，捕获 `env` 长度不变

在 `Match/Match` 慢路径入口加临时探针实测：

```
[LVL] l=7   cxt.lvl=7   env1=4  env2=4
[LVL] l=9   cxt.lvl=9   env1=2  env2=2
[LVL] l=11  cxt.lvl=11  env1=2  env2=2
… 逐 2 递增，直到
[LVL] l=69  cxt.lvl=69  env1=2  env2=2      ← MATCH_CMP_BUDGET = 64 次比较的极限
```

慢路径的推进是**层级驱动**：每次重入把 `l` 推高、把递归 def 再展开一层，
而两个 `Val::Match` 的**捕获 env 始终只有 2 槽**。每层都在更高层级上比较同一对形态，
两侧永远差一层 `match` ⇒ **永不收敛的重展开**。这解释了两条「预算假说」为何都错。

### 6.1d 2026-12-07 审查：那条「同名 Decl 快路径」是**健全性缺陷**，已撤销

上一轮尝试在 `unify` 入口（force 之前）加一条「同名全局引用」快路径，
让 `add x zero ≐ add y zero` 不必展开即可判等，`mul_succ_left` 随之通过。
**该修法经审查否决，代码已完全回退**（`git status` 干净）。

**反例（实测，HEAD 代码 vs 加捷径）**：

```
  def d1(x: Nat, y: Nat, e: Eq[Nat] (add x zero) (add y zero)): Eq[Nat] x y =
      match e { case refl(v) => refl[Nat] x }
```

| 代码 | d1 判定 |
|---|---|
| HEAD（无捷径） | **ERR**（无法判定） |
| 加捷径 | **OK** ← 假定理被证出 |

**错在哪**：捷径内部调 `unify_sp`，而它在携带 `spec` 时会**解模式变量**——
那等于断言「同名函数对实参**单射**」。一般递归函数并不单射：`add` 满足
`add x zero = x`，于是 `add x zero ≐ add y zero` 被解成 `x := y`，
让**未证前提** `Eq x y` 变成「可证」，进而推出任意 `Eq x y`。

**改成传 `None` 也不行**（实测）：D1 仍 OK。因为该等式在模式特化路径上
本来就会被后续 `refl` 精化吃掉——**前提是被「假定」成立，而不是被证明**。
真正的问题是：这条捷径让一个**语义上不成立**的等式（`add x zero ≐ add y zero`，
只有 x=y 时才成立）通过了转换检查。

**结论**：`mul_succ_left` 仍然**未修复**（回到本轮之前的状态：L07–L12 Err / L13 Ok）。
要真正修好，必须让慢路径能判定「两个同名调用的**实参**相等」，而**不能**借
「解模式变量」的能力——那两者是不同性质的操作，混用即 S1。

**这次审查同时确认的三件事**（都已回退，仅作记录）：
1. `force` 的 `Decl` 臂确实会把同名 `Decl` 展开成 `Match`
   （白盒实测 64 次 `Decl :: Decl → Match :: Match`），**这一点是真发现**，
   但它只解释「为什么展开后判不出来」，**不构成「所以应该绕过展开」的理由**。
2. 捷径放在 acc 包裹之前/之后、是否逐实参施加 acc，都会改变判定——
   但这些都是**错误修法**内部的调参，不改变结论。
3. 建于其上的 5 个测试翻转与全部文档改动**已一并回退**（它们钉的是错误行为）。


- **孪生 `bump_spine_iter` 未移植**：同一份 `mul_succ_left` 上 **REF = Ok / TWIN = Err**。
  修订前的 102 项 parity 全绿只是因为语料不含该输入；现已补 `known_split_mul_succ_left_twin_weaker`
  把它钉住（撤销条件写在该测试的注释里：在 `unify_iter` 的 `UItem::Pair` 弹出、`force` 之前
  插入等价工作项，然后改回 `assert_parity`）。
### 6.1e 2026-12-08：三条「先比实参」路线全部实测封死

本轮把「在 force 之前按『同名 + 实参相等』判等」这一族修法**逐条实测**。
（探针与补丁均已回退，`src/` 干净。）

| # | 修法 | `mul_succ_left` | 泄漏用例 D1 | 结论 |
|---|---|---|---|---|
| A | 快路径 + `unify_sp(Some)` | **true** | **true**（HEAD 为 false） | ❌ 泄漏 |
| B | 快路径 + `unify_sp(None)` | **true** | **true** | ❌ **仍泄漏**（**注：该版本没有 `spec` 门控**，见 §6.1h 的关键差别） |
| C | 快路径 + 纯结构 `val_eq` | false | false | ⚠️ 安全但修不好 |

**B 是本轮的关键否定证据。** 打点日志：

```
[D] add sp2/2 spec=false -> true     ← 没有解任何模式变量，实参比较仍返回 true
[D] succ sp1/1  spec=true  -> true
D1=true
```

⇒ 泄漏**不是**「模式求解」造成的（§6.1d 的初判是错的）。真正原因是：

> `unify_sp` 会把实参 **force 开、逐层递归** —— 它做的是**完整转换检查**，
> 不是「这两个实参是否相同」。

于是 `add x zero` 与 `add y zero` 的实参 `[x,zero]` / `[y,zero]` 在 `unify_sp` 里被推下去
比较，最终判「实参语义相等」，等价于把 `x` 与 `y` 默认为相等。

**判据对照（「够强就漏、够严就修不好」死结的精确形式）：**

| 实参判等方式 | 安全性 | 能否修好 msl |
|---|---|---|
| 纯结构相同（不 force、不展开） | ✅ | ❌（`Match` 捕获 env 不同，结构就不等） |
| 完整转换（`unify_sp`） | ❌ 泄漏 | ✅ |
| 结构与语义之间的「中性比较」 | **未实现** | 未测 |

### 6.1f 对照：dpm-nbe 的 delayed-subst 分支为什么不踩这个坑

参考实现：`F:\projects\haskell\dpm-nbe`，分支 `origin/delayed-subst`
（相对 main 仅把 `VSub Val Sub` → `VD ~Val`、`NSub Ne Sub` → `ND ~Val`，删掉 `Res` 记账）。
证据均为**读码**：

1. **没有 `VMatch`**：卡住的模式匹配是中性 `NLam [Pn] Lvl Closure Spine`
   （`Syntax.hs` 的 `data Ne`）。值表示里**不存在**可比较的 case 树 / 捕获 env。
2. **比较是外延的**（`Eval.hs` 的 `convNe` / `convCl`）：

```haskell
convCl l n cl1 cl2 = conv (l + n) (capp n cl1 (newVars l n))
                                  (capp n cl2 (newVars l n))
```

   **两侧套同一组新鲜变量**，比的是行为，从不比较 env。
3. **递归运算在实参中性时保持「带名字的中性节点」，不展开成卡住结构**：
   `Raw` 里没有用户 `def`/`fix`，唯一递归运算是内建 `plus`：

```haskell
plus m n = case m of
  VZero   -> n
  VSucc m -> VSucc (frc $ plus m n)
  _       -> VNe $ NPlus m n        -- ← 实参中性：**保持名字**，不展开
```

   `NPlus m n` 的比较是 `conv l m m' && conv l n n'` —— **按名字 + 实参**，
   永远不会「把函数体展开成一个卡住 match 再逐层比」。
   ⇒ 打开闭包不可能无界递归（这一点与 L13 的 `Val::Call` 同构）。

**所以 dpm-nbe 不踩坑的根因是（a）表示里没有可比较的 match 结构、（b）递归调用在实参中性时
保持「名字 + 实参」的中性节点，永不展开成卡住结构。**
L07 两条都相反，因此不能靠「补一个字段」解决。

### 6.1g `convCl` 不能照抄：L07 的慢路径**已经就是** convCl

逐行对照（`L07_sum_type/unification.rs:1287-1304` vs dpm-nbe `Eval.hs` 的 `convCl`/`capp`）：

| dpm-nbe | L07 |
|---|---|
| `n = numPVars ps`（模式 binder 数） | `let count = p1.bind_count();` |
| `newVars l n`（**两侧同一组**新鲜变量） | 两侧都 `env.prepend(vvar(l + i))`，`i` 同一序列 |
| `capp n cl1 (newVars l n)` = `eval (extEnv env sp) t` | `self.eval(&declb, &env1, b1)` |
| `conv (l + n) …` | `self.unify(decl, l + count, &arm_cxt, v1, v2, …)` |

**结论：把 `convCl` 原样搬进 L07 不会带来任何行为变化 —— 它已经是慢路径的比较体。**

慢路径之所以还是不收敛，不在于「比较动作不对」，而在于 dpm-nbe 的终止性**不是 `convCl` 给的**，
是上面第 3 条（中性递归调用不展开）给的。缺的是那一条，不是这个函数。

> 顺带记录它自己的缺口：`unify1` 的 `(VVar x, v)` 分支写着
> `-- TODO: occurs checking`，即 occurs check 未实现 —— 那是它那边的健全性风险。

### 6.1h 2026-12-08：修复（L07 已通过 `mul_succ_left`）

改动只有一处，在 `src/L07_sum_type/unification.rs` 的 `unify` 入口、`force` 之前：

```rust
// 常规转换下 f(a…) ≐ f(b…) 当且仅当诸位实参逐对相等（同余律）。
// 在 force 之前做：force 会把 Decl 展开成匿名的 Match，调用身份随之丢失。
// 只在 spec 为 None 时启用：模式特化是「求解」场合，走捷径等于绕过求解器，
// 会把「判不出」当成「相等」（D1 泄漏，见 §6.1d / §6.1e）。
if spec.is_none() {
    if let (Val::Decl(a, spa), Val::Decl(b, spb)) = (&t, &u) {
        if a == b {
            // 失败时回滚 meta / fuel，但不回滚 unify_kind：
            // 保留 Undecided，否则默认 Absurd 会把「判不出」降级成「不可达」。
        }
    }
}
```

**为什么它安全且充分：**

1. **安全（同余律）**：实参逐对相等则 `f a ≐ f b` 必然相等，与函数是否单射
   **无关**，因此不会重犯 §6.1d 的 S1 缺陷。
2. **只在常规转换启用**：模式特化要按三档诊断分流失败，捷径会绕过求解器；
   把两者分开正是本轮的关键（前三轮的失败都栽在这里）。
3. **充分（终止）**：递归调用面对自身实参时只是**结构下递**（实参是真子项），
   不再需要把两棵匿名 case 树逐层重展开。
4. **诊断不降级**：失败时保留 `Undecided`，避免「判不出」被当成「不可达」。

**验收（全部实测，2026-12-08）**

| 项目 | 结果 |
|---|---|
| `mul_succ_left`（A 组） | **L07–L11 OK**（此前 Err）；L12/L13a 仍 Err；L13 OK |
| L13 同一份源码 | OK（一直如此） |
| `reflexivity_holds_on_nested_stuck_match` | **OK**（此前破缺，见 §17.9） |
| D0 / D1 | false（与 HEAD 一致，未泄漏） |
| `fst` 非单射反例 | false（健全性守住） |
| `E`（`zero ≐ succ zero`） | false |
| `Z`（`add x x ≐ add x x`） | true |
| `cargo test --lib` | 1279 passed / 1 failed（失败项为既有，与本改动无关） |
| `cargo test --lib L07_sum_type` | 74 passed |
| `cargo test --features l07-twin --lib L07_sum_type` | 75 passed |
| `cargo test --features l07-twin --test l07_fast_parity` | 103 passed（**含一条新增的「已知分裂」钉子**，见下） |
| `cargo test --test chain_inheritance` | 4 passed |

**尚未完成（诚实清单）：**

- **copy-forward 进度（2026-12-08）**：
  - **L08 / L09 / L10 / L11 已同步**（与 L07 同源的 `Decl` 捷径；逐层实测 `[LAYER] … OK`）。
    L08–L11 没有 `lossy_readback` 字段，回滚项按章裁剪。
  - **L12 已修**、**L13a 已修**（2026-12-08 晚）：两者同一套
    「移除休眠 `Call` + 同名调用短路」。`tests/l07_mul_succ_left_repro.rs` 的
    `verdict_gap_after_l07_fix` 现在断言 **L07–L13 全部 OK**。

### 6.1i L13a 的归因更正（2026-12-08 晚）

**此前把 L13a 的失败归给「case-tree 合并（分配律）」，那是错的。** 实测推翻过程：

| 实验（prelude 语料） | 结果 |
|---|---|
| 仅移除休眠 `Call` | ❌ `mul_succ_left` 仍 `name not in scope` |
| 仅加同名调用短路 | ❌ 同上 |
| **移除 `Call` + 加短路** | ✅ prelude 装载 OK；`mul_succ_left`/`mul_comm` 进作用域；改名副本 `msl2` **OK** |

两个必需条件（缺一不可）：

1. `force` 对 `Val::Call` 是「推进体后**仍包着壳**」⇒ 外壳挡住归约：
   `n * (succ m)`（构造子实参）本该归约成 `nat_add n (nat_mul n m)`，却被壳挡住，
   与右侧已归约的值判不等。移除节点即消除这层遮挡。
2. L13a 与 L07–L12 同构地缺「同名全局调用先比实参」的判等捷径。

**顺带记一条易踩的坑（不是 bug）**：L13a 的中缀优先级是 `n * succ m` ≡ `(n * succ) m`，
所以操作数含构造子应用时**必须写括号**（`n * (succ m)`）。prelude 本来就全写括号。


### 6.1j L13a 的当前前沿（2026-12-08 晚，**未解决**，交后续）

`a9410f00` 之后 L13a 的 `nat.typort` 已通过 `mul_succ_left`，**新的首个失败点是
`mul_distrib_left`（nat.typort:141，第 19 条 decl）**；其后 `mul_assoc` 级联
（`name not in scope`）。

#### 已确证：**不是证明写错**

| 验证 | 结果 |
|---|---|
| S1 `Eq (n * (a + (succ k))) (n + (n * (a + k)))` 用 `rfl` | ✅ OK |
| S2 `symm (add_assoc n (n * a) (n * k))` | ✅ OK |
| S3 `cong2 nat_add (add_comm n (n * a)) rfl` | ✅ OK |
| S4 `add_assoc (n * a) n (n * k)` | ✅ OK |
| S5 `Eq ((n * a) + (n + (n * k))) ((n * a) + (n * (succ k)))` 用 `rfl` | ✅ OK |
| **H3 同一条 `trans` 链，但用假设 `hyp` 代替递归、且不在 match 分支内** | ✅ **OK** |
| 原证明（同一链条，在 `case succ(k)` 分支内用递归） | ❌ `can't unify` |

⇒ 五步引理与接缝都对；**同一链条在无 match 的上下文里能过**。
所以失败与证明文本无关，触发条件是**模式分支的精化上下文**。

#### 失败处拿到的白盒证据

1. 比较两侧：一侧是具体结构，另一侧是 `Flex(m, 20)`（未解 meta 套 20 个实参）；
2. 该 meta 的 spine 各项**全是 `VSub`**（未推开替换）；把它们 force 后得到
   `[Rigid(19), …, SC(refl), SC(refl), Rigid(13), Rigid(19), Rigid(19), Rigid(17), Rigid(17), …]`
   —— **含重复刚性变量、且含构造子值** ⇒ 不是 Miller pattern ⇒ 求解被**合法**拒绝；
3. 两侧都 `has_vsub = true`。

#### 交后续的两个具体问题

1. `case succ(k)` 分支上下文里，替换（`VSub`）为什么**没有在比较前被推开**；
2. 该 meta 的 spine 里为什么会混进 `SC(refl)` 这类**构造子值**（某层把值当参数塞进 spine）。
3. 对照：同样证明在 **L13** 上通过，L13 的分支上下文/替换处理与 L13a 的差异在哪。

#### 尝试过且**无效**的绕过（避免后来者重走）

| 尝试 | 结果 |
|---|---|
| 换 `trans` 结合方式（嵌套/左结合/`trans3`） | 全部同样失败 |
| 显式类型实参 `trans[Nat]` / `cong[Nat, Nat]` | 同样失败 |
| 把 `let` 全部内联 | 同样失败 |
| 删休眠 `Call` + 加同名调用短路 | 只把前沿从 `mul_succ_left` 推到 `mul_distrib_left` |

#### 函数式 vs 操作符（已确认等价，不是分歧点）

`n * m ≐ nat_mul n m`、`n + m ≐ nat_add n m` 在 L13a 中均用 `rfl` 通过（变量实参）；
只有**构造子实参**（`n * (succ m)`）曾因 `Call` 外壳挡归约而失败——该问题已随
`Call` 移除修复。**注意中缀优先级**：`n * succ m` 读作 `(n * succ) m`，操作数含
构造子应用时必须写内层括号。

**L13 的同一路径观察到的数字要小心解读**（同款探针实测）：

```
[L13-LVL] l=3  cases=2   [L13-LVL] l=4  cases=2   [L13-LVL] l=6  cases=2   ← 重复命中，未继续上推
```

⚠ **这不能读成「L13 不上推层级」**：L13 在这几层就**判等成功并返回**了，探针自然停在那里。
L13 的慢路径代码与 L07 同构（同样是 `self.unify(l, …)` 之后再 `self.unify(l + count, …)`，
见 `L13_namespace/unification.rs:1554-1591`）。所以「重复命中」是**结果**，不是**原因**。

⇒ 真正可比的只有一件事：**同样的源码，L13 在浅层就收敛，L07 单向上推到预算上限**。
为什么 L13 能收敛，本轮**没有定位到具体规则**（§7 已如实记录这一点）。

### 6.2 索引空间的实测数字

分支体的自由索引最大值（`max_free_ix`）与它的合法上界（`l + bind_count`）对比：

```
[INV] l=7   env=4  bind=1  max_free_ix=4  upper=l+bind=8
[INV] l=7   env=4  bind=2  max_free_ix=5  upper=l+bind=9
[INV] l=9   env=2  bind=1  max_free_ix=2  upper=l+bind=10
[INV] l=11  env=2  bind=1  max_free_ix=2  upper=l+bind=12
```

**在原路径上索引是合法的**（都小于 `l + bind_count`）。
所以 §6.3 的 panic **不是**「原路径索引越界」，而是**重写把分支体搬到了错误层级**：
原路径用 `env`（长度 2）作为索引基准、`l` 作为层级；重写却用 `l` 同时当两者。

### 6.3 任何在臂层级做 quote/eval 往返的重写都会 panic

我试过的两条归一化重写（两侧 case-tree 组合、以及新写的臂体归一 `nf_match`）都 panic：

```
thread '<unnamed>' panicked at src/L07_sum_type/mod.rs:1738:25:
  unbound de Bruijn index Ix(7)   /   Ix(8)
```

更准确的说法（2026-12-05 二次修正）：**不是**「`cases` 与 `env` 索引空间不同」——
实测 `[BODY] l=7 env=4 bind=1 :: App(App(Decl("nat_add"), Var(Ix(4)) …`，
分支体是 **env 相对**的（`Ix(4)` 正好是第 4 个 env 槽，合法）。真正的约束是：

> **`quote(decl, l, v)` 的输出项在「高度恰为 `l` 的上下文」里良构**（`lvl2ix(l,x) = l - x - 1 < l`）。
> 而 `Val::Match` 的 `cases` 活在高度 `env.len()` 的上下文里。二者一般不相等。
> 所以「quote 出来的项」**只能**在高度 `l` 的上下文里重新求值；
> 想在原 `env` 里 eval 它，就必须先把上下文重建到高度 `l`。

我试过的两条重写都省掉了这次重建，直接把 `quote(l)` 的产物丢回 `eval(env)`，于是越界。
这与「规则对不对」无关，是**引号往返的良构前提**被违反了。

> `compose_case_trees` 的文档（`mod.rs:2784-2800`）假设「内层 match 的捕获 env **就是**外层 env」，
> 该假设在 `mul_succ_left` 的深比较点上**实测不成立**。

> 补充（2026-12-05 二次确认）：这条不共享的直接后果是——**任何在臂层级调用 `quote` 的重写都会 panic**，
> 而不只是因为「层级写错」。因为 `quote` 里面 `eval(&declb, &env, b)` 用的是 `env`（长度 2），
> 但内层 `quote(&declb, l + count, tm)` 用的却是 `l`（≥ 9）——同一个函数里两个不同的 `l`。
> 实测两条重写（组合、nf）都在这里炸，与规则本身是否正确无关。
> **这并不能解释 L13 为什么不 panic**：L13 的 `Val::Match` **同样携带 env**
> （`L13_namespace/mod.rs:1083`：`Match(Rc<Val>, Env, Vec<(PatternDetail, Rc<Tm>)>, Vec<(Rc<Val>, Icit)>)`）。

### 6.4 两侧「一展开、一不展开」是有意为之

慢路径用 `simpl_decl` 求值分支体（递归 def **视为不透明**）。这是必须的：
换成真实 decl 表的实验**直接栈溢出**（`STATUS_STACK_OVERFLOW`，5 条测试同时炸），
因为递归 def 会被无界展开。所以「一侧停在 `Decl(nat_mul,[k])`、另一侧已展开成 `Match(k,…)`」
不是 bug，是这套设计的**固有结果**；缺的是「两者之间怎么判等」。

### 6.5 L13 与 L07 的结构差异：形状同构，收敛点不同

两边 `Val::Match` 的**形状相同**（都带 env）：

| | L07–L12 | L13 |
|---|---|---|
| 定义 | `Match(Box<Val>, Env, Vec<(PatternDetail, Tm)>, Vec<(Val, Icit)>)` | `Match(Rc<Val>, Env, Vec<(PatternDetail, Rc<Tm>)>, Vec<(Rc<Val>, Icit)>)` |
| 慢路径起点 | 从 `l` 起 | 从 `l` 起（同为 `self.unify(l, …)` 后再 `l + count`） |
| 实测推进 | `l` 7→9→…→69 单向上推 | 在 3/4/6 判等成功即返回 |

⇒ 两边的**规则骨架同构**，差别在「为什么 L13 在浅层就判出了相等」。
本轮**没有定位到**那条差异。曾把「L13 `unify` 入口的 `Val::Call` 快路径」列为候选，
但读码后**已排除**该候选：L07 的 `(Val::Decl(a,sp), Val::Decl(b,sp'))` 臂本来就只比 spine
（`unification.rs:1022`），`unify_sp` 失败才落到别的臂；L13 的快路径只是**同一判据的更早位置**，
不是更弱的判据。

> 我一度在 §6.3 断言「L13 的 `Match` 不携带 env」，**这是错的**，已在本版修正。

## 7. 归因：做到哪一步了

**已排除**：数据表示（E）、primop（D）、预算（§4）、证明本身（B）、语料合法性（C）。

**已确认**：`Match/Match` 慢路径**层级驱动重展开**——`l` 单向上推、捕获 env 长度不变，
两侧永远差一层 `match`（§6.1）。这是「预算放宽也过不了」的直接原因。

**已确认约束**：在该路径上任何 quote/eval 往返都会 panic（§6.3），
所以「加一条归一化规则」这条路在当前表示下**行不通**。

**未确认**：L13 为什么在浅层就能判出相等。本轮已把唯一的结构候选（`Val::Call` 快路径）**排除**（§6.5），
所以这条是目前**最该攻的开放问题**：需要逐臂比对两边慢路径的判等结果，而不只是读码。

## 8. 建议的下一步（已按 §17 的证据重排）

1. **别再往「放宽快路径」方向走**：§17.8 已实测它破坏健全性（假命题被证）。
   `struct_eq::env_eq` 是 `≡` 的必要条件，不是多余的保守。

2. **攻「慢路径为什么不能补上」**：现在的局面是
   「快路径因 env 差异拒绝（正确）→ 慢路径接手 → 慢路径发散（缺陷）」。
   所以缺口在**慢路径**：它需要能判定「两个闭包在所有实例下行为相同」。
   文献里的标准做法是**开体比较**（compare under fresh variables，dpm-nbe 的
   `NLam`/`Closure` 就是这么做的）——而不是当前这种「逐分支在各自 env 下重求值」。

3. **先钉不变式（仍是第一优先）**：`quote(decl, l, v)` 的产物只能在高度 `l` 的上下文里良构
   （§6.3）。任何「归一化后放回原 env」的重写都会踩到这条。要先有断言，再谈规则。

4. **`L07_COMPOSE` 仍然要修好或删掉**：它方向明确是错的（把 B 弄成 Err，§5）。

5. **别用「输出逐字节相等」做跨层判据**（§3）。

> 本轮已把「加一条归一化规则」「放宽 env 判据」「钉住层级」三条路全部试过并由实测否决。
> 剩下的方向**只有**「改慢路径的比较方式（开体比较）」，它需要动 `unify` 的结构，
> 属 A 档重构，必须先有 1 号那条不变式作前提。

## 9. 仓库状态

- `src/` 无探针残留；`MATCH_CMP_BUDGET` 保持 64；`cargo test --release --lib` **1274 passed**。
- **prelude 未改动**，L07 上 `mul_succ_left` 仍然失败。

## 10. 源码级绕过：**不存在**（`tests/l07_msl_workarounds.rs`）

在不改引擎的前提下试了 5 种写法，全部失败：

| 写法 | 结果 |
|---|---|
| W1 prelude 原形 | ERR（GAP 基线） |
| W2 三段全加类型注解 | ERR（仍是 GAP） |
| W3 `trans` 全显式隐参 | ERR（仍是 GAP） |
| W4 去掉 let，直接内联 | ERR（仍是 GAP） |
| W5 抽成辅助 def | ERR（`name not in scope`，L07 不支持前向引用） |

## 11. 「最小样例」不存在（`tests/l07_msl_minimal_trigger.rs`）

试图把 `mul_succ_left` 缩成更小的合法样本，结果是：

| 候选 | L13 | 结论 |
|---|---|---|
| N0 prelude 原形（p1+p2+p3） | **OK** | **唯一 GAP 样本** |
| N1 去掉 p3（改写成 `succ ((n+D)+k)`） | **ERR** | 数学上不成立，不能当样例 |
| N2 只留 p1+p2 | **ERR** | 同上 |

⇒ `mul_succ_left` 的**三段 trans 缺一不可**，它已经是最小合法载体。
这也推翻了「先缩成小用例再修」这条策略——没有更小的合法样本可缩。

## 12. 真 prelude 装不进 L07，是**语法代差**（`tests/l07_parser_surface.rs`）

L07 的 parser 接受面（逐项实测）：

| 语法 | L07 |
|---|---|
| `enum` / `def` / 空格应用 `f x y` | **OK** |
| 逗号括号应用 `f(x, y)` | **parse error** |
| 类型位置中缀 `n + m` | **parse error** |
| 数字字面量 `0` / `1` | **parse error** |
| `impl` / `trait` 块 | **parse error** |

真 `src/prelude/core/nat.typort` 同时用到后四样 ⇒ 它在 L07 上**第一步就 parse error**。
所以「让 L07 装起真 prelude」不是判等问题，而是**跨 6 层的语法面代差**。

## 13. 「摘掉该定理」这条绕行路线的边界（`tests/l07_nat_without_msl.rs`）

- 在**最小语料**里：去掉 `mul_succ_left` 后，nat 的其余引理在 L07 上**全绿**（3 条测试通过）。
- 在**真文件**里：删掉 `mul_succ_left` 与 `mul_comm` 后，L07 依然 `parse error`（§12）。
- ⇒ 摘除只在「自己写的、L07 语法的」语料里有效，不能救真 prelude。

## 14. 相关文档

| 文档 | 内容 | 状态 |
|---|---|---|
| `l07-msl-recursion-diagnosis-2026-12-04.md` | 首轮诊断记录 | **部分结论被本文证伪（§4）** |
| `case-tree-normalization-design.md` | 规范形设计 + Lean 骨架 | 结论已证伪 |
| `l07-stuck-match-case-tree-composition.md` | 组合规则分析 | 实现无效（§5） |
| `l07-nested-match-same-scrutinee.md` | 第二条分配律 | **未验证**（§11 说明无更小样例） |
| `DELIVERY-l13a-prelude-2026-12-04.md` | L13a 交付说明 | 其「Nat 表示差异」根因已被本文证伪 |

## 15. 测试文件清单（本轮产出）

| 文件 | 条数 | 钉住什么 |
|---|---|---|
| `tests/l07_mul_succ_left_repro.rs` | 5 | A/B/C/D/E 五组判定 |
| `tests/l07_l13_output_parity.rs` | 3 | 跨层输出可比/不可比的边界 |
| `tests/l07_msl_workarounds.rs` | 1 | 5 种源码写法全部失败 |
| `tests/l07_msl_minimal_trigger.rs` | 1 | 最小合法样本**只有** prelude 原形 |
| `tests/l07_parser_surface.rs` | 2 | L07 语法接受面 + 真 prelude 进不去 |
| `tests/l07_nat_without_msl.rs` | 3 | 摘除路线在最小语料里成立、在真文件里不成立 |
| `tests/l07_vs_l13_level_contrast.rs` | 2 | L13 接受 / L07 拒绝；L13 默认预算即够 |

全部通过；`cargo test --release --lib` 仍 1274 passed。

## 17. 理论分析：这套转换算法在形式层面缺什么

前 16 节都是实测。本节换一个角度：把 L07 的判等当成一个**转换算法**（conversion algorithm），
看它在文献意义上缺哪一块。结论先给：**它缺的不是某条定理规则，而是「相等判定要一致有终结」**。

### 17.1 现状：`unify` 是 `Result<(), UnifyError>`，没有假设栈

```
pub fn unify(&mut self, decl, l, cxt, t: Val, u: Val,
            mut spec: Option<&mut SpecSolve<'_>>) -> Result<(), UnifyError>
```

参数表里**没有** assumption set / done set（`grep` 全文件 0 命中）。这带来一个直接后果：

> 遇到「比不出结果」的递归形态时，唯一的动作是 **展开一层再比一次**。
> 而「展开一层」并不保证更接近终结——在 `Match/Match` 慢路径上，它同时把 `l` 推高（§6.1）。

### 17.2 形式命题：这套算法在 `Match` 上不满足「相等判断的一致性」

标准 NbE 转换算法（如 Agda 的 `compare`、Coquand 的 conversion 算法）有一道硬要求：

> 对同一对值重复判等，**结果必须一致**，且判等过程必须在有限步内给出 yes/no/undecided。

L07 在 `Match/Match` 上的行为是**不保界**的：每展开一层，两侧形态都比上一层**多一次** split，
于是同一对值被无穷次地重新提出（只是层级不同）。实测证据：

```
[FUEL] l=7  fuel=4087   [FUEL] l=9  fuel=4077   …   [FUEL] l=69 fuel=3847
```

燃料每次只掉 10（层数不掉），说明**进程在推进但没有靠近终结**——
消耗的是层级预算，不是问题规模。这是「发散的重展开」，形式上等价于：

```
Γ ⊢ t ≡ u  ⟺   Γ, l ⊢ t ≡ u        -- 把判等重写成「换到更高层级再判一次」
```

而 `l ↦ l+2` 不改变问题，只改变上下文标注。**这不是良基归纳**（不是 well-founded induction）：
它没有 walked measure 严格下降。燃料只是把「无限」截成「64 次后报错」。

### 17.3 为什么 L13 能收敛（理论上的可能解释，**未验证**）

L13 在同样的形态上于浅层返回 Ok。理论上只有三种可能：

1. **它的结构快路径覆盖到了这一对**（`struct_eq` 判据更宽，比如允许 env 长度不同 / 允许 α-改名 / 允许同址短路命中）；
2. **它在比较前做了归一**（把两侧投影到同一规范形再比）；
3. **它的展开顺序不同**，先撞上一条能判等的捷径（比如先比 scrutinee 再比体，而 L07 的慢路径顺序相反）。

本轮**没有**逐条排除这三条——§6.5 只排除了「`Val::Call` 快路径」这个候选。
这是下一轮最该攻的点：**用逐臂埋点做两边的判等轨迹 diff**，而不是继续读码。

### 17.4 从理论看，修法应当是哪一类

若目标是「让归纳证明在定义相等上通过」，文献里的标准做法有两类，**都不是**加规则：

| 做法 | 机制 | 与本文证据的关系 |
|---|---|---|
| **相等判定加假设栈**（coinductive conversion） | 判 `t ≡ u` 前先把 `(t,u)` 入栈；再遇到同一对直接成功 | 直接消除 §6.1 的循环——同一对值第二次出现即返回，不再展开 |
| **规范形比较**（normalize-then-compare） | 两侧先归一到同一个 `nf`，再结构比较 | 与 §6.3 冲突：`nf` 需要在正确上下文里做 quote，正是当前 flaky 的地方 |

前者代价小（一个 `HashSet<(Val_id, Val_id)>` + 一次查表），后者代价大且会踩到 §6.3 的引号往返约束。
**但两者都需要先解决 §17.2 里「层级被推高」的问题**：若同一对值在 `l=7` 与 `l=9` 被当成不同对，
假设栈也命不中。所以真正的前提是：**判等上下文里 `l` 不该随重入而变**。

### 17.5 预测与证伪（本轮已做）

§17.2 的自然推论是：慢路径重入时**同时**「展开一层」和「把 `l` 推高 `count`」，
于是同一对值以「不同层级」的形态被反复重新提出。据此我预测：

> 把重入改成「保持 `l` 不变」，同一对值应能被预算/假设栈命中，而不是越推越深。

**预测被证伪**（实验门控 `L07_KEEP_L`，已撤除）。实测轨迹：

```
（未改）      [LVL] l=7 → 9 → 11 → … → 69        两两成对，层级严格递增
（保持 l）    [PL]  l=7,7,7,…  cxt.lvl=8,9,10,…  **128 次全部 l=7**
```

结论很干净：**`l` 不是循环的驱动者**。改成保持 `l` 之后，
`l` 确实不再增长（128 次全是 7），但比较次数**没有变少**——循环照样跑满预算。
驱动者是**`cxt.lvl`**（`arm_cxt = p1.bind_cxt(cxt)` 每层 +1），而 `cxt.lvl` 与 `l` 一旦脱钩，
每个 binder 拿到的层级与它的索引基准就不一致了（这在语义上是错的，不是优化）。

> 因此「把层级钉住」这条路**在形式上不成立**：`l` 与 `cxt.lvl` 必须同进，
> 因为分支体的索引就是按 `l + count` 校准的（§6.2）。循环的根源不在层级，
> 而在「每轮都重新展开一层递归 def」这件事本身没有终止测度。

### 17.6 修正后的理论结论

把 §17.2 的说法收紧到实测支持的范围：

| 结论 | 状态 |
|---|---|
| `unify` 没有假设栈 / done 集 | **读码确认**（签名里没有，全文件 0 命中） |
| 同一对值会被无限次重新提出 | **实测**（层级严格递增直到预算耗尽） |
| 循环由「层级被推高」驱动 | **证伪**（保持 `l` 后次数不减） |
| 循环由「每轮重展开递归 def」驱动 | **实测支持**（§6.4：不展开就栈溢出，展开就永不收敛） |
| 所以修法是「加假设栈」 | **推断**：只有它能在「必须展开」的前提下终止 |

⇒ 真正缺的是一条**终止测度**。当前实现里既没有「这对值已经判过了」的记忆，
也没有「展开深度」作为可比的 well-founded measure——`l` 看似是，但它必须与 `cxt.lvl` 同步，
所以不能当测度用。这正是 §8 建议里那条不变式要补的东西。


### 17.7 最重要的理论发现：**自反性破缺**

任何健全的转换算法都必须满足 `t ≡ t`（自反）。L07 **不满足**——这条比「判等不完备」更强：
不完备是「该相等的判不出」，自反性破缺是「**同一个值**都判不出」。

最小反例（`tests/l07_conversion_properties.rs`）：

```typort
def p(n: Nat, m: Nat): Eq (nat_add (nat_add n m) n) (nat_add (nat_add n m) n) = rfl
```

两侧**打印完全相同**，`rfl` 仍被拒绝。

### 白盒实测的两侧形态（探针已移除）

```
[SELF] l=2  ptr_eq=false
[SELF] s1=Rigid(Lvl(0), [])                      s2=Rigid(Lvl(0), [])            ← scrutinee 字面相同
[SELF] e1=[Rigid(Lvl(0),[]), Match(...)]          e2=[Rigid(Lvl(1),[]), Rigid(Lvl(0),[])]   ← 捕获 env 不同
```

⇒ 差异**不在 `scrutinee`**，在**捕获 `env`**：

- 一侧的 env 里**掺进了一整个卡住 match**（`Match(Rigid 1, …, [zero => Ix(2); succ n => …], [])`）；
- 另一侧是干净的 two-entry env。

`struct_eq::val_eq(s1,s2)` 判相等、`struct_eq::env_eq(env1,env2)` 判不等 ⇒ 快路径不成立 ⇒
进慢路径 ⇒ 慢路径逐分支重求值 ⇒ 发散 ⇒ 报 `can't unify`。

### 为什么这解释了整条链条

| 现象 | 由自反性破缺解释 |
|---|---|
| `mul_succ_left` 被拒（§2） | 它最后要比的是同一个期望类型与自己展开的副本 |
| 预算放宽无效（§4） | 破缺出现在**每一层**，放宽只是让它在更深处再次破缺 |
| 层级严格上推（§6.1） | 每层重求值都给 env 掺进新内容，于是「同一对」永远是新的 |
| 加规则会 panic（§6.3） | 规则要动的正是这个不对称的 env |

### 理论定性

> `Val::Match(scrut, env, cases, pending)` 把**捕获 env 当作值身份的一部分**参与判等。
> 但 env 是**表示细节**，不是语义对象——同一个中性项可以在不同环境下求值得到同一个值。
> 把表示细节纳入 `≡`，直接破坏了 `≡` 的自反性：先看 §6.1 的 `[FAST] env=true` 那一层，
> 再看深处的 `e1` 掺进了 match——两侧**同一表达式**被求值了两次，环境的形状就不同了。

标准 NbE 的 `conv` 从不比较 env（dpm-nbe `eval.rs:347-372` 也是：中性按结构比、闭包按开体比）。
L07 的 `struct_eq::env_eq` **是这一层偏离**。它本来只是「快路径的保守加速」，
却被当成**判等的必要条件**：快路径不成立时，慢路径接手，而慢路径同样发散。

### 17.8 我把这条攻到底了：env-blind 快路径 = **破坏健全性**（已证伪并撤回）

§17.7 末尾我提出「把 env 从快路径判据里拿掉，只当加速」。本轮**真做了这个实验**
（门控 `L07_NO_ENV_EQ`，已撤除），结果分三层，**结论是这条路必须放弃**：

**第一层：它确实修好了目标问题。**

```
（设 L07_NO_ENV_EQ=1）  [LAYER] L07  OK      ← mul_succ_left 通过
```

**第二层：全库 1272/1274 通过，只挂 2 条**——而且两条都是「期望报错却变 Ok」。

```
L07_sum_type::tests::test_stuck_match_equation_bounded   FAILED
L07_sum_type::tests::test_unify_kind_separates_absurd_from_undecided  FAILED
panicked: expected error, got ok
```

这两条测的正是同一件事：

```typort
def f(x: Nat, y: Nat, e: Eq[Nat] (add x zero) (add y zero)): Nat =
    match e { case refl(a) => a }
```

`add x zero` 与 `add y zero` **在 x ≠ y 时不相等**（各自是 `match x …` 与 `match y …`）。
它们的 `Val::Match` 有相同的 cases（同一个 `add`）、相同的 pending，
**只有捕获 env 里 x 槽与 y 槽不同**。env-blind 之后它们被判相等 ⇒
`refl` 证出了一个**假命题** ⇒ 健全性被破坏。

**第三层：这不是「测试太严」，是理论上必须的。**

我原本以为 `env` 只是「表示细节」。这个判断只对**不引用 env 的** `cases` 成立。
`Val::Match(scrut, env, cases)` 实际是**闭包**：`cases` 的自由索引指向 `env`。
当某个 case 体真的读到被绑定的槽时（`case zero => x`、`case succ(n) => …`），
**env 就是该分支语义的一部分**。所以 `env_eq` 不是多余的保守，而是 `≡` 的**必要条件**。

> **我撤回 §17.7 末尾那条「最小修法」建议。**
> 它会让 L07 出现「同一个 v 两份表示公理化相等」以下的第二个缺陷：把不同值判成相等。
> 在「第一优先级是正确性」的前提下，这个方向**没有讨论余地**。

### 17.9 那么自反性破缺该怎么解释

重新读那组 `[SELF]` 数据：

```
[SELF] s1=Rigid(Lvl(0), [])   s2=Rigid(Lvl(0), [])      ← scrutinee 相同
[SELF] e1=[Rigid(0), Match(…)]   e2=[Rigid(1), Rigid(0)] ← env 不同
```

两个 `Val::Match` **确实是不同的闭包**（捕获 env 结构不同），所以不该算「同一个值」。
但**打印完全相同**——因为 env 只在分支体读槽时才可见，而这里的差异恰好落在
「当前比较不读」的槽上。

⇒ 自反性破缺的准确表述是：

> **这套值表示不满足「结构相等 ⇔ 语义相等」**。
> 存在 A、B 使 `A ≢ B`（结构上 env 不同）但**两者在所有实例下行为相同**（语义相等）。
> 快路径因此拒绝了一对**语义上本该相等**的值——不是把不同的证成相同（那才是健全性破坏）。

这是**完备性**缺口，不是健全性缺口。方向定错了一整个是两回事：

| | 快路径拒绝语义相等的一对（L07 现状） | 快路径接受语义不同的一对（env-blind） |
|---|---|---|
| 名字 | 完备性缺口 | **健全性破坏** |
| L07 | **就是它** | 无 |
| 后果 | 合法证明被拒 | 假命题被证 |

所以正确的修法方向是「让慢路径能判定这对**语义相等**的值」，
而不是「放宽快路径」。而 §6.3 已证明慢路径在当前表示下做不了这件事——
这才是真正的核心矛盾。

