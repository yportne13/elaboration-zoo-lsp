# dpm-nbe / `delayed-subst` 分支调研 —— 与 L07 对照

> 调研对象：<https://github.com/KonjacSource/dpm-nbe> 的 **`delayed-subst`** 分支
> （HEAD = `a0af463`，2026-11-26，"Delete Redunant files"）。
> 对照对象：本仓库 `src/L07_sum_type/`（参考版 + `bump_spine_iter` 孪生）。
> 本文所有数字都是**本机实跑**（GHC 9.10.2 / stack lts-24.3 / Windows 10，`-O2`），
> 复现脚本见 §10。未被我实测覆盖的结论都标了【文档】或【读码】。

---

## 0. 一句话结论

**`delayed-subst` 是 dpm-nbe 作者对自己 `main` 分支的一次替换表示实验，方向与 L07 完全一致，但走到了比 L07 更远的位置。**

- `main`:  `Val = ... | VSub Val Sub` + `Ne = ... | NSub Ne Sub` + `frcS`（严格的按需推进）+ `data Res = Res Val !Bool`（进度标记）。
- `delayed-subst`: 删除 `VSub/NSub/frcS/Res`，换成 **`Val = ... | VD (~ Val)` + `Ne = ... | ND (~ Val)`**，
  同时把 `SubAction Val/Ne` 改成**立即深替换** `substStrict`。
- 结果是：**"延迟"被从"值携带替换"改造成了"值本身是一个 thunk"**。这与 L07 的 `XCell::VSub{val, sub}`
  只解决同一件事的**另一种（更彻底）**做法。
- 作者自己的定性（提交 `088ac65` 里被 `a0af463` 删掉的 typst 讲稿注释）：

  > "after the presentation, I tried to use glued evaluation to implement dependent pattern matching.
  > turns out, no need to do glueing … we can directly use `data Value = ... | VD (~ result : Value)`
  > … and we keep the sharing. I think we can call this *delayed substitution*.
  > It is faster and simpler than main branch."

  该分支在删文件时把讲稿、README 一起删了，现在仓库里**只剩 `# Delayed Substitution` 两行**，
  所以这个分支的关键信息**只能从 git 历史里挖**（`d4bc04f:nls 2026/main.typ`）。

---

## 1. 分支考古：它到底改了什么

| 提交 | 日期 | 内容 |
|---|---|---|
| `4516cf5` typo | 2026-10-03 | 分支基点（= 今天的 `main`） |
| `2ae3cdb` fix an infinite loop | 2026-10-31 | `frc` 的 `NLam` 臂加 `len sp == 0` 短路（修的是 `main` 上一开始就有的 bug，该修复已进 `main`） |
| `bc1af7a` fix several bugs | 2026-10-31 | 一批小修（已进 main）：`subst` 的 `dom` 字段、`frcS (Res v _)` 递归、`match` 影子变量、`eval Bot`/`VBot`、`convNe` 的 `NPlus` 臂 |
| `f80a81b`/`29f20e6`/`23667dd` | 2026-11-17 | 只改 README |
| `cd6a063` slide for nls | 2026-11-26 | 加入 `nls 2026/main.typ`（Typst 讲稿，**关键设计文本在这里**） |
| `4df7da5` nls | 2026-11-26 | 只改讲稿 |
| `d4bc04f` **delayed substitute** | 2026-11-26 | **唯一的实现提交**：`src/Syntax.hs` −19 行、`src/Eval.hs` 大改、`src/Main.hs` 加用例、`src/Eval.hs` 大改、`src/Main.hs` |
| `088ac65` note | 2026-11-26 | 讲稿补一段 NOTE（"no need to do glueing"） |
| `a0af463` Delete Redunant files | 2026-11-26 | **删掉讲稿和 README**（因此作者的设计说明当前不可见） |

> **可靠性提示**：分支上所有 DPM 相关的 bugfix（`2ae3cdb`/`bc1af7a`）都来自 `main`；
> `delayed-subst` 自己只改了替换表示，**没有**碰 `Elab.hs` 的合一算法，因此
> §5 里 `main` 的 bug（裸 λ 自旋、无 occurs、无 η）**在 `delayed-subst` 里依然存在**。

---

## 2. 核心机制：`VD` 到底是什么

### 2.1 表示（`src/Syntax.hs:111-130`）

```haskell
data Val = VNe Ne | VD ~Val | VU | VPi Name ~VTy {-# unpack #-} Closure
         | VId VTy Val Val | VRefl | VNat | VZero | VSucc Val | VBot
data Ne  = ND ~Val | NVar Lvl Spine | NLam [Pn] Lvl {-# unpack #-} Closure Spine | NPlus Val Val
```

- `VD` 与 `ND` **都不是** "值 + 替换"，它们**只有一个字段**，就是值本身。
- 项目 `package.yaml:26` 有 `-XStrict`（即 `StrictData`），所以 `~Val` 的波浪号才有意义：
  **它是整个仓库里唯一的"非严格字段"，是惰性 thunk 的语法标记**。
- 对照 `main`（`src/Syntax.hs:111-129` 旧版）：`VSub Val Sub` / `NSub Ne Sub` + `data Res = Res{resVal::!Val,resProgressed::!Bool}`。

### 2.2 生产端：替换改成"立刻深替换 + 包一层 thunk"（`src/Eval.hs:16-72`）

```haskell
instance SubAction Val where
  subst s = \case
    VD v -> VD (substStrict s v)     -- 已 thunk：穿透
    v    -> VD (substStrict s v)     -- 未 thunk：严格深替换，再包 thunk
```

- `substStrict :: Sub -> Val -> Val`（`Eval.hs:17-28`）逐构造子递归；`substStrictN`（`30-40`）在中性头上
  **现场做 `lookupSub s v `napp` substStrictSp s sp`**（即 main 分支 `frcS` 的 `NVar` 臂）。

  > 关键点：**生产端此时并不 force**（`VD` 只构造，不接着往下走），真正求值留到读点。
  > 所以"严格"只严格在**构造 thunk 的过程**，不是"立刻归一"。

### 2.3 消费端：`frc` / `napp` / `match` 只认 `VD`

```haskell
instance Force Val Val where
  frc = \case VD v -> frc v; VNe n -> frc n; v -> v          -- Eval.hs:79-83
instance Force Ne Val where
  frc = \case ND n -> frc n
              NVar v sp -> VNe $ NVar v sp                    -- 注意：不再 force sp
              NLam ps n cl sp | len sp == 0 -> VNe $ NLam ps n cl sp
                              | otherwise   -> napp (VNe $ NLam ps n cl Sp) (frc sp)
              NPlus u v -> plus (frc u) (frc v)               -- Eval.hs:85-93
```

- `substStrictN` 已经在 `NVar` 处把替换"应用"掉了（`lookupSub s v `napp` substStrictSp s sp`），
  所以 `frc` 的 `NVar` 臂**不再需要 `frcS`**，`frcS` 整个被删。（`Eval.hs:14-16` 的 `Force` 类只剩 `frc`。）
- `napp`（`Eval.hs:104-117`）返回**裸 `Val`**（main 分支返回 `Res`，用 `progress/block` 标记是否前进过；
  `delayed-subst` 把 `Res` 整个删掉，见 `Syntax.hs` diff —— `Res/block/progress` 三个定义全没了）。

### 2.4 语义差别（这是本次调研最值得拿走的结论）

| | `main`（L07 的蓝本） | `delayed-subst` |
|---|---|---|
| 替换载体 | `VSub/RSub` 节点：**值 + σ** | `VD`/`ND`：**只有值**（σ 已被烧进值里） |
| 何时推 σ | 读点 `frcS`，**惰性** | 生产点 `substStrict`，**立即**（但结果再 thunk） |
| 一份 σ 用于多个消费点 | 一个 `VSub(v,σ)` 可以被读多次，**σ 只展开一次（且展后共享）** | 每次 `subst` 都重新造一份 thunk |
| 进度信息 | `Res{resProgressed}` 用于避免重复 force | 无（`VD` 是否"已 force 过"靠结构本身） |
| 代码量 | `frcS` 六个 `Val` 臂 + 四个 `Ne` 臂 + `Res` 三个辅助函数 | `substStrict`+`substStrictN`+`substStrictSp` |

作者的说法是"is faster and simpler than main branch"。**代码确实更简单**（`frcS` 与 `Res` 一锅端），
**"更快"只在他自己的测试面上成立**，见 §6 —— 我这里的实测结论要更细一些。

---

## 3. 讲稿里给出的原始论证（`d4bc04f`:`nls 2026/main.typ`）

作者在 NLS 2026 的讲稿里把整条推理链写得很干净（这也是仓库现在删掉的那部分）：

1. **为什么 NbE 里要避免替换**：`(\f. f x x) t`，`t` 很大，NbE 只求值一次并复用在环境里；
   一旦要 `t[x:=…]` 就把共享打破了。
2. **DPM 恰恰要求替换**：合一解出 `y ↦ t`，要把它应用到 RHS 类型。
3. **Kovács 的 delayed substitution**：`VSub v σ` + `force (VSub v σ) = force (applySub v σ)`，读到才推。
4. **它的不完美**：`(f x x)[t/x]` 会变成 `f (x[t/x]) (x[t/x])` —— **两份**。
5. **glued evaluation**：`VSub v σ (~result)`，`result` 惰性，"when we construct a VSub, the result field is lazy"。
6. **作者的 NOTE**：其实连 glue 都不需要，`VD (~result)` 一步到位，"and we keep the sharing"。

第 4 步那个 "两份" 的问题，正是 L07 里 `frcs` 把 σ 推进 `Spine` 时**每个实参都包一次 `wrap_sub`** 的对应物
（`force.rs:705-710`，见 §4）。两边其实在处理**同一个**问题，只是解法层次不同：

- L07：**保留** `VSub(v,σ)` 的结构，但用**槽位纪律 + 条件包裹**（见 §4.3）把"两份"压到 O(1) 一次包裹；
- `delayed-subst`：**放弃** `VSub` 的结构，改成"值即 thunk"，靠 GHC 的惰性求值天然共享。

---

## 4. 与 L07 的逐层对照

### 4.1 替换载体的形状

| | dpm-nbe `main` | dpm-nbe `delayed-subst` | L07（参考版 + 孪生） |
|---|---|---|---|
| 值表示 | `Val` + `VSub Val Sub` | `Val` + `VD (~Val)` | `enum Val` + `Val::VSub(Rc<Val>,Rc<Subst>)`（`mod.rs:470-473`）；孪生打包字 `XCell::VSub{val,sub}`（`syntax.rs:250-255`） |
| σ 表示 | `Sub{dom,cod,subs::IntMap Val}` | 同（未改） | 持久 `Rc` 单链 + 头 = 最新（`subst.rs:27-38`）；参考版 `HashMap` 变体 |
| 组合 | `IM.union (IM.map (subst s2) s) (subs s2)`，`dom = dom s2` | 同 | `compose(outer,inner)`：内层先、外层覆盖同键（`subst.rs:136-153`） |
| 不变式 | 无显式（`dom/cod` 靠调用约定） | 同 | **force 返回值顶层不会是 VSub**（`mod.rs:472`） |

### 4.2 "推进"发生在哪

- **dpm 两侧**：只有 `frc` 一个入口；`main` 的 `frcS` 把 σ 推到 WHNF，`delayed-subst` 在 `subst` 时就把 σ 烧进去。
- **L07**：`force` 一个入口（`force.rs:282`），内部 `frcs`（`force.rs:544-762`）对 14 个臂分别处理。
  与 dpm 最大的结构差异是 L07 多出 **`Match` 重选**、**`Obj` 投影**、**`Decl/Prim` 展开**、**`Sum/SumCase` 索引槽**，
  这些都是 dpm 没有的语言要素。

### 4.3 三个 L07 独有、dpm 两侧都没有的纪律

1. **槽位纪律**：spine / Sum / SumCase / Match 的 env 与 pending **只包裹、不物化**（`force.rs:535-543,622-664,736-756`）。
   dpm 的 `frcS` 对 `Spine` 是 `frcS sb sp :> frcS sb v`（`main:Eval.hs:96-98`），**逐个实参推到底**。
   L07 不能这么做：`invert`/`prune_vflex` 需要 `?m x y` 的 spine 保持裸 rigid 才可逆
   （`docs/l07-dpm-refactor-design.md:85-90`；README `§1.4`）。
   **`delayed-subst` 在这条上比 `main` 更接近 L07**：它把 `NVar v sp` 的 `frc` 臂改成不 force spine（`Eval.hs:87`），
   但代价是 `substStrictN` 里已经把 spine 深替换了（`Eval.hs:38`）——只是"不在 `frc` 里再推一次"。
2. **条件包裹**：L07 的 `lookup_hit` 只在解值真的引用已解层级时才多包一层（`subst.rs:94-107`），
   否则原样返回。这是为消掉一个 O(n³/6) 的分配热点（既有语料 `docs/compare-l07-vs-dpm/01-subst-force.md` 与 `docs/l07-dpm-refactor-design.md` 的条件包裹一节）。
   dpm 两侧都没有这个优化。
3. **`force_arg`（参数视角）**：`invert/prune` 专用的"不推进只解包"入口（`force.rs:792-831`）。dpm 无对应物。

### 4.4 L07 有、dpm 没有（不是缺陷，是范围）

`Val::Match`（卡住 match + pending）、`Sum/SumCase`、`Obj` 投影、`Decl/Prim` 展开、meta/`invert`/`prune`、
`struct_eq` 快路径、`MATCH_CMP_BUDGET`、fuel 三档、`simpl_decl` 缓存 —— 这些在 dpm 两侧**都不存在**，
因此**任何"L07 的某个机制能不能搬到 dpm"的问题，都得先问"dpm 有没有触发它的语言要素"**。

---

## 5. `main` 的两个已知 bug 与 `delayed-subst` 的关系

### 5.1 裸 λ 自旋（`frc` 的 `NLam` 臂）——**已修，且与替换表示无关**

`main` 的 `frc` 在 `NLam ps n cl sp` 上无条件 `napp (VNe $ NLam ps n cl Sp) (frc sp)`，
空 spine 时 `napp` 又先 `case frc v of` → 回到自己 → **死循环**。
`2ae3cdb`（2026-10-31）加了 `| len sp == 0 -> ...` 短路，**`delayed-subst` 继承了这一修**（`Eval.hs:89-91`）。

> **实测**（本机，`-O2`）：
> - `main` @ `4516cf5`：`nf` 模式打印任何含 λ 的结果都挂死；打印 `λ f x . f x` 这样的结果时 40 s 内内存涨到 16 GB 被 kill。
> - `delayed-subst` / 打了补丁的 `main`：`λ f x . f x : (Nat→Nat)→Nat→Nat` 0.00 s 返回。
>
> **这条 bug 与替换机制完全正交**，把它算到"eager vs lazy"头上是**误判**（我一开始差点这么归因，特此标出）。

### 5.2 无 occurs check —— **两侧都有**

`unify1` 见一侧是 var 就直接 `insertSub g x v`（`Elab.hs:67-70`），不检查 `v` 是否提到 `x`；
而 `insertSub` 自己的类型注释 `[x↦v] : Sub (Γ/{x}) Γ`（`Subst.hs:30-33`）**正要求** v 不含 x。

> **实测**：程序 `\textbackslash x refl . zero : (x:Nat) → Id Nat (suc x) x → Nat`（自指索引）
> 在 `main`、`delayed-subst`、以及 L07（`EXPERIMENTS.md` F1）**三侧都被接受**；
> 索引对调写 `Id Nat x (suc x)` 也都被接受（L07 的浅 occurs 会在 `c1b` 上拦截，见 `docs/compare-l07-vs-dpm/EXPERIMENTS.md:54-63`）。
> `delayed-subst` **没有**在这里变得更严格 —— 它只换了值的表示，没碰合一。

### 5.3 无 η、无 case 树、with-K —— 两侧都有（`delayed-subst` 亦同）

```haskell
( v , u ) | conv g v u -> USucc g (idSub g)
          | otherwise  -> UIDK          -- Elab.hs:78-80
```
"not sure" 是独立第三档（`UnifyRes = USucc Lvl Sub | UAbs | UIDK`，`Elab.hs:24-33`），
这正是 L07 后来补 `UnifyKind{Absurd,Undecided,Fuel}` 的来源；
**注意 L07 的孪生版至今仍是 `bool`**（`docs-findings` §2.5、`l07-facts.md` §4.5），这是两边最尖锐的判定口径差。

---

## 6. 实测：`delayed-subst` 到底快多少

### 6.1 实验设计（为什么必须自己搭对照）

单靠 `git diff` 无法区分两种原因：①替换表示变了；②`main` 被裸 λ bug 卡死。
所以我在本机建了 **4 个 worktree**（都是同一套 `Runner.hs` / `-O2`）：

| 代号 | 内容 | 作用 |
|---|---|---|
| `ds` | `delayed-subst` @ `a0af463` | 被测 |
| `fix` | `main` @ `4516cf5` **+ `len sp == 0` 补丁** | 消掉 λ bug，但仍是 `VSub/Res`（对照组） |
| `ctl` | `4df7da5`（= `2ae3cdb`+`bc1af7a` 都已合入的 main） | 自然对照，验证 `fix` 的补丁不是特例 |
| `main` | `main` @ `4516cf5` 原样 | 显示 λ bug 的破坏面 |

**语料**（全部用 dpm 的语法，`Id/Nat/plus/suc` 都是 builtin）：
`H_k` = 把 README 的 `H : (m n : Nat) -> Id n (plus m zero) -> Id m zero -> Id n zero`
推广到 `k` 个方程：`n := plus m_k (plus m_{k-1} (… zero))`（**解值大小 = k**），
然后 `k` 次 `m_i := zero` 依次把那个解改写掉 —— 这正是 README 里
"the first refl gives n = plus m zero, the second gives m = zero, which makes `plus m zero [zero/m]` no more a normal form"
的**放大版**。

### 6.2 结果 A：编译（parse+elab，不含 eval/quote）

| k | `ds` | `fix`（main+λ补丁） | `ctl`（4df7da5） |
|---|---|---|---|
| 64 | 0.00 s | 0.06 s | 0.06 s |
| 128 | **0.016 s** | 0.61 s | 0.56 s |
| 256 | **0.062 s** | 5.78 s | 5.69 s |
| 512 | **0.19 s** | >30 s | >30 s |
| 1024 | **0.52 s** | —（OOM 杀） | — |

### 6.3 结果 B：全流程（parse+elab+`nf`+quote）

| k | `ds` | `fix` | `ctl` |
|---|---|---|---|
| 128 | 0.016 s | 0.45 s | 0.45 s |
| 256 | 0.031 s | 4.81 s | 4.70 s |
| 512 | **0.156 s** | >40 s | >40 s |

### 6.4 结果 C：内存（`check` 模式，每 200 ms 采样 WorkingSet）

| k | `ds` | `ctl`（已含λ补丁的 main） |
|---|---|---|
| 128 | 采样粒度下 ~0 MB | 52 MB |
| 256 | ~0 MB | **1.89 GB** |
| 512 | **41 MB** | **16.7 GB** |
| 1024 | **76 MB** | 19.4 GB 后被杀 |

（k=128/256 的 `ds` 数字低于采样能分辨的量级；k=512/1024 的 41/76 MB 是真读到过的峰值。）

### 6.5 读法

- `fix` 与 `ctl` 的数字**几乎逐格相同**（0.45/0.45 s、4.81/4.70 s；内存 1.89 GB / 16.7 GB 量级一致），
  说明"main + λ补丁"确实是一个干净的对照组，**`ds` 的优势不是补丁带来的**。
- 三组数字给出同一个趋势：`main` 的 `VSub + frcS` 在"一个解被后续 k 个方程反复改写"时是**超线性到指数**的
  （k 128→256→512 时 cpu 0.45→4.8→>40 s，内存 52 MB→1.89 GB→16.7 GB），而 `VD` thunk 在同一区间是
  **近线性**的（0.016→0.031→0.156 s，41→76 MB）。

  > 严谨措辞：我只测到"增长阶差异巨大"，**没有**判定 `main` 一定是指数（k=512 时它就撞到 30/40 s 与 16.7 GB，
  > 无法再往上一档）。表述为"超线性、且常数极大"更稳妥。

- **为什么**：`main` 的 `subst s (VSub v sb) = VSub v (subst s sb)`（`Eval.hs:47-48`）组合 σ 时**不深遍历值**，
  但组合本身是 `IM.map (subst s2) s`（**对每个条目递归 subst**，`Eval.hs:45-50`），
  而 `frcS` 每读一次这个值又要 `frcS (subst sb sb') v`（`Eval.hs:67-76`）—— `subst` 链越长，单次读取越贵。
  `delayed-subst` 把这一步换成"生产点一次性 `substStrict` 烧进去 + `VD` thunk 共享"（`Eval.hs:16-72`），
  于是同一份结果只算一次。
- **这条结论对 L07 的意义**：L07 的 `compose` 是 `cons_all(outer.head, inner.head)` —— **复制外层链、不递归 subst**
  （`subst.rs:136-153`），本质上是 `delayed-subst` 的思路（"组合是 O(|outer|) 的结构操作，不是深遍历"），
  而不是 `main` 的 `IM.map (subst s2)`。**L07 在这个关键点上站在 `delayed-subst` 一边，不在 `main` 一边。**
  （当然 L07 的 `extend/lookup_hit` 是 O(链长) 查找，不是 O(1) 哈希——这是另一笔账，见 `l07-facts.md` §3。）

---

## 7. 判定/诊断口径的对照（两侧都跑了同一批程序）

同一批程序喂给 3 个二进制（`ds`/`ctl`/`main`，`nf` 模式）：

| 程序 | `ds` | `ctl`/`fix` | `main` 原样 |
|---|---|---|---|
| `sym`、`trans`、`cong` | 接受 | 接受 | **挂死**（λ bug） |
| README 的 `H` | 接受 | 接受 | **挂死** |
| `c1`（自指索引 `suc x ~ x`） | **接受** | 接受 | 挂死 |
| `c1b`（索引对调 `x ~ suc x`） | **接受** | 接受 | 挂死 |
| `c2`（`plus x zero ~ plus y zero`） | `not sure`：`I am not sure if there should be a pattern 'refl' for equation between plus x zero and plus y zero.` | 同 | 同（错误先于打印） |
| `c3`（荒谬 `(!)`） | 接受 | 接受 | 挂死 |
| `c5`（`λ f x . f x`） | 接受 | 接受 | 挂死 |

- `c1`/`c1b` **两侧都接受** ⇒ dpm 侧（含 `delayed-subst`）**确实没有 occurs check**，与 L07 的差异是
  "L07 有浅坐标但被链式环绕过"，而不是"dpm 有/没有某个检查被这次改动改变了"。
- `c2` 的 `not sure` 是 `UIDK` 档，对应 L07 的 `UnifyKind::Undecided`；**L07 的孪生版至今把它压成 `false`**，
  这是两者在用户可见诊断上**唯一会直接冲突**的地方（`docs-findings` §2.5）。

---

## 8. 这个分支值不值得跟进

### 8.1 值得拿的

1. **`VD (~Val)` 的写法本身**：证明"延迟替换"可以退化成"值即 thunk"，**不需要 `VSub` 的结构**。
   对 L07 的含义：`XCell::VSub{val,sub}` 是否也可以换成"值槽 + 一个可选的待办 σ"，让 `force` 少一层结构？
   —— **不建议**：L07 的 `struct_eq` 需要 `Rc::ptr_eq` 短路（`struct_eq.rs:237-246`），
   `VD` 没有 σ 的地址可比，卡住 match 的快路径会失效（`L07-RISKS` P2 的形态）。
2. **"组合不能是深遍历"这条教训**：`main` 用 `IM.map (subst s2) s` 组合，把 `subst` 变成了递归；
   `delayed-subst` 和 L07 都用 O(1)/O(|outer|) 的结构化组合。**这是双方已经达成的一致，可以作为 L07 的守卫测试。**
3. **对"两份"问题（`(f x x)[t/x]`）的第三种答案**：L07 用条件包裹，`delayed-subst` 用 thunk 共享。
   如果想进一步压 L07 的 `frcs` 分配，值得参考这种"一次烧、多次读"的形态。

### 8.2 不值得拿的

1. **它不解决任何 DPM 语义问题**：无 occurs、无 η、无 case 树、with-K、`UIDK` 语义全都没变；
   因此 L07 的 `UnifyKind` 三档、`occurs_transitive`、`MATCH_CMP_BUDGET` 都**无处可搬**。
2. **它把 `Res{resProgressed}` 的进度信息丢了**：`main` 用 `Res` 区分"这一步是否真的前进了"，
   `delayed-subst` 用 `VD` 的结构隐式表达。L07 的 `force` 是**迭代主循环 + 显式重入**（`force.rs:298-534`），
   进度由循环本身把握，不需要 `Res`，但也不宜引入 `VD` 这种"结构即进度"的隐式约定（难诊断）。
3. **分支已"封存"**：`a0af463` 删掉了设计文档，README 只剩标题；`main` 也没有再合并它。
   跟进前应先确认作者意图（是不是放弃了这条路）。

---

## 9. 与本仓库既有文档的关系

- 既有的 `docs/compare-l07-vs-dpm/`（11 篇）对照的是 **dpm-nbe-rs**（另一个 Rust 移植，
  不是 Haskell 的 `main`，也不是这个分支）。**那边没有 `delayed-subst` 的任何记录**，
  所以本文是**新增证据**，不是重复。
- 已有的 `docs/l07-dpm-refactor-design.md` 把 dpm-nbe 描述为 `VSub v σ` + `frc/frcS`，
  **那是 `main` 的形态**；如果将来引用 dpm-nbe，建议注明是哪个分支，
  否则"dpm 用 VSub" 这句话在 `delayed-subst` 上不成立。
- L07 README `§1.2` 的"纪律二：特化解是显式替换"在本分支上**依然成立**（只是载体从 `VSub` 变成 `VD`），
  "纪律一（模式变量一律刚性）"、"纪律三（合一器只有一个）" 完全不受影响。

---

## 10. 复现

```powershell
# 1) 取分支（本地 dpm-nbe 的 origin 已指向 ghfast 镜像）
git -C F:\projects\hermes\dpm-nbe fetch origin 'delayed-subst:refs/heads/delayed-subst'
git worktree add F:\projects\hermes\dpm-nbe-ds delayed-subst

# 2) 三/四个对照 worktree
git worktree add F:\projects\hermes\dpm-nbe-main origin/main --detach   # 原样 main
git worktree add F:\projects\hermes\dpm-nbe-ctl 4df7da5 --detach        # 已含 λ 补丁的 main
git worktree add F:\projects\hermes\dpm-nbe-fix origin/main --detach    # 手工加 λ 补丁

# 3) 构建（本机 stack lts-24.3 / GHC 9.10.2；仓库自带 ghc-options -O）
stack build --fast
stack ghc -- -O2 -isrc -XLambdaCase -XPatternSynonyms -XRecordWildCards -XTupleSections \
  -XDerivingVia -XViewPatterns -XFunctionalDependencies -XStandaloneDeriving \
 -XNoMonomorphismRestriction -XOverloadedStrings -XStrict -main-is Runner Runner.hs -o runner.exe
```

（`Runner.hs`、`run4.ps1`–`run8.ps1`、`parity.ps1` 都在对应 worktree 里，未进 L07 仓库。）

---

## 附录 A：`delayed-subst` 相对 `main` 的完整源码差异（本地 `git diff origin/main delayed-subst`）

```diff
-src/Syntax.hs:  -  | VSub Val Sub            +  | VD ~Val -- Delayed
-                -  | NSub Ne Sub             +  | ND ~Val
-               data Res = Res{resVal::!Val,resProgressed::!Bool}   （整个删除）
-src/Eval.hs:    -  frcS :: Sub -> a -> b      （class 方法删除）
-                +  substStrict / substStrictSp / substStrictN
-                -  instance Force Val: VSub v sb -> frcS sb v
-                +                       VD v -> frc v
-                -  napp/plus/match 返回 Res（block/progress）
-                +  napp/plus/match 返回 Val
-                -  conv 的 (VSub{},_) 臂 error
-                +  （注释掉）
-                -  quote 的 VSub 臂 error / unSubNe
-                +  VD v -> quote l v
-src/Elab.hs:    -  一处 printf 多余实参           + 删除        （与延迟替换无关）
-                -  case tty of                    + case frc tty of   （与延迟替换无关，修 bug）
-src/Main.hs:    +  ex5 / testAll（只加测试）
```

## 附录 B：给 L07 的三条可执行建议

1. **写一条守卫测试**：`compose` 不得递归 `subst` 进条目值（对应 `main` 的 `IM.map (subst s2) s`）。
   现有 `subst.rs:136-153` 满足；加钉可防将来"为省内存改成深拷贝"式的回退。
2. **在 `docs/l07-dpm-refactor-design.md` 里标注 dpm 参照分支**：目前读者会默认 `VSub` 就是 dpm 的全部形态。
3. **别抄 `VD`**：L07 的 `struct_eq` 同址短路（P2 修复的核心）依赖 σ 的 `Rc` 身份；`VD` 没有 σ 可比。