# L13a Nat 参数冻结根因分析：trait 字典 meta 没有 spine，`Solved` 里是定义上下文的裸 `Rigid(0)`

> 2026-12-21 · worktree `F:\projects\hermes\ezl-natfix` (branch `natfix`, base `d97c0df6`)
> 任务：`task-1`。本文所有行号均为 **base HEAD d97c0df6** 的未改源码行号（临时插桩已 `git checkout` 还原）。

## 0. 一句话结论

`def f[w: Nat](a: UInt[w]) = (a + a) + a` 的 body 里，`trait_wrap` 合成的 `$+` shim 把 `$$: Add[...]` 这个 trait 字典隐参
做成了 `fresh_meta` 的 **trait 分支**：该分支返回的是**裸 `Tm::Meta(m)`，没有 `AppPruning`、meta 类型也没有按局部上下文闭合**
（`mod.rs:1441-1460`）。body 检查中途 `solve_multi_trait` 解这个 meta 时，`solve_trait` 直接 `eval(decl, &cxt.env, &tm)`
（`unification.rs:906/929-931`）得到一份**在定义上下文里已经求值的字典 Val**（`width` 字段与闭包 env 里是定义处的
`Rigid(Lvl 0)`），然后 `solve_multi_trait` 原样 `overwrite_meta(..., MetaEntry::Solved(val, ty))`（`unification.rs:786-788`）。
因为 meta 出现处是裸 `Meta(m)`，调用点 eval 得到 `Val::Flex(m, [])`（**空 spine**）→ `force` 无参施加就直接返回这份
冻结字典 → 结果值 `UInt` 的 `typ.width` 是 `Rigid(0)` → `println(f[8] (...))` 的 `nf` 在 `lvl2ix(Lvl(0), Lvl(0))`
断言（`mod.rs:804`）处 panic。

**它不是旧文档 `l13-typeclass-instance-nat-param-bug.md` 复现 B 的「`?w := λspine.Var(Ix(1))` 解被冻结 spine 施加」**：
那种解在本 trace 里确实有（`?21151` 等 = `λw.λa.w`），但它们是普通 meta（出现处带 `AppPruning`，调用点拿到的是
调用点 env 的新值，不存在冻结）；真正出问题的是 **trait 字典 meta 根本没有 spine**，它的**解本身**是定义上下文里
的**开值**（不是闭 λ）。是同族的「meta 解不能表达消费点参数化」，但载体不同。

---

## 1. 复现与对照（本机实测，均已复跑）

全部命令：`target\debug\l13a.exe check <file> --full-prelude --json`（cwd = worktree）。probe 在 `target/natfix-root/`。

| probe | 内容 | 结果 |
|---|---|---|
| `repro.typort` | `def f[w: Nat](a: UInt[w]): UInt[w] = (a + a) + a` + `println(f[8] (UInt.mk(None, literal(0))))` | **Err** `panic: lvl2ix: Lvl(0) out of range at Lvl(0)` |
| `v_double_def.typort` | 同 def，不 println | Ok |
| `v_double_printf.typort` | def + `println(f)`（打印函数本身） | Ok |
| `v_concrete.typort` | `def g(a: UInt[8]) = (a+a)+a` + `println(g(...))` | Ok |
| `v_single_def.typort` | `def g[w: Nat](a: UInt[w]) = a + a` 不调用 | Ok |
| `v_single_printg.typort` | 同 def + `println(g)` | Ok |
| `v_single_apply.typort` | 同 def + `println(g[8] (UInt.mk(None, literal(0))))` | **Err 同一个 lvl2ix** |

**更正**：任务描述里的「单层 `def g[w: Nat](a: UInt[w]) = a + a`（打印）→ Ok」只在**打印函数本身**时成立；
单层**应用到 8** 一样 lvl2ix（我实测 `v_single_apply.typort` 与 `v_single_printg.typort` 两个都跑了）。
所以“两层才炸”不是事实——单层 `+` 就炸；区别只在「有没有把结果值退回到 lvl 0 去 quote」。

backtrace（`RUST_BACKTRACE=1`，baseline 未插桩时）：`finish_decl_output` → `Infer::nf` (`prelude.rs:146` / `mod.rs:2927`) →
`quote` → `quote_deep` → `quote_arm`(Rigid 臂 `mod.rs:2821`) → `lvl2ix`(`mod.rs:804`)。即：panic 发生在 println 结果的
**归一化打印**阶段，body 检查本身是成功的。

---

## 2. 精确机制链（调试实据）

临时插桩（已还原）在 `fresh_meta` 的 trait 分支打 `[fresh-trait]`，在普通分支打 `[fresh]`；在 `solve_with_pren` 打
`[solution]`（meta、dom/cod、ren、`sol_tm` 的 Debug 前 700 字符）；在 `solve_multi_trait` 成功臂打 `[multi-trait]`；
在 `nf` 里打 `[nf-scan-pre/post]`（值里的越界 Rigid 路径）与 `[nf-force]`（nf 期 force 展开的 Flex）。
复现的 stderr 在 `target/natfix-root/sol_dbg7.err.txt`（两层）与 `single_dbg2.err.txt`（单层）。

### 2.1 编译后的 body term：每个 `+` 有一个 `$$` 是**裸 Meta**

`[body-tm] name=f len=2310 metas=14 priv=12`，结构（节选，metas 按出现序）：

```text
Lam w, Lam a,
  App(... Let("$+", τ, body, Var(Ix 0)),  -- inner +: 先 $+ 后实参 a,a
      AppPruning(Meta(21147), [Some,Some]), AppPruning(Meta(21148), ...), AppPruning(Meta(21149), ...),
      Meta(21150))                        -- ← 第 4 个隐参 $$: Add[...]，裸 Meta，无 AppPruning
  App(... same for outer: 21158, 21159, 21160 AppPruning + Meta(21161) 裸 ...)
```

shim 的隐参顺序（同一个 body 的 Let 类型可见）是：`Self, T, O, $$: Add[Self,T,O], $this, that`。前 3 个是
`AppPruning(Meta, [Some(Expl),Some(Expl)])`（2 个局部槽 = w,a 的 pruning），第 4 个 `$$` 是**光秃秃的**
`Meta(21150)` / `Meta(21161)`。14 个 meta 节点 = 2×(3 个类型层 meta + 4 个实参 meta)。

### 2.2 `fresh_meta` 的 trait 分支：既不闭合类型也不加 AppPruning

`mod.rs:1441-1461`：

```rust
fn fresh_meta(&mut self, decl, cxt, a) -> Tm {
    let a = self.force(decl, a);
    if let Val::Sum(name, ..) = &a {
        if self.trait_out_param.contains_key(name.data.as_str()) {
            if let Ok(Some((tm, _))) = self.solve_trait(decl, cxt, a.clone(), false) { return tm; }
            let m = self.new_meta(a);
            return Tm::Meta(m);                       // ← 裸 Meta：没有 AppPruning，类型就是带 rigids 的 a
        }
    }
    let quoted = self.quote(decl, cxt.lvl, a);
    let closed = close_meta_ty(cxt, quoted.clone()).unwrap_or_else(...);
    let m = self.new_meta(self.eval(decl, &List::new(), &closed));
    Tm::AppPruning(Box::new(Tm::Meta(m)), cxt.pruning.clone())   // ← 普通 meta：关成 Π 望远镜 + pruning
}
```

实测日志（一层 probe）：`[fresh-trait] ?21150 lvl=2 pruning_len=2`——**注意 pruning_len=2 有值，但返回的 Tm 没带上**。
（普通 meta 的 `[fresh]` 行**没有** ?21150：因为那条 eprintln 在 trait 分支之后）。

### 2.3 求解：`solve_trait` 在定义上下文里 eval 出一份**开值**，`solve_multi_trait` 原样存进 `Solved`

- body 检查途中（某次 flex 求解的收尾 `unification.rs:1044`，或 `unify` 的 `1416/1424` 两处）调用
  `solve_multi_trait(decl, cxt, MetaVar(0), true)`；日志 `[multi-trait] ?21150 cxt_lvl=2 valkind=SumCase loose=true`。
  `cxt_lvl=2` = `w: Nat`、`a: UInt[w]` 两个 binder 还在（cxt.env = `[Rigid(1), Rigid(0)]`）。
- `solve_trait` (`unification.rs:808-983`) 合成实例 `impl[width: Nat] Add[UInt[width],UInt[width]] for UInt[width]`，
  `infer_expr(Raw::Var(instance))` + `insert` 造 width 的 fresh meta，unify 把它解成**局部 rigid**：
  日志 `[solution] ?21151 dom=2 cod=2 ren={0: Lvl(0), 1: Lvl(1)} ... tm=Lam("w", Lam("a", Var(Ix(1))))`
  （= `λw.λa.w`；同类还有 ?21152/?21162/?21163）。这些是实例隐参 width 的普通 meta 解（闭 λ）。
- 随后 `let val = self.eval(decl, &cxt.env, &tm)`（`:906`）且在 unify 后**再 eval**（`:929-931`）：
  得到 `Val::SumCase` 字典，其 `width` 字段/方法闭包 env 里是 `Rigid(0)`（`loose=true` 实测）。
- `solve_multi_trait` 的成功臂（`:786-788`）**直接**
  ```rust
  Ok(Some((_, val))) => { self.overwrite_meta(MetaVar(idx as u32), MetaEntry::Solved(val, ty)); }
  ```
  没有 `lams`、没有 `invert`/`rename`。普通 unify 求解走的是 `solve_with_pren`（`:727-762`）：
  `rename` 成 de Bruijn Tm → `lams` 成闭 λ → eval → `Solved`；**trait 这条捷径绕过了这套**。

### 2.4 使用点：裸 Meta → `Flex(m, [])` → force 直接吐出冻结字典

- body Tm 里 ?21150/?21161 是**裸** `Tm::Meta(m)`；eval → `Val::Flex(m, [])`（`mod.rs:2535` v_meta 空 spine）。
- `force`（`mod.rs:1629-1666`）对 `Flex(m, sp)`：`Solved(t_solved)` → `v_app_sp(decl, t_solved, sp)`；
  **sp 为空 ⇒ 原样返回 t_solved**（不再过调用点 env）。
- 对比普通 meta：出现处 `AppPruning(Meta(m), cxt.pruning)` 的 eval 会把**当前 env**的 [a-值, w-值] 当 spine
  (`v_app_pruning`, `mod.rs:2459`)，所以它的 `λw.λa.w` 解会施加到**调用点的 8** 上——正常。
- 结果：`println(f[8] ...)` 的 `nf` 里，值的 `UInt` 记录 `typ.width` = `Rigid(0)`：
  `[nf-scan-pre] lvl=0 hits=["root.typ.p0.v:Rigid(0) sp=0", "root.zz_expr1.box0.ty0.w0:Rigid(0) sp=0", ...]`
  （`zz_expr1` 整棵 tcore 树里 `hBits`/`w0`/`typ.p0.v` 全是 Rigid(0)；数量几十）。
- `nf` 的 quote 在 `lvl=0` 对 `Val::Rigid(0)` 调 `lvl2ix(0,0)` → `assert!(0 < 0)` panic（`mod.rs:804`）。
  `[nf-force]` 计数 = 0：整个 nf 期**没有**任何 Flex 展开（meta 在 eval 时已“解完”，因为空 spine 一步到位），
  也佐证了冻结不是 force 时才发生的，而是 `Solved` 里本来存的就是开值。

### 2.5 三个对照为什么 Ok（或为何不 Ok）

- **只定义 f / `println(f)`**：body 检查期只做类型检查与 meta 求解，不 quote 值；`println(f)` 打印的是 λ 体
  （quote 里 `closure_apply` 给的是 fresh `vvar`），不触发 `Rigid(0)` 的 lvl2ix。所以 Ok。
- **具体宽度**：goal 里 width 就是 `Nat(8)`，没有 w 的 binder、没有「局部 rigid 被塞进 meta 解」这一步；
  值完全 ground，Ok。
- **单层 apply**：同样有 `$$` trait meta → 同样 panic（见 §1 更正）。
- 如果外层还有一个 binder（lvl>0），`Rigid(0)` 会**不 panic 而静默错位**（源码里写成该作用域的某个变量）——
  这与任务里「`println(f[8])` 输出里 w 位置显示为 a」的观察一致，属于同机制的静默版。

---

## 3. 与旧文档「复现 B」的关系（核实 `λspine.Var(Ix(1))` 假说）

旧文 (`l13-typeclass-instance-nat-param-bug.md`) 说：`?w := λspine.Var(Ix(1))` 的解在下次 force 时 spine 是冻结的
elaboration 期 Rigid 列表（`Flex(?w, [Rigid(1), Rigid(0)])` → `Rigid(0)`）。

**本次两行 repro 里的实测**：

- 这类解**确实出现**：`[solution] ?21151 ... tm=Lam(w, Lam(a, Var(Ix(1))))` = `λw.λa.w`（还有 ?21152/?21162/?21163）。
  它们是 `solve_trait` 解实例 `width` 隐参时经 `solve_with_pren` 的正常产物（闭 λ，dom=2）。
- **但它们不是本 repro 的病灶**：(a) 它们不在 body Tm 的 14 个 Meta 节点里（最终 body 的 meta 是 21143/45/46/47/48/49/50 与
  21154/56/57/58/59/60/61）；(b) 它们的出现处若带 `AppPruning`，spine 是**调用点 env 的当前值**（`v_app_pruning` 把
  `cxt.env` 的 [a值, w值] 传进去），不是冻结列表；(c) 实测 `[nf-force]` 为 0——调用点没有发生任何 Flex 带“冻结 spine”的
  展开。
- 本 repro 的冻结是**另一条路**：trait 字典 meta 建时没有 pruning（$₹ 见 §2.1），`Solved` 直接是 `eval(cxt.env)`
  的**开值**（`loose=true`），连「λspine 取第 i 个」的抽象都没有。文档「复现 B」的 `?w` 解形态与「消费点参数化」的
  结论仍然成立；但把它直接套到这条两行 repro 上会指错「哪一个 meta」。修 `λspine` 冻结（比如给解加 Tm 形式）
  **不会**修好这条：病灶的 meta 连 spine 都没接上。

---

## 4. 修复方案（评估 3 个候选，推荐 A）

### 方案 A（推荐）：trait meta 走普通 meta 同一条路径 —— 闭合 Π 类型 + AppPruning + 用 invert/rename/lams 抽象解

改两处 + 一个侧表：

1. `mod.rs::fresh_meta`（1441-1460）：**删掉 trait 的捷径**。`solve_trait` 的即时尝试保留；失败后不再 `return Tm::Meta(m)`，
   而是像普通 meta 一样 `quote(a, cxt.lvl)` → `close_meta_ty(cxt, quoted)` → `new_meta(eval(closed))` →
   `return Tm::AppPruning(Box::new(Tm::Meta(m)), cxt.pruning.clone())`。
   - 需要把**原 goal**（带 outParam 与 Flex 的 Sum 类型）和**创建处上下文**留给 `solve_multi_trait` 用：可以在 `Infer` 加一个
     侧表 `trait_meta_goal: Vec<Option<(VTy /*goal*/, Lvl, ... )>>`（或只存 goal + 创建时 cxt 的 `lvl`；`solve_trait` 还要
     `cxt.env` 去 eval 实例，稳妥是存 cxt 快照——L13 twin 的 `MetaSnap`（`bump_spine_iter/machine.rs:1201-1214`）正是这形态）。
   - 也可以不改 meta 的类型（继续存 `a`），只在求解成功时用 `close_meta_ty` 的 Π 型当 `ty` 写进 `Solved`；但此时
     `solve_multi_trait` 里 `MetaEntry::Unsolved(ty)` 的直接 `solve_trait(ty)` 仍能用，改动面更小。**两种都要求 occurrence 带 AppPruning**。
2. `unification.rs::solve_multi_trait` 成功臂（786-788）：不要 `Solved(val, ty)` 原样存。对 `val` 做一次**与
   `solve_with_pren` 相同的抽象**：
   ```rust
   // sp = 该 meta 出现处 AppPruning 会传的 spine：来自 cxt.env / cxt.pruning（Some(icit) 的槽，头 = 最新）
   let (pren, prune_non_linear) = self.invert(decl, cxt.lvl, sp)?;
   if let Some(pr) = prune_non_linear { self.prune_ty(decl, &pr, closed_mty.clone())?; }
   let mut pren = PartialRenaming { occ: Some(m), ..pren };
   let rhs = self.rename(decl, &mut pren, val)?;
   let sol_tm = self.lams(decl, pren.dom, closed_mty.clone(), rhs);
   let solution = self.eval(decl, &List::new(), &sol_tm);
   self.overwrite_meta(m, MetaEntry::Solved(solution, closed_mty));
   ```
   即把 `solve_with_pren`（727-762）后半抽出来共用（它现在读 `mty` 的地方改成传 closed_mty）。
   这样存进 `Solved` 的永远是**闭 λ 链**（`λw.λa.<实例字典>`），调用点 `Flex(m, [a值, 8])` 的 force 正常 β 归约。

**为什么是根治**：改后所有 meta（trait 或普通）都满足同一条不变量——
「meta 的类型是创建处局部望远镜的闭 Π；出现处必是 `AppPruning(Meta, cxt.pruning)`；`Solved` 是这条 Π 的闭 λ 解；
局部 rigid 只能通过 `invert`/`rename` 的 de Bruijn 编号进解」。
于是「定义上下文的 Rigid 被原样存进 `Solved`」这个状态**按构造不可能出现**（不是对 UInt 特判）。

**必需两半都在**：只给 `Tm::Meta(m)` 包 `AppPruning` 不改 `Solved`（存的是 SumCase 不是 λ）→ `force` 的
`v_app_sp`/`v_app` 会对 SumCase 应用 → `v_app` 的 `panic!("impossible apply")`（`:2448`）或错型；
只抽象 `val` 而不给 occurrence 加 AppPruning → 空 spine 施加 `λw.λa.dict` 只会 β 到 `λa.dict`，照样错。

### 方案 B：`MetaEntry::Solved` 存 `Tm`（上下文相对的项）而不是 `Val`

把 `Solved(Val, VTy)` 改成 `Solved(Tm, VTy)`（闭 de Bruijn 项，`force` 时 `eval(decl, [], tm)` 再施加 spine）。
优点：de Bruijn 天然跨上下文，和 Lean 的 assignment 一致；可统一「解」的表示；理论上能让 `Solved` 不携带
任何 elab 期 Val 闭包 env（现在的 Val 里 `Lam` 的 `Closure.env` 也能冻结）。
缺点：`MetaEntry::Solved` 的读点全要改（`force`/`prune_meta`/`solve_multi_trait`/tests，`grep Solved` 可见 ~20 处），
每次 force 要重 eval（现在的 `solution = eval(lams)` 是缓存好的 Val，性能更优），中期回归面大。
**且它本身不修本 bug**：若 `fresh_meta` 仍返回裸 `Meta`、`solve_multi_trait` 仍存 `eval(cxt.env)` 的开值，
无论 `Val` 还是 `Tm` 都还是同一个「没有 Spine 可施加」的问题。建议作为后续架构统一项（或与 A 同做），不作为第一刀。

### 方案 C（体检，不是修复）：在存 `Solved` 前检查无越界 rigid

`if val_mentions_level(&val, >= cxt.lvl)`（或复用 `dbg_has_loose_rigid` 的逻辑）→ `debug_assert!`/`Error`。
代价小，可把「开值单位被存进 `Solved`」一族立刻变响（现在是静默错值/lvl2ix panic）；**不解决问题**。
建议在方案 A 之外保留：回归测试的 debug 断言 + 对 `Solved` 一律查不变量（不是用户可见错误路径）。

### 方案对比

| 方案 | 是否根治 | 改动面 | 主要风险 |
|---|---|---|---|
| **A**：trait meta = 普通 meta + 抽象解 | 是（按构造） | `fresh_meta`、`solve_multi_trait`、`solve_with_pren` 抽 helper、`Infer` 侧表 | meta 类型从 Sum 变 Π：`MetaEntry::Unsolved` 所有消费方要 audit（见 §5） |
| B：`Solved` 存 Tm | 只解表示层，不单独修本 bug | 大（~20 读点 + 性能） | 每次 force 重 eval；回归面广 |
| C：存前检查/断言 | 否（只是体检） | 小 | 无（止于 debug） |

---

## 5. 风险 / 影响面（方案 A）

- **meta 类型的形状变化**：`fresh_meta` 的 trait 分支现在是 `new_meta(a)` 存 Sum；A 后存 `Π locals. a`。
  消费 `MetaEntry::Unsolved` 的人要查：`solve_multi_trait` 的 `solve_trait(ty)`（要用留着 goal，不要直接把 Π 传进去——
  `solve_trait` 开头 `if let Val::Sum(..) = force(x)` 会直接判不是 trait；应改用侧表的 goal）、`first_unsolved_hole_meta_in_tm`
  的显示 quote（Π 型更正常）、prune_ty（本来就吃 Π）等。建议 `grep "MetaEntry::Unsolved"` 全筛一遍。
- **solve_trait 的 `cxt`**：解时用的 cxt 可能不是创建处的（`solve_multi_trait` 有 `solve_multi_trait(cxt..., MetaVar(0), true)`
  的 Def-arm 调用 cxt.lvl=0，也有 unify 路径 cxt.lvl=2）。抽象时 `invert(decl, cxt.lvl, sp)` 要求 sp 与 cxt 的局部一致。
  稳妥：用 meta 创建时的 cxt 快照（twin 的 `MetaSnap` 做法），或至少在 solve_multi_trait 里只处理与 cxt.lvl 匹配者。
  这是 A 的最大坑，务必写清。
- **`prune_ty` / 非线性 spine**：`invert` 对 spine 里非 Rigid 的槽会返回 `prune_non_linear: Some(pr)`（现在普通
  `solve` 也一样），复用 `solve_with_pren` 的 `prune_ty` 逻辑即可；不能静默跳过（否则会存型不对的解）。
- **quote**：修后 `println(f)` 的显示里 `Meta` 外面会多出 `AppPruning` 的实参（和普通 meta 一致），可读输出可能略变；
  数值结果应恢复为 `UInt[8]`（`typ.width` 由 Rigid(0) 变为 Nat(8)）。
- **eval / force**：`Flex(m, sp)` 的 `sp` 现在对 trait meta 非空了，`force` 的 `v_app_sp` 会走 `v_app`；
  因为 `Solved` 是 λ 链，正常 β。性能上多了一层 apply，预计可忽略（可与 `[nf-force]` 计数做 A/B）。
- **性能**：给 trait meta 做 close_meta_ty 的 quote/close 有成本（现在故意跳过）；prelude 里 trait meta 多，建议跑
  benchmark。必要时只对「有局部 bind」的 cxt.lvl>0 的 trait meta 走闭合（lvl=0 时 close 恒等，无影响）。
- **不要**「对宽度特判」「只在 UInt 上补」「把 `Rigid` 换成 0/1 之类的补丁」——会立刻被 `(a+1)+1`、其它 trait、其它
  上下文（lvl>0 静默错位）打脸。

---

## 6. 实验记录（做了什么、怎么复现）

1. `cargo build --features l13a --bin l13a`（lead 预构建，已在）。运行 `repro.typort` → Err lvl2ix；`RUST_BACKTRACE=1`
   得到 `nf → quote → quote_deep → quote_arm → lvl2ix` 路径。
2. `L13A_UNIFY_DBG=1`（已有开关）只看到 `solve` 的 meta 号；于是加临时插桩（均已 `git checkout --` 还原）：
   - `unification.rs::solve_with_pren`：`[solution] ?{id} dom cod ren={...} mty_kind tm={...}`（及 mty 的 Debug 前 500 字）；
   - `mod.rs::fresh_meta`：普通路径 `[fresh]`；trait 分支 `[fresh-trait]`；
   - `unification.rs::solve_multi_trait`：`[multi-trait] ?id cxt_lvl valkind loose`；
   - `mod.rs::nf`：`[nf-scan-pre/post]`（`dbg_scan_loose_rigids`：遍历值，报 `path:Rigid(k)`）、`[nf-scan-decls]`（decl 表里带
     越界 Rigid 的条目列表，n=364，全是 prelude `$inherent` 的字典，**不含 f**）、`SOL_DBG_PHASE` + `force` 的 Flex 臂
     `[nf-force]`（nf 期每次 meta 展开）；
   - `elaboration.rs::Decl::Println` 打 `[println-tm]`；`Decl::Def` 对 `name=="f"` 打 `[body-tm]`（长度、Meta/AppPruning 计数）。
3. 对照 probe（§1 表）全部在同一次构建（含插桩、仅环境变量开关）下跑；关掉 `L13A_SOL_DBG` 行为与 baseline 相同
   （repro / single apply 仍 Err）；之后还原源码、重新 `cargo build --features l13a --bin l13a` 验证 baseline 仍 Err。
4. 关键日志原文：
   - `[fresh-trait] ?21150 lvl=2 pruning_len=2`
   - `[multi-trait] ?21150 cxt_lvl=2 valkind=SumCase loose=true`
   - `[solution] ?21151 dom=2 cod=2 ren={0: Lvl(0), 1: Lvl(1)} mty_kind=Pi tm=Lam("w"... Lam("a"... Var(Ix(1))))`
   - `[body-tm] name=f len=2310 metas=14 priv=12 ... AppPruning(Meta(MetaVar(21160)), [Some(Expl), Some(Expl)]) ... Meta(MetaVar(21161)) ...`
   - `[nf-scan-pre] lvl=0 hits=["root.typ.p0.v:Rigid(0) sp=0", "root.zz_expr1.box0.ty0.w0:Rigid(0) sp=0", ...]`
   - `[nf-force] 计数 0`

临时插桩位置（已全部还原，`git status` 只应有本文 + 不碰 tests）：`L13a_hybrid/mod.rs`（fresh_meta/nf/force/scan helper）、
`L13a_hybrid/unification.rs`（solve_with_pren/solve_multi_trait）、`L13a_hybrid/elaboration.rs`（Println/Def 打印）。

---

## 7. 未验证 / 假设

- 「A 是否一定不引入新回归」未实现验证（只设计 + 推理）；特别是 `MetaEntry::Unsolved` 消费方需要实际 audit 后 code。
- 时间有限，未做 `solve_trait` 在 A 后 `cxt` 该用创建处还是当前处的完整推演（§5 标了最大坑）。
- `n=364` 的 prelude `$inherent` 字典值也带 Rigid(0)：大概率是它们的正常「通用字典参数」（其 meta/闭包在 prelude
  层被正常消费），未逐项确认是否同族隐患——建议 A 落地后跑一次「`Solved`/decl val 无越界 rigid」检查（方案 C）看
  是否只剩本 bug。
- 单层 apply 也 lvl2ix（本机实测）；与 lead 收到的「单层 Ok」描述不一致，若 lead 的 probe 不同请以文件对照。

## 相关文件（行号 = base d97c0df6）

- `src/L13a_hybrid/mod.rs:1441-1461` — `fresh_meta` trait 捷径（裸 `Tm::Meta(m)`）
- `src/L13a_hybrid/mod.rs:800-806` — `lvl2ix` assert；`:2821` quote_arm Rigid；`:1629-1666` force Flex；`:2459` v_app_pruning
- `src/L13a_hybrid/unification.rs:767-801` — `solve_multi_trait`（`:786-788` 成功臂直接存 `Solved(val,ty)`）
- `src/L13a_hybrid/unification.rs:808-983` — `solve_trait`（`:906`, `:929-931` 两次 `eval(cxt.env, tm)`）
- `src/L13a_hybrid/unification.rs:727-762` — `solve_with_pren`（对照：rename→lams→eval→Solved）
- `src/L13a_hybrid/unification.rs:1044, 1416, 1424` — 触发 `solve_multi_trait` 的 unify 收尾
- `src/L13a_hybrid/elaboration.rs:1044` — Def 臂 `solve_multi_trait(..., MetaVar(0), true)`
- `src/prelude/hdl/hdl-ops.typort:13-16` — `impl[width: Nat] Add[UInt[width],...] for UInt[width]`（本次实例）
- `src/L13a_hybrid/prelude.rs:146` — `finish_decl_output` 的 `nf` 调用点
