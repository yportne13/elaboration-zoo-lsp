# Reference `DanglingLevel` on typed values inside defs（诊断，2026-12-23）

> 状态：**已修**（2026-12-24，根因与修法见文末「2026-12-24 修复：检查期 effect 不是程序状态」）。
> 本文前半部分保留的是**排查过程**（六次失败尝试 + 逐次测量）作为该 bug 的完整档案；
> 其中「`lookup_hit` 兜底造 rigid」的猜测**不是**根因——决定性证据见文末的 `[leak]` 差分。

## 最小复现

```typort
def incT[w: Nat](v: UInt[w]): UInt[w] = v + 1
def mkV(): UInt[8] = UInt.mk(None, createWidth("v", 8))
println(incT[8](mkV()))
```

- **L13a**：Ok。
- **Reference**：`DanglingLevel` panic（`src/L13_namespace/mod.rs:1703` 的 `lvl2ix` 护栏），
  栈为 `lvl2ix → Infer::quote_inner (mod.rs:4476/4477) → quote_dec → nf`。

## 根因（已被现场打印确认）

- 崩的时候 quote 的上下文是 `l = 0`，被 quote 的值里含 **`HType::hBits(w)` 且 `w = Rigid(0)`**。
- 也就是说：`def incT[w]` 体内由 `tcoreUBin` 构造的 `CoreBox`（`TExpr` 索引里的宽度）捕获的是
  **定义声明上下文的刚性宽度**，而不是应用点的 8。`tcore` 是**语法载荷**（不会被求值），
  所以它带着一个 `Rigid(0)` 一路进到 `nf`/quote，越界。
- 这类「求解出来的 meta 被冻结成绝对 `Val`」和 `docs/l13-typeclass-instance-nat-param-bug.md` 是同一族：
  `MetaEntry::Solved(Rc<Val>)` 无法表达**随上下文参数化**的解，于是隐式宽度在应用点没有被代入。
- 固定宽度的用法（`w` 就是具体 8）不受影响——`Nat(8)` 是闭值。

## 试过的修法（未完成、已回退）

- 在 **def 泛化边界**把已解的开放 meta 重化成定义自身层级的 de Bruijn 变量（zonk/reify），
  让应用点通过替换拿到正确宽度。实现上需要重构三处 iterator map（改为显式循环 + `zonk_rebuild_list`），
  编译修好后**未跑完门禁**（被回退以解锁其它 agent），因此**不能声称有效**。

## 后续最小诚实边界

1. 先落地**不 panic**：在 def 边界检测越界层级，转成 **ERROR 诊断**（`eval_budget::DanglingLevel` 已经是
   类型化 payload，三处 LSP catch_unwind 边界也认得），而不是 `panic_any`。这是编译器健壮性要求，
   与「修不修泛化」解耦。
2. 再评估 zonk/reify 的通用修法；验收标准是：上面的最小复现在 Reference 上 Ok，
   且 `--lib L13_namespace::` 保持 602/0/13、Reference sanity 绿。
3. 修好之后才能把 `hdl-signals.typort` 的 `counter` 改成 typed surface 运算符（`16-counter` 才能真正进 core）。

## 为什么值得修

- 任何「带 Nat 参数的 def 里用 typed 算子」都会撞上它（不只是 counter）；
- 它让 Reference 与 L13a 在**同一份 prelude**上分叉（L13a Ok、Reference panic），而 lib 门禁用 Reference。

## 2026-12-24：L13a build/emit 路径的实例（第二处）

**复现**：平凡模块

```typort
module smoke { input a = UInt[8]   output y = UInt[8]   y := a }
```

`TYPORT_LSP_ENGINE=l13a typort build` → `panicked at src\L13a_hybrid\mod.rs:823: lvl2ix: Lvl(0) out of range at
Lvl(0)`，CLI 打印 `Error: "typort worker thread panicked"`（整个 worker 死掉）。同一模块 `l13a check` 正常。

**栈**：`cli.rs` big-stack worker → `run_build` → `emit.rs:163 emit_design` → `lib.rs:3324 process_file` →
`lib.rs:1737 infer.nf(...)`。`nf` 以 `l = env.len() = 0` quote；被 quote 的项是 emit 追加的那行
`println(designVL(smoke.create.tree))`。

**被 quote 的值**：根是 stuck prim `Decl(string_concat, spine=2)`，第 2 个实参是整棵 HDL design 记录；悬空
`Rigid(0, [])` 位于记录深处的 **stuck 投影**里（首现路径如
`sp>Match>…>Obj(expr)>Match>Obj(defs)>…>Obj(name)`，以及 `Obj(data)`/`Obj(num)`）。即这是**值层**冻结
（`bn.name` 这类投影），不是 term-index（Tm）载荷 —— 与 Reference 侧 `incT[w]` 那例不同。

**已排除**：声明期的 Module 自检 pass（`elaboration.rs:962-988`，用 fresh rigid 跑一遍 create 体）关掉后
panic 仍在（只是更快）。

**尚未钉死**：具体是哪个 meta/def 把 `bn` 冻成绝对 Val（decl 表扫描全是假阳性：Sum binder 参数本来就合法地
存 `Rigid`）。首选假设仍与本文同族：检查 `smoke.create` 体时创建的 meta 被解成含 `Obj(Rigid(0), name)` 的
**开放值**，而 `MetaEntry::Solved(Rc<Val>)` 只能存绝对 Val。

**下一步决定性诊断**（约 15 行）：在 `force` 的 `Val::Flex` 臂上维护 thread-local 的「正在展开的 meta 栈」，
只在 `quote_arm` 的 `Val::Rigid` 越界分支打印该栈 + `dbg_shape`。判据必须用 quote 的层数，不能用
`env.len()`（运行时 create 体内 `env.len()=1`，`Rigid(0)` 看着「在范围内」）。

**修法（待落地）**：
1. **（已落地）robustness 边界**：`lib.rs:1733` 的 println 渲染（`infer.nf` + pretty）原本在 per-decl
   `catch_unwind` **之外**，越界 panic 直接杀掉 worker；现在把它独立包进 `catch_unwind`，失败转成
   `internal error: L13a println rendering panicked: …` 的 ERROR 诊断，CLI 正常退出 1。
   实测：`typort build` 由 `Error: "typort worker thread panicked"` 变成两条该诊断。**这不是修复**。
2. **（真修，已试一次但无效，已回退）def 边界 zonk**：新增 `zonk_tm(&self, decl, l, t)`（仿 `shift_tm` 走项，`Lam/Pi` 递进、
   `Match` 用 `p.bind_count()`），在 `Tm::Meta(m)` 且已解时 `self.quote(decl, l, v)`，把定义声明上下文的
   rigid 变成正确的 `Tm::Var(Ix)`；调用点在 `elaboration.rs:1055` 的 `check` 之后、终止检查之前，
   用便宜的 `tm_has_meta` 扫描做前置判断。若同一冻结还能经类型值（`DeclEntry.ty`/`intern_quoted_type`）到达，
   在那些存点同样 zonk。
3. 若 (2) 不足：把 `TraitMetaInfo.template` 的机制推广到所有 meta（记录每个 fresh_meta 的创建 `cxt.lvl`，
   在 def 边界把开放解重化成该层的 de Bruijn）—— 即本文开头的「def 泛化边界 zonk」，不要半成品。

**构建/性能陷阱**：dev profile（opt 0）下该 repro 要几分钟且吃几 GB；`--profile test`（opt 2）下约 50–70 s。
回归测试用 `env!("CARGO_BIN_EXE_typort")`（test profile）并在**子进程**上设 `TYPORT_LSP_ENGINE=l13a`，
不要 `std::env::set_var`（测试并行）。

### 2026-12-24 第一次尝试的记录（无效，已回退）

按上面 (2) 写了 `zonk_tm(&self, decl, l, t)`（仿 `shift_tm` 走项，`Tm::Meta` 已解 → `self.quote(decl, l, v)`，
`Lam/Pi/Let` 递进、`Match` 按 `p.bind_count()`；`zonk_tm_if_meta` 先用 `tm_has_meta` 预筛），并在
`elaboration.rs` 的 `self.check(&cxt, bod, vtyp)?` 之后、终止性检查之前调用，编译通过。

**结果：L13a build repro 仍然 panic**（同一个 `lvl2ix` 站点）。结论：**这个 producer 不经过被检查的定义体项**——
也就是说冻结发生在别处（很可能在 class/`create` 的字典值或 `DeclEntry.val` 里，而不是 def body 的 `Tm::Meta`）。
因此这次改动已 `git checkout HEAD` 回退，没留在树里（不能留一个「看起来修了但没修」的引擎改动）。

下一步按上文「决定性诊断」：在 `force` 的 `Val::Flex` 臂维护 thread-local 的展开栈、在 `quote_arm` 越界分支打栈，
**先点名是哪个 meta**，再决定 zonk 放在「def body」「module/class seal」还是「所有 meta 的创建层」——
这一步不做完就写 zonk 是在猜，正是本仓 AGENTS.md 禁止的那种修法。

## 2026-12-24 点名结果：容器是 `BlackBoxRegistry`

在 `quote_arm` 的越界分支（`L13A_WHO_HOLDS=1`）扫描 `cxt.decl()` 的每个 `DeclEntry`（`.val`/`.ty`）与整张
`mutable_map`，命中唯一一处：

```text
[who] quote l=Lvl(0) Rigid(Lvl(0)) spine_len=0
[who] global BlackBoxRegistry holds it: SumCase BlackBoxRegistry.mk fields=["entries"]
```

即全局 `BlackBoxRegistry` 的 `entries` 里有一条 `BlackBoxEntry`，它的 `BlackBoxInfo` 带着 `Rigid(Lvl(0), [])`。

### 已排除的三条（都有实验）

| 假设 | 实验 | 结果 |
|---|---|---|
| 某个 solved meta 冻结了它 | 越界时扫整张 meta 表找含该 rigid 的解值 | **没有命中**（展开栈也是空） |
| def body 的 `Tm::Meta` 携带它 | 在 def 边界加 `zonk_tm` | panic 仍在（已回退） |
| 声明期 Module 自检 pass 往全局写 | (a) 自检外围快照/回滚整张 `mutable_map`；(b) `L13A_NO_SELFCHECK=1` 整段跳过 | **两种都仍然 panic** |

### 机制（与 prelude 注释对得上）

- 注册点是 `hdl-macros.typort:242`（`blackbox` 宏体内）：`bbRegisterLast(stringify $name, BlackBoxInfo.mk(__bbgens))`。
- 宏体在类体**中立轮**（类参还是 rigid）就会跑一次，写进一条带 rigid 的 entry；`bbRegisterLast` 是 **last-wins**，
  注释写明靠「ground `create` 轮覆盖中立轮」（hdl-macros.typort:137-144）。
- 但**只声明、从未实例化**的 blackbox 永远等不到 ground 轮覆盖，于是这条中立 entry 留在全局里；
  `designVL` 会把注册表内容带进设计记录，在 0 层 quote 它 → `lvl2ix` panic。
  平凡模块（`module smoke {…}`，无任何 blackbox）也会踩到，因为 prelude 自己会声明 blackbox（如 `SyncRam`）。

### 修复候选（下一步择一落地）

**(B，推荐）注册挪到「实例化」而不是「声明」**：`BlackBoxRegistry` 的语义是「设计记录里用到的 blackbox」
（hdl-core.typort:3468 的注释也是这个意思）。在 `blackbox` 宏的实例化路径（参数已经 ground）调用 `bbRegisterLast`，
声明轮不再写注册表；纯组合/无 blackbox 的设计里注册表保持 ground 空表。

**(A）只在参数 ground 时注册**：理论上更直接，但 Typort 侧没有「值里是否含 rigid」的判定原语，
需要在引擎里加一个 prim（`typort_no_unbound_rigid`），代价是给 prelude 加一个新原语。

**(C）打印侧跳过非 ground 的 entry**：`designVL` 读注册表时过滤掉含 rigid 的条目。这是**遮掩**，
注册表本身仍然脏；只可作为临时配 B 的保险。

### 结论

这次不是「老的 lvl2ix 修复失效」，而是**一条新的产出通道**：`blackbox` 宏的声明轮把带类参 rigid 的记录写进全局，
且 last-wins 在这类设计里等不到覆盖。修法在 prelude 的注册时机（B），不在 elaborator 的 quote 侧。

### 2026-12-24 第二次尝试：封印 `bbRegisterLast` 的写入（无效，已回退）

按候选 (B) 的第一步，把 `hdl-macros.typort:242` 的 `bbRegisterLast(...)` 删掉（注册表本来已无 prelude
读者，codegen/检查读 `bbMarkerExpr` 节点），让 `BlackBoxRegistry` 只剩 ground 空种子。重build 后：
**panic 仍在**（同一站点、同一 `Rigid(0, [])`）。

结论：**被 quote 的设计记录里的那个 rigid 不是「从注册表读出来的副本」** —— 注册表只是「也持有它」的
容器之一。也就是说，扫描「谁持有」只能指出同源容器，不能指出**被打印的值是哪条路径构造的**。
改动已 `git checkout HEAD` 回退（不能靠删数据源蒙混过关）。

**下一步必须换成「按值追踪」而不是「按容器扫描」**：

1. 给类参/bn 的 rigid 一个**可辨识的身份**：把 `class_param_vals` 里每次 push 的 `Val::Rigid(a_cxt.lvl)`
   改成带唯一编号的形式（例如在 spine 里塞一个不会被求值的 `Var` 标记，或用一个旁路表把
   `(lvl, 创建序号)` 映射到「哪个类、哪个参数」），这样越界时打印的 `x` 就能直接指名创建者；
2. 或者在最外层（`emit::emit_design` 追加 println 那段）**只拿 ground 的模块值**：`smoke.create` 在
   真实实例化时参数已是 ground（`bn` 也是 `BindingName.mk ""`），如果打印用的值来自那次求值就不会有 rigid；
   现在的结果说明打印用的值来自**另一次带 rigid 的求值**（很可能是声明期自检之外的另一条 `force`）。

这条路径的正确修法仍然在「`force`/缓存点只保存闭值」一侧，而不是删某个全局。

## 2026-12-24 第三次：rigid 身份表 —— **点名成功**

在 `elaboration.rs` 造类参/bn rigid 的两处加旁路身份表（`Infer::rigid_origins`，只在
`L13A_WHO_HOLDS=1` 时记录，零语义影响），越界时打印该层级的所有创建点：

```text
[who] quote l=Lvl(0) Rigid(Lvl(0)) spine=0 origins_total=1 same_lvl=["smoke.bn"]
```

**结论：悬空 rigid 就是 `module smoke` 的隐式 `bn`（`elaboration.rs:752` 的 `Val::Rigid(a_cxt.lvl)`），
而且全进程只创建过 1 个 0 层 rigid** —— 也就是说：

- 被打印的设计记录，是**在类声明上下文里（`bn` 还是 rigid）求值 `create` 体**时构造的；
- 由于只有一个 origin，可以确定不是「真实例化」那次（那次 `bn` 是 `BindingName.mk ""` 的闭值）。

### 由此推定的机制（与所有实验一致）

宏体（`module`/`blackbox`）在类声明轮被求值时，`create` 体里的 `checkModuleTreeAll` → `registerModuleTree`
把**中立轮**的 `ModuleDef` 写进 `ModuleRegistry`（FIRST-WINS）；真实例化轮再来时被 FIRST-WINS 丢弃。
于是设计记录里永远留着中立轮的 def，它的 `bn.name` 等字段是 `Obj(Rigid(0), …)` 这类卡住投影。
这解释了为什么：删 blackbox 注册（不同全局）、回滚 `mutable_map`、跳过 Rust 侧自检 pass 都无效 ——
写点在**宏体里的 `checkModuleTreeAll`**，而它属于 prelude 代码，不在我改的那三处。

### 修法（下一步，二选一）

**(1) 给引擎加一个原语 `typort_neutral_value(x): Boolean`**（值是否为/含 `Rigid`），宏在求 `create` 体前算出
`neutral = neutral_value(bn)`，把中立标记传进 `checkModuleTreeAll(...)`，中立轮**只跑检查不登记**；
ground 轮照常登记。这是「注册的是设计里真正用到的 ground def」这一语义的直接实现。

**(2) `registerModuleTree` 改 LAST-WINS**：ground 轮的 def 覆盖中立轮。缺点是「只声明不实例化」的模块仍留
中立 def（虽然不会被打印，但注册表脏），且 `num` 计数需要额外汇总逻辑。

(1) 更干净，但要在 L13a 注册一个新 prim（`cxt.rs` 的 prim 表和 `prim_reduce` 各一处）并在宏里穿一个参数；
(2) 改动最小但留下脏数据。**建议做 (1)**，并把 `isNeutralValue` 做成 prelude 可用的公开谓词。

### 诊断工具已保留（env-gated，零开销）

`Infer::rigid_origins` + 两处记录点 + `quote_arm` 越界分支的打印，全部只在 `L13A_WHO_HOLDS=1` 时生效；
全量 lib 门禁 `1076 passed / 0 failed / 13 ignored` 不受影响。以后同类问题可以直接用它点名。

## 2026-12-24 第四次（选项 1）：ground 门控注册 —— **同样无效，已回退**

实施内容（全部已 `git checkout HEAD` 回退）：
1. 新增 prim `str_is_ground : String -> Boolean`（`cxt.rs` 签名 + `prim_reduce` 臂）；
2. `hdl-check-graph.typort` 新增 `checkModuleTreeAllIf(t, reg)`：检查照跑、只有 `reg` 为真才
   `registerModuleTree`；
3. `hdl-macros.typort` 的 5 处宏调用改成 `checkModuleTreeAllIf(get_global("ModuleTree"), str_is_ground(bn.name))`。
   中立轮 `bn.name` 是卡住投影 ⇒ `false` ⇒ 不登记；ground 轮是字面量 ⇒ `true` ⇒ 登记。

**结果：panic 仍在**（同站点）。

## 四次失败汇总（这是目前最可靠的认识）

| # | 假设 | 改动 | 结果 |
|---|---|---|---|
| 1 | def body 的 `Tm::Meta` 携带它 | def 边界 `zonk_tm` | 无效 |
| 2 | 声明期自检 pass 写全局 | 回滚 `mutable_map` / 跳过 pass | 无效 |
| 3 | `bbRegisterLast` 写的 | 封印写入 | 无效 |
| 4 | `ModuleRegistry` 中立轮登记 | ground 门控注册 | 无效 |

**共同结论：被 quote 的那个冻结值，不是从这些全局/登记表读出来的副本。** 它只能是**被打印的项本身**
（`println(designVL(smoke.create.tree))`）在 `nf` 求值过程中就地构造出来的 —— 也就是说 `designVL` /
`smoke.create.tree` 的求值链里，有一段对 `bn` 的 **`Match` 没有得到求值**（agent 早先的路径扫描里那个
`sp>Match>Match>…>Obj(expr)>…>Obj(name)` 前缀正是「卡在 rigid 上的 match」）。

### 下一步唯一还值得做的测量

在 `nf`（`mod.rs:3113`）里（`L13A_WHO_HOLDS=1` 时）打印：
1. 被 normalize 的**项**（截断）；
2. 归一化结果**根的构造子链**（深度不限、只打构造函数名与 `spine` 长度）；
3. 一旦结果里出现 `Match(Rigid(0), …)`，打印该 `Match` 的**分支数**与第一个分支体的前 40 字符。

这能回答「哪段源码在 print 求值里引入了对 `bn` 的卡住 match」。若它来自 **prelude 的 `designVL`/`moduleDefVL`
自身的某个 `match bn…`**（例如按 `bn.name` 去查什么表），那才是根因，且修法在 prelude 而不在引擎。

在此之前**不要再改引擎或 prelude**：四次都是「改了一个合理的点、panic 不动」，说明我们还没找到真正的
求值链，继续改就是猜（AGENTS.md 明确禁止）。

## 2026-12-24 第五次测量（`nf` 追踪）—— **根因定位到 trait 字典实例**

在 `nf` 里（`L13A_NF_TRACE=1`）打印被归一化的项、值链、以及项里每个 meta 的解，得到：

```text
[nf] l=Lvl(0) instr=App(Decl("designVL"),
        App(App(Let("$tree" @ …,
              Pi("Self" @ …, Impl, AppPruning(Meta(MetaVar(22533)), []),
              Pi("$$" @ …, Impl, App(Decl("$trait_name$smoke"), Var(Ix(0)), Impl), …))))
[nf] meta 22533 SOLVED chain   U(0)
[nf] value chain:  Decl(string_concat) spine=2
…panic lvl2ix at Lvl(0)…
```

读法：

1. `println(designVL(smoke.create.tree))` 被 elaboration 展开成
   **`App(Decl("designVL"), App(App(Let("$tree", …), …), …))`** —— `smoke.create.tree`
   走的是 **class-as-trait 的字典实例**（`$trait_name$smoke`），而不是直接调 `create`。
2. 求值结果是 **卡住的 prim 应用 `Decl(string_concat) spine=2`**（`designVL` 的体本身是
   `string_concat`，两个实参里第二个是设计记录）。也就是说 `designVL` 没被归约 —— 它的实参里有
   **卡住的值**，其中就有 `Match(… Rigid(0) …)`（与 agent 早先的路径扫描
   `sp>Match>Match>…>Obj(expr)>…>Obj(name)` 一致）。
3. 由此 `Rigid(0)`（= `smoke.bn`，`rigid_origins` 已点名）是**在字典实例的值里**被带过来的 ——
   实例在**类声明轮**（`bn` 还是 rigid）就已经求解/缓存，之后每次 `smoke.create.tree` 都复用这份实例。

**这才是根因**：它属于 `docs/l13-typeclass-instance-nat-param-bug.md` 记录的同一族
「trait 字典实例在创建处求值、把创建处的 rigid 冻结进解值」；`2212886c` 修的是 Nat 参数那一例
（在创建处的 env 里 eval），但**隐式 `bn` 这条例外没覆盖**。前面五次改引擎/全局/登记表都无效，
因为它们都不在「字典实例的求解与缓存」这条路径上。

### 修法（下一刀，正确位置）

沿用 `TraitMetaInfo.template` 的机制（hdl 里已有的 `TraitMetaInfo { goal, scope, template }`）：
给**每个** trait 实例求解点记录「创建处 scope」，并在实例解值里把 `bn` 这类**隐式实参**也纳入
template 重化（现在只做了 Nat 参数/方法闭包那一层）。验收：
1. `typort build`（L13a）对平凡模块 exit 0、生成 `module smoke`、stderr 无 `lvl2ix`；
2. 全量 lib 门禁 1076/0/13；
3. `--features l13-ref` 下的历史测试不受影响（它们已封存，不作门禁）。

### 说明

`nf` 的这次追踪是临时插桩（每次 `nf` 读环境变量，热路径不可接受），已 `git checkout HEAD` 回退；
结论写在这里。。诊断代码（`Infer::rigid_origins`）已随清理移除；`nf` 追踪也已回退。结论保留在本文与
`docs/l13a-build-lvl2ix-bug-report.md`（交给专家的问题记录）。

## 2026-12-24 第六步：为什么「跳过自检 pass」也没用 —— 待验证的两个候选

`rigid_origins` 的结论是「全进程只创建过 1 个 0 层 rigid，标签 `smoke.bn`」，创建点在
`elaboration.rs` 类体处理的**绑定**处（`bn_val = Some(Val::Rigid(a_cxt.lvl, …))`）。注意：
**绑定本身无条件执行**，我先前关掉的只是它后面那段「声明期自检 pass」（`if has_module { … force … }`）——
所以「跳过自检 pass 仍 panic」只说明**除了那次 force，还有别的地方拿着这份带 rigid 的 `a_cxt` 求值**。

两个候选（都需要一次实测来判定，不要再猜）：

1. **类体字段值在声明期被求值**：宏体里的 `let _ = …` 语句被折成 `_` 字段，如果 class 声明期对
   `ClassItem::Field` 的**值**做了求值（不是只做类型检查），那么 `checkModuleTreeAll` / `registerModuleTree`
   就会在中立轮跑一遍，把带 `bn` rigid 的 def 写进全局。
2. **字典实例缓存**：`$trait_name$smoke`（`need_create: true` 的 inherent impl）在声明期生成时，
   其值里若缓存了某次用 `a_cxt` 求值的 `tree/_res`，则后续 `smoke.create.tree` 永远复用这份冻结值。

### 判定实验（约 20 行，决定性）

给 `rigid_origins` 的记录加**相位标签**：在类体处理里维护一个 `Cell<&'static str>`，进入自检 pass 前置
`"selfcheck"`，其它分支置 `"class-body"`；并在 `registerModuleTree` 的**调用时机**打印当前相位
（可以用 `L13A_WHO_HOLDS` 复用，只需在 Rust 侧把相位写进一个全局可读的 `Cell`，prelude 那边不必动）。

判定标准：
- 若唯一那条 `RegisterModuleTree` 发生在 `"class-body"` 相位 ⇒ 候选 1 成立，修法是「类体字段值声明期不求值」
  （或求值但仍走 throwaway 语义：不写任何全局）；
- 若发生在 `"selfcheck"` 相位 ⇒ 说明我上一轮关掉的那段并没有真的被跳过（需要复查 patch 是否命中），
  修法就是让该 pass 的全局写入真正 throwaway。

### 为什么不再继续改

已经五次「改了合理的点、panic 不动」。在相位标签给出结论之前，任何进一步修改都是猜 —— 这违反本仓的
「先有理论再改机制」纪律。下一步只需这 20 行相位实验，然后修点就唯一确定。

## 2026-12-24 第六次尝试：类体声明期「全局 throwaway」—— **仍无效，已回退**

相位实验（`L13A_WHO_HOLDS=1`）给出的事实：`ModuleRegistry` 的登记**多次发生在 `class-body` 相位**，
`selfcheck` 相位只有一次，而且 panic 紧跟在两条 `class-body` 登记之后。据此我按候选 1 修：把**整段类体处理**
（从 `a_cxt = cxt.clone()` 到第 3 步生成 trait impl 之前）包在 `mutable_map` 快照/回滚里，即「类声明不得改全局」。

**结果：panic 仍在**（同站点、同一 `smoke.bn`）。改动已 `git checkout HEAD` 回退。

## 到此为止的判断（重要）

六次尝试（def-body zonk、自检全局回滚、封 `bbRegisterLast`、ground 门控登记、rigid 身份表定位、类体全局回滚）
全部指向同一个事实：**这不是「某个全局被污染」，而是被打印的项本身在 `nf` 求值时重新求值了模块体，
并且那次求值用的 `bn` 是 0 层 rigid。**而 `bn` 的合成路径（`insert_go`：`BindingName.mk ""`）看起来是正确的，
说明它**不是**通过 `insert_go` 进来的 —— 更可能来自某个**闭包环境 / `lookup_hit` 的 `vvar` 兜底**：
`mod.rs:551` 的 `self.lookup_hit(x).unwrap_or_else(|| Val::vvar(x))` 会把「环境里查不到的层级」
**静默物化成 rigid**，正好产生一个空 spine 的 `Val::Rigid(0, [])`。

### 真正该验证的下一件事（不再改引擎）

在 `lookup_hit` 的兜底处（`mod.rs:551`）加**带环境快照的断言诊断**（env 变量门控）：当 `lookup_hit` 落空时
打印 `x`、`env.len()`（即 `cxt.lvl`）与该闭包创建时的 env 长度。若这里就是 `Rigid(0)` 的来源，
修法就是：**兜底不许静默造 rigid**（改为硬错误或显式 `Rigid` 携带来源标记），并在所有 `closure_apply` 调用点
检查「闭包环境长度 vs 应用层级」是否一致。这条能一次性解释为什么所有「全局/登记表」层面的修复都无效。

## 现状与产品影响

- `typort build` 的**默认引擎仍是 Reference**（`Engine::from_env` 默认 `Reference`），所以用户不会被这个 bug 影响；
  只有显式 `TYPORT_LSP_ENGINE=l13a` 才会走进 L13a 的 build/emit 路径。
- 该路径现在**不崩服务**：panic 被 `lib.rs` 的 `catch_unwind` 转成 `internal error: … println rendering panicked` 诊断，
  CLI 正常以 exit 1 结束（`607a6a68`）。
- 因此「把引擎级也封印、把 `typort build` 也切到 L13a」的前提是修好这条；在那之前，引擎代码继续编译、
  Reference 仅作冻结的 build/emit 路径，测试面已封存。

## 2026-12-24 修复：检查期 effect 不是程序状态

> 状态：**已修**（同日）。上一节「`lookup_hit` 的 `vvar` 兜底造 rigid」的猜测**不是**根因；
> 决定性的证据是 Def 臂 `check` 前后的 `mutable_map` 差分（见下）。

### 决定性测量（`[leak]` 差分）

在 `elaboration.rs` 的 Def 臂 `self.check(&cxt, bod, vtyp)` 前后对 `mutable_map` 做快照/差分
（env-gated `L13A_RIGID_TRACE=1`），一次 `typort build` 得到（节选）：

```text
[leak] def `whenBegin` check wrote global `WhenStack` with Rigid(0) at .data[0].data[0]hit
[leak] def `whenElseBegin` check wrote global `WhenStack` with Rigid(0) at .data[0].data[0]hit
[leak] def `registerModuleTree` check wrote global `ModuleRegistry` with Rigid(0) at .data[1].data[1].scrut.datahit
[leak] def `bbCtxAdd` check wrote global `BlackBoxCtx` with Rigid(0) at .data[0].data[0].data[0]hit
[leak] def `bbRegisterLast` check wrote global `BlackBoxRegistry` with Rigid(0) at .data[0].data[0].data[0]hit
```

即：**检查 `registerModuleTree` 的体时，`change_mutable_default("ModuleRegistry", …)` 真的执行了**，
把 `headModuleDef(t.data)`（`t` = 该 def 的第一个参数 = `Rigid(0)`）的卡住投影写进了全局存储。

### 机制

1. L13a 的 `check` 必须**求值** `let` 绑定与函数应用（算类型、绑定 `Define` 局部），因此检查 def 体时
   effectful builtin（`create_global` / `change_mutable*`）会真的跑；
2. def 参数在检查上下文里由 `cxt.bind` 绑成 rigid（`Val::vvar(lvl)`）——顶层 def 的第一个参数正是 `Rigid(0)`；
3. 这些写入**留在**全局存储，且在 `Lvl(0)` 的读者看来是「含自由变量的开放值」；
4. `typort build` 追加的 `println(designVL(top.create.tree))`：`designVL` 读 `ModuleRegistry`
   （`change_mutable_default(…, x => x, …)` 保留既有值），walk 到那些含 `Rigid(0)` 的 `ModuleDef`，
   在 `l = Lvl(0)` 的 `quote` 里 `lvl2ix` 越界。

这同时解释了此前六次「改全局/登记表」的尝试为什么全部无效：**写入点在检查器的求值插桩，不在任何一处的
登记语义**；被污染的值确实在全局里，但全局只是「容器」，不是「生产者」。

### 修法（已落地）

`Infer::check_globals_snapshot()` / `check_globals_restore(snap)`：检查前克隆 `mutable_map`，检查后整
体恢复；只保留检查器的输出/历史通道（`CHECK_KEEP_GLOBALS`：`CheckIssues`、`ModuleSigs`）。
三处调用点都在 `src/L13a_hybrid/elaboration.rs`：

| 调用点 | 覆盖 | 为什么 |
|---|---|---|
| Def 臂 `self.check(&cxt, bod, vtyp)` 前后 | 所有 `def` / `impl` 方法 / class 的 `create` 体 | 泄漏点就在这里（`registerModuleTree` 等） |
| class Phase A 未注解字段的 `check` 前后 | class 体字段值 | 同一求值插桩，参数是类参 rigid |
| 声明期 Module 自检 pass（`force(create[rigid…])`）前后 | 模块声明期检查轮 | 该轮本来就是「检查」，不是 create 的运行时 |

- 保留 `CheckIssues`：检查器的**输出**，LSP 按 decl 排水（声明期 HDL 告警通道）。
- 保留 `ModuleSigs`：HDL042 的**跨轮签名历史**（首个 ground 轮记录、后续轮比对）。丢掉它会让
  `08-control-flow` 的 forUnroll/forNested 碰撞告警与 Reference 引擎分叉（Reference 同样报，且必须位于
  module 输出之前——`prelude_load_tests::control_flow_for_unroll_warnings` 钉住了这一点）。

### 为什么正确

**检查不是程序求值。** 程序语义里 effect 只在 `create` / def 被真正应用（含 def-replay）时执行；检查期
为了算类型而做的求值，其全局写入不构成程序状态——后续任何读者读到它们都是错的（那些值还是开放的）。
把检查期的写入当成程序状态，正是本次 bug 的根因。

### 验收（实测 2026-12-24）

1. §1 的 repro：`TYPORT_LSP_ENGINE=l13a typort build` → **exit 0**；`target_typort/smoke.v` 为正确
   Verilog（8 位端口 + `assign y = a`），stderr 为空。修复后 test profile 下整条命令约 **1 s**；
   修复前同一条命令实测 **87.8 s**（大部分时间花在 panic 之前对污染记录的渲染展开上）。
2. 单元回归 `src/L13a_hybrid/tests.rs::test_check_time_global_writes_are_discarded`（检查一个带参 def
   体的 `create_global` 后，全局里不得有该键）。
3. 集成回归 `tests/l13a_build_engine_tests.rs`（子进程 `typort build`，L13a；断言 exit 0 /
   `module smoke` / 无 `lvl2ix`、`panicked`）。test profile 实测约 1 s（旧文档里的 50–70 s 是污染态的开销）。
4. 门禁：`cargo test --lib` = **1077 passed / 0 failed / 13 ignored**（84 s）；
   `cargo test --tests` = **154 个 `test result` 行全部 ok，合计 5117 passed / 0 failed**（含新建的
   `tests/l13a_build_engine_tests.rs`）。
5. 诊断插桩（`L13A_RIGID_TRACE`、`[leak]` 差分、`nf` 的越界 walker、`quote` 路径栈）全部移除；
   `lvl2ix` 的 `assert!(x.0 < l.0)` 断言保留（内部不变量守卫，不降级为 `Ix(0)`）。

### 诚实边界

- **运行时 effect 不变**：`create_global` / `change_mutable*` / def-replay 的语义不变；改变的只有「检查期
  为了算值而执行的写入不再持久」。
- 若有 prelude 代码依赖「检查期写全局、后续读者读」这条通道，它的行为会变；全量 lib/tests 门禁与
  examples gate 未发现这样的依赖。
- `ModuleSigs` 的记录里仍可能带检查轮的 rigid 名字——这正是 declaration 轮与 create 轮签名不同的来源，
  Reference 亦然；保留它是为了 HDL042 行为与 Reference 一致，不是新的语义保证。
- **回滚边界**只覆盖「检查/自检的求值段」：def 体 `check`、class Phase A 字段 `check`、声明期 Module 自检
  `force`。trait 求解（`solve_multi_trait`）与 def 值的求值（`force(eval(t_tm))`，含声明序副作用的语义）
  不在其内——前者会 force 字典方法体（已有注释记录的提前副作用），后者按设计就该在声明序发生。
  若未来发现求解期写入也把开放值带进设计状态，应把回滚边界扩到求解段。
- 孪生 `bump_spine_iter`（`l12-twin`，默认封印）没有同步此修复；L13 参考版的同类路径（本文开头的
  `incT[w]` `DanglingLevel`）**仍未修**，属另一条记录（`docs/l13-ref-sealed.md`）。
- **新暴露的既有问题（不属于本修复）**：L13a 的 build/emit 路径此前一直 panic，因此从没被比对过输出。修复后
  首次可跑 `typort emit examples/hdl/09-hierarchy.typort --top myAdder[8]`：Reference 输出 8 位端口
  （`input wire [7:0] a`），L13a 输出 1 位（`input wire a`）——这是 prelude 自己会报 HDL004 的
  「宽度非 ground ⇒ 退化成 1 bit（frozen width）」行为（`docs/l13-typeclass-instance-nat-param-bug.md`
  同族），与本修复无关，仍是 L13a 待修的独立缺口。
