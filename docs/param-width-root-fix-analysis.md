# 参数化模块宽度冻结：根治路线分析（2026-12-24）

对象：`module m[w: Nat]` 里用 `w` 的宽度（端口 `UInt[w]`、`regNext`、`Mem.readSync` …）
在 L13a 下被打印成 1 位。本文是**调研 + 路线分析**，不包含实现。

## 1. 新的实测事实（决定了路线选择）

用一个**混合端口**模块（同一模块里既有字面宽度、也有参数宽度）：

```typort
module mixed[w: Nat] {
    input a = UInt[w]   // 参数宽度
    input c = UInt[8]   // 字面宽度
    output o = UInt[w]
    output d = UInt[8]
    o := a
    d := c
}
module top { … let u = mixed.create[8] … }
```

把出码守卫的扫描结果临时打出来（`WidthScan` 已有 `groundCount` / `bad`）：

```text
module mixed: groundWidths=2, first non-ground signal `a`
```

**读到的事实（更正版）**：

1. 字面宽度的端口是 **ground**，由 `w` 派生的端口**非 ground**。
2. **但这不能证明「打印的 def 来自实例化轮」** —— 更正：字面宽度在**任何一轮**都是 ground
   （`UInt[8]` 的 8 是字面值），所以 `groundWidths=2` 与「中立轮的 def」同样兼容。
   我先前由这一点直接推出「实例化时 `w` 没绑成 8」是**过度推断**，现已修正。

当前仍然成立的只有：**被打印的端口 Expr 里，`w` 派生宽度是一个非 ground 的值（rigid 或卡住的项）**。
到底是「实例化轮的 `w` 仍是 rigid」还是「中立轮的 def 被登记后 FIRST-WINS 留住」，
必须用 §5.4 的端口创建期插桩来区分（见下）。

这把问题的位置从「端口工厂/打印」挪到了**class 参数在实例化点的绑定**——
与 `docs/l13-typeclass-instance-nat-param-bug.md` 的 `?w := λspine.Rigid(0)` 完全一致，
但具体那一条是 **class-as-trait 字典的自参（Self / 类参）取自声明上下文**。

## 2. 两个路线的可行性（修正版）

### 路线 B：打印真正的 Verilog 参数化模块（`#(parameter W)`）

目标形态：

```verilog
module mixed #(parameter w = 1) (input wire [w-1:0] a, input wire [7:0] c, …);
…
mixed #(.w(8)) u (.a(x), .c(z), .o(s), .d(t));
```

**已有材料（好消息）**：blackbox 路径已经实现了整套机制 ——
`bbParamsDeclStr`（`module Name #(parameter K = v, …)`）、`bbInstParamsStr`（` #(.K(v), …)`）、
以及用 **marker Expr 字符串**在 create 期渲染、由 `collectInstHelp` / `blackboxDefVL` 拾取。
所以「参数串怎么渲染/怎么带」不需要新发明。

**B 的致命缺口（实测决定）**：实例侧的参数值 `8` 在子模块里**已经丢了**（class 参 `w` 是 rigid）。
所以 `#(.w(8))` 无处可取 —— 除非另外记录「调用点的实参」：

- 选项 B-i：**在调用点记录**。父模块的 `let u = mixed.create[8]` 里 `8` 是字面的 ground 值，
  但预置代码里没有任何钩子能在**父**模块记下它（`mkInstanceIfParent` 在**子**的 create 体内跑，只知道 `bn.name`）。
  要做就得让 elaborator 在「应用某个 `Module` 类的 `create` 且实参含 Nat」时，往当前模块追加一条 marker ——
  这是引擎侧对 HDL 语义的耦合，代价与风险都不低。
- 选项 B-ii：从**连接宽度**反推（父侧 `x` 是 8 位）。脆弱（端口顺序/多端口/转换都会坏），不建议。

**另外的成本（可量化）**：

- 预置里处理 `createInWidth` 的**扫描点 20 处**（`hdl-check` 4、`hdl-verilog` 8、`hdl-core` 6、
  `hdl-check-graph` 1、`hdl-verilog-compat` 1、`hdl-types` 1）；再加端口 6 个变体 × 20 ⇒ 至少 20 个新臂
  （或引入 1 个 wrapper 节点再改 20 处「透过它」）。
- 端口行渲染是单一入口 `portLineSingle`（`hdl-verilog` 532），宽度渲染是单一入口 `widthRange`（490），
  这两处好改；但**符号从哪来**必须由宏带过来：需要 `stringify` 能作用于 `raw` 宽度表达式（现在确认的只是 ident 可用），
  且要限定在「宽度就是一个参数标识符」这一常见形态（`2*w` 之类需要括号化，另说）。
- `ModuleDef` 要加参数表 + manifest JSON 的 width 字段要能表达符号。

**B 单独不能修这个 bug**（实例值已丢），它只是**产品特性**：让宽度泛型模块在 Verilog 里保持泛型
（同一设计里同一模块名被不同宽度实例化时，靠 `#(parameter)` 才能共享一个 module 定义）。

### 路线 A-lite：让 class 参数在实例化点是 ground（窄修）

**目标**：`mixed.create[8]` 时，class 参 `w` 必须是 `Nat(8)`。这样端口宽度直接是 ground，
`width_range` 正常返回 `[7:0]`，**打印侧一行都不用改**，也不需要 `#(parameter)`。

**要查的点**：`$trait_name$NAME`（class 派生字典）是 `λ(类参). dict` 形式的 def（`elaboration.rs` 1583-1630 合成），
使用点的应用由 `insert_go` 补隐参。冻结发生在「字典应用时 Self/类参取自声明上下文」。
要做的就是把**自参/类参改成使用点求值**（与 `2212886c` 在 trait 实例上做的事同型，但对象是 class 字典）。

**代价估计**：单点机制修正 + 测试，量级 1–3 天；回归面在 `insert_go` / 字典应用 / class 参数绑定，
比「全量 meta 解重写（路线 A）」小一个数量级。

### 路线 A（全量）：meta 解「随消费点参数化」

`MetaEntry::Solved(Val)` 改成「Term + 创建 scope」两种形态，`force` 展开时在消费点 eval。
修的是**整族**（typeclass Nat 参数、`DanglingLevel`、1-bit `regNext`）。代价：触及 `force`/`solve_trait`/
`quote`/`subst_sp`，数天且高风险；必须先用诊断量化「含创建期 rigid 的解」比例。

## 3. 结论与建议

1. **先做 A-lite**：它最可能用一次窄修把宽度变成 ground，从而**不需要任何打印侧改动**。
   验收：`mixed`/`paramPort` 在 L13a 下输出 `[7:0]`；守卫自然放行；`groundWidths` 与端口数一致；
   `01-basics`/`09-hierarchy`/`21-crossclock` 的参数化模块同样正确；门禁 `--lib` 与 `--tests` 全绿。
2. **B 单独立项**（要不要做取决于产品需要「宽度泛型 Verilog 模块」）。它依赖 B-i（调用点记录实参）
   或 A-lite 先修好（后者让子模块自己就能拿到 ground 值 ⇒ `#(.w(8))` 可从 create 期渲染）。
3. **A 全量**留作长期：A-lite 若发现根在 `MetaEntry` 本身（而不是字典自参），就必须上 A。
4. 守卫继续保留，作为任何时期的最后安全网。

## 4. 若选 B，最小可用切片（建议顺序）

1. `Expr` 加**一个** wrapper 节点（`widthSym(inner: Expr, name: String)`），而不是 6 个新端口构造子；
   在 20 个扫描点各加「透过 wrapper」的臂（语义不变）。
2. 宏：端口声明的宽度若是裸参数标识符，就带符号 `widthSym(createInWidth(…), "w")`（需先验证 `stringify` 作用于 raw）。
3. `portLineSingle`：宽度非 ground 且有符号 ⇒ 用 `[w-1:0]`；`ModuleDef` 记参数名 ⇒ 头部发 `#(parameter w = 1)`。
4. 实例行：B-i（调用点记录）或等 A-lite 后由子模块 create 期渲染 `#(.w(8))`。
5. manifest 的 width 字段支持字符串；`verilator --lint-only` 作为出码验收。
6. 回归硬约束：**固定宽度设计的输出逐字不变**（49 示例 + `cargo test --tests`）。

## 5. 「类参绑成 rigid」这个设计：当初为什么这么做，有没有问题

### 5.1 当初的意图（代码/注释里的证据）

1. **class 体必须在声明期检查**：要在声明处报错、要为未注解字段解出类型、要建立 `create` 的类型、
   要合成 class-as-trait 字典。此时类参**尚不知道具体值**，所以用 `Val::Rigid(a_cxt.lvl)` 这种
   「不透明的任意参数」占位符 —— 这是依赖类型语言的常规做法：让检查在「任意参数」下完成。
   若改用 meta，后续 unify 很容易把参数误解成某个具体值（不健全）。
   （`elaboration.rs` 类体处理里 `class_param_vals.push(Val::Rigid(a_cxt.lvl, List::new()))` 与
   `bn_val = Some(Val::Rigid(...))`，注释见 782-838 行一带。）

2. **设计本来就承认「neutral 轮」的存在，并打算用「最后一次 ground 求值」覆盖它**：
   `hdl-macros.typort` 的注释原话：

   > 类体在两阶段检查期被求值 ~3 次、create 再 replay 一次，检查期求值时类参数是 neutral ——
   > first-wins 会定格检查轮的 neutral 值；last-wins 让最后一次求值（= create，参数 ground）覆盖。

   这正是 blackbox 注册表选 **last-wins** 的理由。所以「先 neutral 再来一次 ground」是**有意设计**。

3. **`Rigid` 是绝对符号也是有意为之**：`docs/l13-typeclass-instance-nat-param-bug.md` §3 明确写
   「Val 层的 `Rigid` 是绝对级别符号，永不查求值环境 —— 只有 quote→Var(Ix)→eval 才能跨上下文解析」。
   这条保证「参数未知」不会被误当具体值，但代价是**任何逃逸出去的值都永久丢失参数绑定**。

### 5.2 问题出在哪：设计假设被两条通道打破

设计的前提是「neutral 轮的值不会成为最终产物（会被 ground 轮覆盖或丢弃）」。实际有两条泄漏：

| 通道 | 说明 | 现状 |
|---|---|---|
| **(a) 全局** | neutral 轮里 effectful 的 HDL 原语（`registerModuleTree` / `bbRegisterLast` / `WhenStack` …）把值写进全局 | 已被 `4a975f27`（检查期全局写入 rollback）堵住 |
| **(b) 值** | neutral 轮产生的**值**若进了声明表/字典/端口 `Expr`，ground 轮不是重算，而是**复用** ⇒ frozen | **未修**，就是本 bug |

实测证据（§1）：混合端口模块 `groundWidths=2` —— 打印出的 def 是 **ground 轮**的产物（字面宽度的端口是 ground），
但**由 `w` 派生的宽度仍然非 ground**。这说明 **ground 轮里 class 参 `w` 本身还是 neutral**
（或端口 `Expr` 在 neutral 轮已被存下、ground 轮复用）。

两种情况都需要修，而修法不同：

- **(b1) create 轮的类参仍是 rigid**：说明「类参抽象」没有建立（或应用点把声明上下文的 rigid 传了进去）。
  修法 = A-lite：让字典/Self 或 create 的类参在应用点由**使用点实参**代入（与 `2212886c` 同型）。
- **(b2) 端口 `Expr` 是 neutral 轮的存货**：说明 `create` 的 replay 没有真正重算字段值。
  修法 = 让 create 轮真的重算（或让字典字段延迟求值）。

### 5.3 为什么这算「设计缺陷」而不是「实现 bug」

- 设计把「正确性」寄托在**求值次数与顺序**（"最后一轮 ground 覆盖"）上，而不是结构保证
  （"值不可能携带创建期参数"）。这类「靠时序纠偏」的设计一旦某条 replay 路径没走到，就**静默**留错。
- `width_range` 数不出宽度时**返回空串**（而不是报错），把「不知道」伪装成「1 位」——
  `AGENTS.md` 明确禁止这种「差不多对」的降级。守卫是补丁式的最后防线，不是结构保证。
- 正确的结构保证应是二者之一：
  (i) **参数抽象**：跨 def/module 边界的值必须用参数（λ/Π）表达，应用点代入实参；
  (ii) **符号化宽度**：宽度作为「本模块的第 k 个参数」的符号随 `ModuleDef` 走（路线 B）。

### 5.4 决定性实验（区分 b1 / b2，约 30 行插桩）

在 `createInWidth` 等端口工厂被调用的那一层记录 `(阶段, nat_is_ground(w))`：

- 若 **ground 轮**（create）里 `nat_is_ground(w)` 就是 **false** ⇒ **(b1)**，走 A-lite；
- 若 ground 轮里是 **true** 但打印出的 def 仍是 false ⇒ **(b2)**，改 replay / 延迟字段求值。

实现方式二选一：
1. Rust 侧在 `prim_reduce` 的 `createInWidth` 之外无钩子 —— 更简单的是在**预置**加一个诊断原语
   （或临时把 `nat_is_ground(w)` 的结果编进端口名），跑一次 repro 看输出；
2. 或在 `elaboration.rs` 的类体/create 入口用 env-gated 计数器 + 在 `Def` 臂打印「第几次求值」。

结论：**先做这个实验，再决定 A-lite 的具体修点**，不要直接改参数绑定。

## 6. 决定性实验（已做）：端口工厂拿到的宽度是什么

在端口工厂（`newUIntInputNamed` 等 9 个）入口插入一个 identity 诊断原语
`portw_probe`（`Nat -> Nat`，记录 `phase` + `nat_is_ground` + 值形状），跑混合端口 demo：

```text
27 × [portw] phase=runtime ground=false shape=Rigid(Lvl(1), [])
 6 × [portw] phase=runtime ground=false shape=Rigid(Lvl(0), [])
54 × [portw] phase=runtime ground=true  shape=SumCase { … zero/succ 链 … }
```

### 结论（这次是直接证据，不是推断）

1. **求值确实发生在 runtime 相位**（不是声明期自检；自检相位的行一条都没有）。
2. **54 次是 ground**（字面宽度，如 `UInt[8]`）——说明该轮的求值是真的、逐次在跑。
3. **33 次拿到的是 `Rigid`（Lvl(1) / Lvl(0)）** —— 即**由 class 参数派生的宽度在 runtime 轮里仍然是 rigid**。

也就是说：**`mixed.create[8]` 的 β 代换没有把 `8` 送到端口工厂**；class 参在这个应用点绑成了 rigid。
这正是 §5.3 的 (b1)，不是 (b2)（不是中立轮存货，因为 runtime 轮里字面宽度是 ground 的）。

### 由此确定的修点（A-lite）

要查的只有一处：**class-as-trait 字典 / `create` 的 class 参在应用点由谁提供**。
- 若提供者是声明上下文的 rigid（`Rigid(Lvl(k))` 的层级对应某个外层 binder），就把它换成使用点实参；
- 若提供者是 `insert_go` 合成的隐参（例如把 `bn` 错塞进 `w` 槽），修 `insert_go` 的槽位选择。

两层 rigids（Lvl(0) 与 Lvl(1)）同时出现，提示**两个不同 binder**都可能被当成类参：
这与「create 的参数是 `[w, bn]`（或 `[bn, w]` 顺序）+ 字典还有自己的参数」的层级叠加一致，
需要按层对照 `create`/字典的 Π 顺序逐槽核对——这是下一步具体要做的。

### 插桩已全部移除

`portw_probe` 原语、相位 thread-local、9 个工厂的探针、宏里的包裹已 `git checkout HEAD` 全部回退；
结论保留在本文。复现方式：把 `nat_is_ground(w)` + 值形状在端口工厂入口打一行（约 30 行）。

## 7. 槽位核对（第二组测量）

1. **`.create` 的 Π 顺序**（`L13A_PARAM_TRACE` 打印）：

   ```text
   [param] mixed.create : w(impl) bn(impl)
   [param] top.create   : bn(impl)
   ```

   即 `mixed.create : Π(w: Nat, impl) → Π(bn: BindingName, impl) → mixed[w]`；`top` 无参数，只有 `bn`。

2. **调用点确实走全局 def**（不是字典投影）：

   ```text
   [use] global def lookup: mixed.create
   ```

3. **端口工厂在 runtime 相位拿到的是 `Rigid(Lvl(1))`**（见 §6 的 27×）。

4. **纯 Typort 的 class 参数是对的**（无 HDL）：

   ```typort
   class Box[n: Nat] { def val: Nat = n   def twice: Nat = n + n }
   println(Box.create[8].val)     // 8
   println(Box.create[8].twice)   // 16
   ```

   所以缺陷**不是**「class 参数在实例化整体失效」，而是 **HDL module class 这一条**特有的。

### 由这些事实推出的一致解释

`mixed.create` 是**有参且 effectful** 的 def：`elaboration.rs` 的 Def 臂对「有参 def」走
`self.force(self.eval(cxt, &t_tm))`（**声明期就把 λ 求值成闭包并 force**）。若该闭包捕获的
`cxt.env` 里含有 class 参数的 rigid（即 `create` 的体是在**类声明上下文**里被检查的），
那么应用 `create` 到 `8` 时，β 只替换**项里**的绑定变量，而**值层闭包捕获的 rigid** 不会被替换 ——
端口工厂拿到的就是那个 rigid（`Lvl(1)` 恰好是「类参 + bn」链里的内层/外层之一）。

这与 §5.3 的结论一致：**问题在「值层闭包捕获了创建期 rigid」**，而不是项层 β 代换。
纯 Typort 的 `Box` 没有 effectful 体，走的还是同样的 Def 臂，为什么它没问题？
因为 `Box.create` 的体里没有任何**副作用原语**去消费参数——参数只作为普通项被 β 替换；
而 HDL 的端口工厂是**在声明期就被求值执行**的（检查期求值 effectful builtin），
于是它把当时的 rigid **物化进了 `Expr`**（`createInWidth(name, Rigid)`），这个值此后不可能再被替换。

## 8. 下一步（唯一方向）

把「**端口工厂不得在声明期求值**」这条约束落实（或让求值结果 throwaway 到**值**层，而不只是全局）：

- 现状：`check` 会求值 effectful builtin（这是为了算类型必须的），于是端口 `Expr` 被建出来；
  这些 `Expr` 一旦被**写入值**（结构体字段/字典/`ModuleTree` 全局）就冻结。
- 全局那条已被 `4a975f27` 堵住；**值那条**（`ModuleTree` 值的传递、类字段值）还没有。
- 具体做法：让「声明期检查」的求值结果整体 **throwaway**（包括它产生的值），
  即 `check` 期间创建的端口 `Expr` 不得进入任何**持久**结构；运行时 `create` 的求值才是唯一的产出者。

这一步可以直接验证：在 `update` 之前加一个「端口 `Expr` 只允许在 runtime 相位创建」的断言
（env-gated），若在 `selfcheck` 相位触发，就说明来源确定；再决定是在 `create` 的 replay 里重建，
还是禁止检查期求值端口工厂。

## 9. 修好了（2026-12-24）：自检 pass 的快照位置错位

### 决定性测量

1. `designWidthGuard(p.create[8].tree)` 单模块也报 bad，而 `moduleTreeVL(p.create[8].tree)` 打 [7:0]；
2. 文件里只在 `module p` 声明之后直接读 `get_global_default("ModuleRegistry", …)` 就已有 p 的 def 且宽度非 ground（**还没调用任何 create**）；
3. 用 `L13A_NO_SELFCHECK=1` 跳过声明期自检 pass ⇒ registry 干净。

### 根因

`4a975f27` 把 `check_globals_snapshot/restore` 加在了自检 pass 的 `force` 前后：

```rust
let mut v = e.val.clone();
for (...) { v = self.v_app(cxt.decl(), v, pv, *icit); }   // ← 这里就开始求值 create 体（λ 应用）
if let Some(bv) = bn_val { v = self.v_app(cxt.decl(), v, bv, Icit::Impl); }
let globals_before = self.check_globals_snapshot();       // 太晚了
let _ = self.force(cxt.decl(), v);
self.check_globals_restore(globals_before);
```

`v_app` 对 `Val::Lam` 是 `closure_apply`——**立刻求值体**，所以到 `force` 时整段已经跑完，
快照只盖了个空 force。自检 pass 用 fresh rigid 类参跑 `create` 体写进 `ModuleRegistry` 的
`p` def（宽度是 `Rigid`）就留在全局里；`ModuleRegistry` 是 FIRST-WINS，之后真实例化轮
（ground 宽度 8）登记同名 def 反而被丢弃。

### 修法（`src/L13a_hybrid/elaboration.rs`，1 处）

把快照上移到 `v_app` 之前、restore 放到整个 pass 之后：

```rust
if has_module {
    let globals_before = self.check_globals_snapshot();
    ... v_app 应用 ... force ...
    self.check_globals_restore(globals_before);
}
```

这样声明期自检 pass 的全部全局写入（不止 `force` 那一行）都被回滚；`CheckIssues`/`ModuleSigs`
照旧保留（`CHECK_KEEP_GLOBALS`）。

### 验证

- `reg_probe`（声明 p 后直接读 registry）→ 空；`designWidthGuard(p.create[8].tree)` → `GUARD:OK`；
- `designVL(top.create.tree)`：`p` 端口 `input wire [7:0] a` / `output wire [7:0] o`（两模块的场景也对了）；
- 新回归 `tests/l13a_param_width_tests.rs`（2 条）通过；
- `cargo test --lib` 1077 passed / 0 failed / 13 ignored；`cargo test --tests` 全绿（154 套件）。

## 10. 第二处冻结（同日）：`shape::shapes_for` 的观察面求值

§9 修好后 `l13a check` 已经正确，但 **`typort build`（LSP 路径）仍然冻结**。
用 `L13A_LSPCOLLECT=1` 让 check 路径也打开 LSP 采集面，可以复现 ⇒ **触发者是 `lsp_collect`**。

### 决定性证据（registry 写入的 backtrace）

```text
shape::peel                    (shape.rs:66)
shape::shapes_for              (shape.rs:79)
Infer::infer_owned_inner       (elaboration.rs:1205  ← `if self.lsp_collect { shapes_for }`)
Infer::infer_owned_inner       (elaboration.rs:944   ← 合成 module 类的 `create` def)
prelude::run_with_list         (191)
```

`shapes_for` 为了剥 λ 会把 def 的值**应用到层级变量**（`shape::peel` → `closure_apply`），
也就是**真的求值 def 体**。对 `module p[w: Nat]` 的 `create`，这次求值用的是 fresh rigid
类参，模块体里的 HDL 原语就把带 rigid 的 `ModuleDef` 写进 `ModuleRegistry`（FIRST-WINS，
真实例化轮的 ground def 被丢弃）⇒ 端口 1 位。

`lsp_collect` 只在 IDE/build 路径打开，所以 `l13a check` 一直是对的、`typort build` 一直错。

### 修法（`elaboration.rs`，1 处）

形状只是**显示用元数据**：求值期间的全局写入必须丢弃 —— 与检查同一纪律：

```rust
if self.lsp_collect {
    let globals_before = self.check_globals_snapshot();
    let shapes = super::shape::shapes_for(self, cxt.decl(), vtyp.clone(), vt.clone());
    self.check_globals_restore(globals_before);
    …
}
```

### 验证

- `TYPORT_LSP_ENGINE=l13a typort build`（参数化 adder 工程）：**exit 0**，
  `myAdder` 端口 `input wire [7:0] a` / `output wire [7:0] o`；
- 回归 `tests/l13a_param_width_tests.rs` 新增第 3 条走 **emit 管线**（`emit::emit_verilog`），
  专门钉住 lsp_collect 路径；3 条全绿；
- `cargo test --lib` / `cargo test --tests` 全绿。

## 11. 同名模块被不同宽度实例化：从「已知限制」变成**显式拒绝**（2026-12-26）

### 修前（实测，HEAD `4104d532`）

同一设计里 `m.create[8]` 与 `m.create[16]` 并存：

```typort
module m[w: Nat] { input a = UInt[w]   output y = UInt[w]   y := a }
module topTwo { … let u8 = m.create[8] … let u16 = m.create[16] … }
```

`typort build`（`TYPORT_LSP_ENGINE=l13a`）实测：

- `exit=0`，`stderr` 空（**没有诊断**；`typort check` 只有 HDL042 **告警**，不阻止出码）；
- 照常写出 `topTwo.v`：

```verilog
m u8 (.a(a8), .y(y8));
m u16 (.a(a16), .y(y16));      // 16 位网接到 8 位端口 → 静默截断
…
module m ( input wire [7:0] a, output wire [7:0] y );   // 只有一份 8 位定义
```

**根因**：设计记录按模块名 FIRST-WINS 去重（`ModuleRegistry`），`ModuleDef` 不带参数签名；
两个实例化都是 ground 宽度，冻结类守卫（§9/§10）看不见。这是设计记录模型的既有极限，
不是宽度冻结修复引入的。

### 修后：出码前显式拒绝（本任务）

- 记录点在 `registerModuleTree`（`prelude/hdl/hdl-core.typort`）——**每个完成的模块树在
  registry 去重之前**都会经过的漏斗，所以两个实例化都看得见；
- 新全局 `ModuleWidthSigs` 与 HDL042 的 `ModuleSigs` **分开**：后者是检查器通道（只在 ground
  轮记**端口**、只报**告警**、为了跨轮历史而刻意保留），本机制要的是出码守卫的**拒绝**，
  并且覆盖端口/寄存器/内存的声明宽度；
- 签名纪律（三条缺一不可）：
  - **只记 ground 轮**：任一宽度非 ground 的轮（声明期 Phase-A 用 Rigid 类参复现模块体，
    以及被 `check_globals_snapshot/restore` 回滚的整条检查期写入）不记录，
    避免「半签名」把合法的单宽度设计误判成冲突；
  - **顺序/重复不敏感比较**（`widthKeysEqual` 互含）：同一参数化的重复求值
    （守卫与 `designVL` 各触发一次 create）保持静默（幂等）；
  - **不随设计打印重置**：`designVL`/`moduleTreeVL` 会清 `ModuleRegistry`，
    但本记录必须在守卫（先于打印器运行）读取时仍然完整，故不参与那次重置。
- `designWidthGuard` 把该冲突折进同一行返回值：非 `"OK"` 即 `emit` 拒绝写文件
  （`src/emit.rs` 未改动）。

### 修后实测（同一个 two-width 工程）

```text
$ typort build
Error: Elaboration(["refusing to emit Verilog: module m is instantiated at different widths:
[7:0 a, 7:0 y] vs [15:0 a, 15:0 y]"])
exit=1
```

`target_typort/` 目录为空：`.v` / `.manifest.json` / `.f` **一个都没写**。
回归测试：`tests/l13a_build_engine_tests.rs`
（`l13a_emit_refuses_two_width_instantiations_of_one_module_name`、
`l13a_build_refuses_two_width_instantiations_and_writes_nothing`）。

### 单宽度设计不受影响（回归口径）

- 参数化 adder（`myAdder[8]` 单一实例化）`typort build` 输出**逐字节不变**（285 字节，
  SHA256 与修前一致）；`tests/l13a_build_engine_tests.rs` 把这段文本钉死；
- `examples/hdl/*.typort` 共 28 个文件的 `typort emit` 输出全部与修前基线 **SHA256 相同**
  （唯一非零退出的是修前就已失败的 `21-crossclock`：宽度冻结类，与本机制无关）；
- 混合宽度模块（`mixed[w]` 同时含 `UInt[w]` 与 `UInt[8]`）单次实例化正常工作——钉住
  `check_globals_snapshot/restore` 确实丢弃了声明期半签名写入（否则会被误判冲突）；
- 同名同宽度两次实例化（`m.create[8]` × 2）静默通过（幂等性）。

### 仍然存在（明确不在本机制内的边界）

- 同名不同**参数**但**宽度签名完全相同**（例如参数只影响常量值/非宽度结构）仍会静默复用
  第一份定义 —— 本签名只覆盖**宽度**。要根治需 Verilog 参数化模块（本文的路线 B），
  届时实例侧参数也要记录（§4 的 B-i）。
- 同名不同**时钟域**（端口宽度相同）目前仍只由 HDL042 告警、不由出码守卫拒绝；本机制
  只覆盖宽度签名（按 task 的范围）。若需要，可在 ModuleWidthSigs 的 key 里加 cd 维度。
- HDL042 仍是告警通道（`typort check` 可见「第二次注册签名不同」）；出码路径由本守卫拒绝。

### 出码守卫的边界（现状，2026-12-26 更新）

- `designWidthGuard` 拒绝：端口/寄存器/内存宽度**不是 ground Nat**（冻结类，与 HDL004 同类）。
- `designWidthGuard` 拒绝：同一模块名被**不同 ground 宽度**实例化（本节的去重类）。
- 不拒绝：同名不同参数但宽度签名相同（见上）。
- 后续根治路线仍是路线 B（`module m #(parameter W = 8)`），本拒绝是它落地前的诚实边界。
