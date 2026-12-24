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

**结论（重要）**：

1. 被打印的 def **不是**「声明期中立树的残留」——如果是，`UInt[8]` 的两个端口也会是非 ground；
   实际上它们是 **ground**，所以这个 def 来自**实例化轮**。
2. 唯独**由参数 `w` 派生的宽度**是非 ground。也就是说：
   **实例化时 class 参数 `w` 本身没有被绑定成 `Nat(8)`，而是绑定成了声明期的 rigid。**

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
