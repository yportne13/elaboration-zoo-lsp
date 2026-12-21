# HDL printer 吃 CombCore：设计与可行性

> **task-9** · 2026-12-22 · 只写文档；原型探针在 `target/printer-core-probe/`（`target/` 不入库，不碰产品代码）。
>
> 基线 master `7ba2b7a9`。写作时工作树里有并行 task-5（printfix）对 `hdl-core.typort` 的 `cirVL` 局部修补
> （`eSIntLit` 带宽度有符号字面量、`eUCmp`/`eShr` 的 `$unsigned`）。本稿缺陷清单以**基线**为准，并在相应处注明
> 哪几条可能已被 task-5 修掉。行号以基线为准；`hdl-core.typort` 正被别人改，**符号名才是锚**。

## 0. 结论摘要

1. **打印今天完全不读 CombCore。** `ModuleDef` 同时带着 `expr : Vec[Expr]`（打印读它）和 `core : CoreCtl`
   （`lowerCombCore` 才变成 `CombCore`，证明读它）。两者由同一个 builder 各自记录，没有一致性检查。
   `TExpr` 只以 `Expr.tcore(CoreBox)` 的形式当打印树的一个叶子；`cirVL` 把叶子拼成字符串。
2. **当前不是保持语义的 printer。** 最硬的例子是宽度上下文：`eResize(a,w2)` 的 `cirVL` 直接打 `cirVL a`，
   但 Verilog 的表达式位宽是**上下文决定**的。实测探针：`eResize(eUBin[4](ubAdd,15,1),8)` 的 `cirEval` 是 0，
   `cirVL` 是 `(15 + 1)`；作为 8 位 `assign` 的 RHS，Verilog 算 16。端到端源码
   `y := (a + b).resize[8]` 打印成 `assign y = (a + b);`（a,b:UInt[4], y:UInt[8]）。
   `eSIntLit(4,1001)` 打印 `9`（`$signed(9)` 是 +9 不是 −7）也是同类；后一条正由 task-5 修，
   **不改变**宽度上下文这一条。
3. **提议的边界**：新 printer 的输入只有 `CombCore`。**先把 core 翻成一个带类型的“被发射 Verilog 表达式”
   AST `VExpr(t)`**（长着 Verilog 形状、宽度/signedness 由 `t` 定），`render` 才出字符串。
   `emit : TExpr t -> VExpr t`，`veval : VExpr t -> ... -> HVal t` 是它的 Verilog 子集语义。
4. **最关键的设计决定：ANF（每个非原子节点一条与其类型同宽的 wire）**。Verilog 的算术/位运算位宽是
   context-determined；只有把节点绑到“与类型同宽”的 wire 上（`assign t0 = ...;`），该节点才在宽度恰为
   它的上下文里求值，于是“按构造子一条规则”的语义引理才成立。内联打印在一般情形下不可组合（§1.5 反例）。
   两个选择：ANF 化（推荐），或 SystemVerilog size cast `w'(e)`（退出 Verilog-2001 子集）。
5. **组合 `when` 不需要新形式。** typed-core builder 已用 `coreFoldBranches` 把 when 链合成为嵌套 `eMux`
   （用原始分支条件，不需布尔完备性证明）；`CombCore` 里没有 `when` 语句节点。新 printer 只需打
   `eMux → c ? a : b`。**时序的 when/reg/clock/reset 是 S5 的另一个核心（SeqCore）与另一个定理（step/trace）**，
   不塞进 CombCore。
6. **定理分三层**：表达式层（每个构造子 `L-c` 引理），模块层（DAG 的 assign 语义 = `coreEvalQuery` 的 denot），
   层次层（对实例 DAG 归纳，`eInstOut` ↔ 子核输出）。字面上的 `String` 语义是最后一层，需单独的
   “render/parse 到 VExpr” 引理或公设；之前的全部结论只谈 `VExpr`。
7. **最小第一步**：在 Typort 里为一个小算子子集（建议 `eMux` + Bool 算子 + `eUBin` + `eResize` + `eSIntCmp`）
   定义 `VExpr/emit/veval`，证 `L-eUBin-ubAdd`、`L-eResize` 等引理（L13a，`examples/` 新文件）。
   与此并行可做便宜的 printer-independent 穷举 “explain”：小宽度枚举输入，
   `bitsEq (veval (emit e)) (cirEval e) = true`。

---

## 1. 现状盘点

### 1.1 一处 builder，两条独立记录

```
createSignalExpr(e)                         -- hdl-core.typort:2639（基线）
   ├─ coreRecord(e)                          -- :2640（先调）
   │     → CoreCtl { supported, sigs, cur, frames, insts }
   │     → lowerCombCore(md) : Option CombCore     （hdl-core-sem:455）
   │        ← 语义/证明的“真相源”，但只在支持的组合子集里 Some
   └─ 老的 addWhenContext / addExprToModuleHelper
         → ModuleDef.expr : Vec[Expr]                  ← 打印现在的“真相源”（永远有）
```

- **builder 钩子**：`coreRecord(e)` 在 `createSignalExpr` 入口第一件事（`hdl-core.typort:2639-2641`）；
  `coreRecordStmt`（:2344）只把认得的 shape 记进 `CoreCtl`，某处不认得就把 `supported := false`（粘性）。
  `when` 的四个钩子（`whenBegin/whenElseBegin/whenOtherwiseBegin/whenEnd`，:2530-2570）除了旧 Stack 外
  还调 `coreWhenBegin/...Hook`（:2455-2458）。
- `ModuleDef`（:2146）=`{ name, cd, expr_num, expr : Vec[Expr], core : CoreCtl }`。
  `CoreCtl`（:1179）=`{ supported, sigs, cur, frames, insts }`：`cur` 是“当前路径的 wire→TExpr” map
  （`CoreBind`），`frames` 是 when 链栈，`insts` 存子 `CombCore` 快照与 `CoreConn`。
- `lowerCombCore (md : ModuleDef) : Option CombCore`（hdl-core-sem:455）只在 `supported=true`、frame 闭合、
  instance 数匹配时，经 `lowerValidatedCore` 做 sigs/defs/类型/引用/实例/无环校验后给 `CombCore`；
  `lowerTopTree`（:466）读树头。**不成功就是 None，不猜。**
- 两条记录**没有相互检查**：`lowerCombCore` 不看 `md.expr` 打印成什么；`moduleDefVL*` 不看 `md.core`。
  同一 module 可以 `Some core` 可证，却打印成语义不同的文本（§1.5）。
- `CombCore`（:1150）字段：`name`、`sigs : List[CoreSig]`（name / ty / dir；**没有 SigId**，名字即身份）、
  `defs : List[CoreDef]`（target / ty / rhs）、`insts : List[Tuple3[String, CombCore, List[CoreConn]]]`
  （实例名、子 core 快照、输入连接）。defs 的 target 是 **name**；**没有拓扑序**（次序 = `coreDefsOfMap cur` 的次序）。
- `sigs` 用 `HType`（`hBool | hBits w | hUInt w | hSInt w`）；builder 目前把无符号宽度声明记成 raw
  `hBits w`，`hUInt` 整条通道还在“休眠”（只有 `eUIntLit` / `eMux` / `eEq` 等泛型节点会以 hUInt 被索引）。

### 1.2 打印 pipeline（今天）

入口在 `src/prelude/hdl/hdl-verilog.typort`：

```
moduleTreeVL : ModuleTree -> String          (:2171)  —— 打印 headModuleDef 的一个 module
allModulesVL : ModuleTree -> String          (:2158)  —— tree 里所有 ModuleDef
designVL : ModuleTree -> String              (:2238)  —— 从 ModuleRegistry 取传递实例闭包（自包含）
moduleDefVL : ModuleDef -> String            (:2142)  —— blackbox 分派（bbIsBlackBox → blackboxDefVL / plain）
moduleDefVLPlain : ModuleDef -> String       (:2005)  —— 真正的 emitter

moduleDefVLPlain 按这个顺序拼字符串（:2006-2134）：
  whenSigs = collectWhenDrivenSigs md.expr ; port_names = collectPortNames md.expr
  portsVL ; wiresVL ; regsVL ; memsVL ; assignsVL ; clockedVL ; assertsVL ; alwaysVL ;
  collectInstanceLinesTree ; 最后 header + body + "endmodule"
每个 section 都是对 md.expr : Vec[Expr] 的扫描（collect* 系列 filter），再交给：
  exprVL : Expr -> String          (:306)   表达式 / 语句 / 声明的一个大 match
  exprVL_proc : Expr -> String     (:169)   always 体内 / 过程形态（赋值 =；when 是 if/else）
  emitCondStr : Expr -> String     (:279)   if 条件（叫 exprVL 去一层冗余括号）
  + sizedLitStr(:102), catLitStr(:91), verilogBinOp(:53), arithShiftLhsStr(:78) 等小 helper
```

调用图是**字符串式**的：每个 section 自己决定过滤/顺序/重复，各自 `exprVL` 得到一段 String 再拼接；
没有中间的 statement/expression AST，也没有“谁应该先算”的结构。

**打印面与 legacy `Expr` 的覆盖**（静态探针 §6.1）：`Expr` 有 **50** 个构造子，`exprVL` 与 `exprVL_proc`
的顶层 match **50/50** 全覆盖。50 个分族：26 个声明（`create*` / `create*Width` / `createSInt*` /
`createReg*` / `createOutReg*` / …）、`literal`/`sizedLiteral`、`unary`/`binary`/`mux`/`bitsel`/`partsel`/
`memRead`、`assign`/`regAssign`/`regAssignCd`/`when`/`switch`/`block`/`nop`/`memWrite`、
`instance`/`instanceWithPorts`/`subSignal`、`createMem`、`assertExpr`/`assertExprCd`、
`tcore`、`bbMarkerExpr`。

**typed core 在打印里的唯一入口**：`Expr.tcore(box: CoreBox)`。在 `hdl-verilog` 里只有三处消费者：

```
exprVL      : case tcore(box) => coreBoxVL box                     (:335)
exprVL_proc : case tcore(box) => coreBoxVL box                     (:198)
emitCondStr : case tcore(box) => coreBoxAt[hBool] box → cirCondVL  (:285-288)
              （非 Bool 就 coreBoxVL box）
```

`coreBoxVL(box) = cirVL box.expr`（hdl-core:1103），所以“core 的打印器”其实是 `hdl-core.typort` 里的
`cirVL`（:799）/`cirCondVL`（:854），不是 hdl-verilog 的函数。`TExpr` 有 **40** 个构造子；
`cirVL` 与 `cirEval` 各有 **40/40** 顶层 arm（§6.1）。`cirVL` 现在是 **inline 递归字符串拼接**，
`cirCondVL` 只对 6 种 Bool 顶层形态去一层括号。`tcore` 另外还被非打印面消费：`coreBoxKey`/`coreBoxReads`
（`hdl-check` 2 处、`hdl-check-graph` 2 处），以及 builder 的 `toCore*` 转换。

**加载序的硬约束**：`PRELUDE_HDL`（`src/L13_namespace/mod.rs:5003-5030`）里 `hdl-verilog` 是倒数第二个，
`hdl-core-sem` 是最后一个（`CombCore`/`lowerCombCore`/`coreEvalQuery` 都在后者）。所以
“吃 CombCore 的新 printer”**不能**直接加进 `hdl-verilog.typort`（它看不见 CombCore），要放在
`hdl-core-sem` 之后的新 prelude 文件（或 core-sem 末尾），并同时进 `PRELUDE_HDL`（两引擎共用这份表）。

### 1.3 哪些部分还是 legacy

`CombCore` 只覆盖**组合子集**：Bool/Bits/SInt 表达式、`when`（折成 eMux）、层次（`insts`/`eInstOut`）与
部分 UInt/SInt 算子。`ModuleDef.expr` 里以下东西**没有** typed core 对应，全部还是 legacy：

- **声明与类型**：26 个声明构造子（`create` … `createSIntOutRegWidthInit`，不含 `createMem`）；包括 reg / out-reg / 带 init / 带 ClockDomain 的。
- **时序**：`createReg*`、`regAssign`/`regAssignCd`、clocked `always`、reset、多时钟域、内存的写；S5 未做。
- **语句/控制流**：`when`/`switch` 的 statement 形态只在 legacy 打印里存在（core 里已被 `when` 钩子折成 eMux；switchMux 例见 typed-core 设计 §16.2）；`block` / `memWrite` 与 `when` 内做连接是 core-unsupported。
- **存储/断言/黑盒**：`createMem`/`memRead`/`memWrite`、`assertExpr*`、`bbMarkerExpr`、`instanceWithPorts`
  的 opaque port 字符串、`inout`、`Bundle`/`Stream`/`Vec` 聚合（surface 展开后的除外）。
- **打印基础设施**：when-driven-sigs 分类（`collectWhenDrivenSigs`）、`output reg` 判定、
  clock domain 端口合成（`extraCdPortsVL` 等）、`designVL` 的 `ModuleRegistry` 走查、blackbox stub；
  以及 `moduleJsonFull`/`designManifestVL` 的 JSON manifest（另一个消费者，不属语义 printer）。

**core 支持面与证明面是同一套 `lowerCombCore` 的 gate**：behaviour proof 只对 `Some` 的 module 存在。
“凡是能证 = 能打印成同一个 core”，这是本设计要接上的缺口。

### 1.4 现在实际发射的 Verilog 形态清单

| 族 | 打印形态（例） | 产生者 | 进入新 printer 的可能性 |
|---|---|---|---|
| 常量 | `nat_to_dec v`（无宽十进制）；`sizedLiteral` → `w'dv`；`1'b0/1'b1` | `literal`/`sizedLiteral`/`catLitStr`/`sizedLitStr` | 部分（e*Lit 现在一律十进制，§1.5） |
| 一元/二元 | `op + e`；`(lhs op rhs)`；`>>>` 左操作数 `$signed(...)`；`##` → `{lhs, rhs}` | `unary`/`binary`（exprVL/proc） | 已迁算子走 eNot/eAnd/…；未迁仍是 legacy |
| mux | `(c ? a : b)` | `mux` | eMux |
| 位选/切片 | `e[idx]` / `e[hi:lo]` | `bitsel`/`partsel` | eBitSel/eSlice |
| 系统函数 | `$signed(...)`、`$unsigned(...)` | `cirVL` 的 SInt/无符号 arm | 新 printer 自己发 |
| 移位 | `(a << n)`、`(a >> n)`、`($signed(a) >>> n)`、变量移位 | `binary` 或 typed | eShl/eShr/… |
| 端口/声明 | `input wire [w-1:0] x,`、`output reg ...`、`reg signed [w-1:0] ...`、`wire ...` | `portsVL`/`wiresVL`/`regsVL` | 新 printer 从 `CoreSig` 生成（legacy 从 Expr 声明） |
| 连续赋值 | `assign y = <expr>;` | `assignsVL` | `CoreDef` → assign |
| when | `if (cond) begin ... end else if ...` | `when` 节点 | core 里是 eMux（无 when） |
| switch | `case (...) ... endcase` | `switch` 节点 | core 里经 when/eEq 折成 eMux（§16.2） |
| 时序 | `always @(posedge clk) ... <= ...` | `clockedVL` | S5 |
| 实例 | `Child inst (.a(x), ...);` | `collectInstHelp` | `insts` + `CoreConn` |
| 子信号 | `inst_port`（flat 名） | `subSignal` / `cirVL(eInstOut)` | eInstOut（但要连 output 端口） |
| 内存 | `reg [w-1:0] mem [0:n-1]; mem[a]`；`if(enable) mem[a] <= d;` | `memsVL`/`memRead`/`memWrite` | 无 |
| 断言 | `if (!cond) $display("TYPORT_ASSERT_...");` | `assertExpr*` | 无 |
| blackbox | 门控空 stub + `ifdef` 参数 marker | `bbMarkerExpr`/`blackboxDefVL` | 无 |
| manifest | JSON | `moduleJsonFull`/`designManifestVL` | 另一消费者，不进定理 |

### 1.5 双 IR 已经产生的具体不一致（打印机不保持语义的实证）

基线探针在 `target/printer-core-probe/`（源与输出见 §6）。以下 `cirVL` 输出用基线 `7ba2b7a9`；
task-5 之后第 2、3 条可能已修，**第 1 条仍是结构性反例**。

1. **`eResize` 丢掉宽度（最硬）**
   - `cirVL wrapped = "(15 + 1)"`，而 `cirEval wrapped = 0`：
     `wrapped : TExpr (hBits 8) = eResize(eUBin[4](ubAdd, eBitsLit(4,15), eBitsLit(4,1)), 8)`。
   - 端到端：`module wrapCtx { input a = UInt[4]; input b = UInt[4]; output y = UInt[8]; y := (a + b).resize[8] }`
     打印成 `assign y = (a + b);`。a=15,b=1 时，core 语义是 `resizeUBits (bitsAdd 15 1) 8 = 0`；
     Verilog 的 8 位 context 把两个操作数零扩到 8 后再加 → 16。
   - 同类：任何宽度比外层小的中间表达式（eResize 后、拼接内、比较操作数…）都会被 context 加宽。
   - 根因：`cirVL` 的注释写着 "self-determined"，但对 `eResize` 只打子串（:828，基线），
     而 Verilog 的位宽规则是 context-determined（§3.1）。
2. **`eSIntLit` 打成无宽十进制**：`eSIntLit(4,1001)` → `9`；`$signed(9)` 是 32-bit 的 +9，不是 4-bit 的 −7。
   影响 `eSIntCmp`（以及 div/rem）的 literal。**task-5 在修**（改成 `4'sd9` 带宽度形式）。
3. **`eUCmp` / `eShr` 的 signedness 漏口**：`s.asUInt` 是 `eSIntToBits(s)`，`cirVL` 透传成 signed wire 名；
   于是 `eUCmp(ucLt, …)` 打成 `(s < t)` 按 signed 比较；`a >> n` 的表达式 signedness 会传给上层。
   **task-5 在修**（两侧 `$unsigned`）。
4. **`eConcat` 里的未定宽十进制**：`{15, a}` 在 IEEE 1364 的 concatenation 里不合法（unsized constant 禁止）。
   `cirVL` 的 e*Lit 全用 `nat_to_dec`；eConcat 只对 `eWord1(eBool)` 特判 `1'b0/1'b1`。
5. **`eInstOut` 的两种语义 / 两种名字**：
   - `cirEval` 的 `eInstOut` = `env t (inst + "_" + port)`（**平坦名**，hdl-core:778）；
     `coreEvalQuery` 的 `eInstOut` = 走 `coreInstFind` → 子核求值（**层次语义**，hdl-core-sem:616-619）。
     两者不是同一个函数；`Satisfies`/`Verified` 用后者。
   - 打印侧 `eInstOut` → `inst_port`（cirVL:848），而 legacy `collectInstHelp` 只从
     `assign(subSignal(...), ...)` / 反方向的 assignment 收集 `.port(...)` 连接（hdl-verilog:1886+）。
     typed 算子里的 `eInstOut` 不会生成连接，也不声明 `inst_port` wire。
     `docs/hdl-compose-design.md` §6.4 记了 `composeOp` 的 HDL001（`u_y` 未驱动）/
     HDL022（`u.y` 实例端口未连接）。这是“双 IR 漂移”的现成证据。
6. `cirVL` 的 eUCmp/eShr/eEq 的括号/符号只是个别形态；**没有一个“这个节点在 w-bit context 里就等价于
   cirEval”的成文不变量**，也没有测试把打印结果与 `cirEval` 对拍（golden 只钉旧文本）。

---

## 2. 候选设计：让 printer 只吃 CombCore

### 2.1 边界、开关、诚实回退

- 新的入口（建议**新增**，先不替换旧 API）：`lowerCombCore : ModuleDef -> Option CombCore` 就是现成的 gate。
  `Some c` 的 module 才允许走新 printer（并声称保持性）；`None` 的 module 继续 legacy 打印，并带显式的
  “unverified / unsupported” 诊断，**绝不在失败时静默走老路还声称已证**。
- 输入是闭包的 `CombCore`：有 `sigs`/`defs`/`insts`（子 core 快照）。新 printer 不读 `ModuleDef.expr`、
  不读 `ModuleRegistry`、不读全局状态。`ModuleTree` 只作为“拿到 head ModuleDef 并 lower”的外壳。
- 原有的 `Expr.tcore` 打印路径只作为过渡留下；等新 printer 的 gate 绿了再退役。
- **不在**新 theorem 里的：`reg`/clock/reset（S5）、mem、assert、blackbox、inout、Bundle/Vec 聚合。
  另有一个 `Printable` predicate 包住“core 合法但文字不可表示”的情况（§2.4、§5）。

**候选路线对比**（为什么不只是修 `cirVL` 几个洞）：

| 方案 | 做法 | 结论 |
|---|---|---|
| A 继续 inline `cirVL` | 字符串递归，遇到 eResize 补个括号 | **不成立**：context 宽度会从任何外层传进来（§1.5.1）；只能退化成逐节点临时 wire |
| B 用 SystemVerilog size cast `w'(e)` 包每个节点 | 强制 self-determined | 退出 Verilog-2001 子集；语义规则本身仍要证（而且 Typort 的目标 Verilog 是否要吃 SV 另说） |
| C **ANF wire-per-node + 类型化 `VExpr`** | 每个非原子节点一条 w 宽 wire；语义按构造子 | **推荐**：证明边界清楚，文本也不难读；多出的 wire 是代价 |
| D 把 core 直接 bit-blast 成门级网表 | 只用 2 输入门 | 宽度/符号问题消失，但失去字级可读性，证明也大；可作为 future 的 soundness 备选 |
| E 只用仿真差分（Verilator）| 不证 | 经验验证，不能声称“保持性定理”；只能当信任基测试 |

### 2.2 中间层：`VExpr`（带类型的 Verilog 子集语法），不是 String

```
emitE  : (t : HType) -> TExpr t -> Option (VExpr t)     -- None = Printable 失败
render : VExpr t -> String
veval  : VExpr t -> (name -> ...) -> HVal t              -- 语义（§3.1 给带 context 的版本）
```

`VExpr(t)` 是与 `TExpr` 同索引的 GADT（写法和 `cirEval` 的 match 细化一样可写）：
构造子就是 §2.3 表里承诺的那些（`vBool`, `vBitsLit`, `vVar`, `vNot`, `vAnd`, …, `vUBin`, `vUCmp`,
`vSel`, `vSlice`, `vConcat`, `vResize`, `vShl…`, `vMux`, `vInstOut`, `vSigned`, `vUnsigned` …）。
它**不是** `TExpr` 的一一改名：VExpr 只装 printer 愿意承诺的形状；`emitE` 对不承诺的节点返回 `None`，
不静默产字符串。`PrintableE e := isSome (emitE e)`，定理带这个前提。

#### 2.2.1 A-normal form：关键不变量

`emitE` 的**输出是 `VExpr`**；真正保证语义的是发射器的 **sealing（wire-per-node）归一**：

```
对每个非原子节点 n : TExpr t（t 宽 w = |t|），分配 fresh wire  t_i : wire [w-1:0] t_i;
    assign t_i = <emitE n>;        -- 此 RHS 的 context 就是 w（LHS 的宽度）
父节点只把 t_i 当 atom（wire 名）来用；不内联 n 的表达式树。
```

为什么必须：IEEE 1364 的表达式位宽先**自底向上**算 size（算术/位运算 = 操作数 max；比较/逻辑 = 1；
移位 = 左操作数宽；拼接 = 和；`?` = 两分支 max），再把 **context size** 往下传（context-determined
操作数）。`assign y[w2] = E[w]` 的 context 是 w2，会把里面的 `a + b`（w 位）**在加法之前**扩成 w2 位。
**把节点绑到宽为 w 的 wire 上后，它的上下文就是 w**；操作数全是 wire/sized literal（atom），
不会受外层上下文影响。于是每条构造子规则只需谈“操作数已是 atom、context 就是结果宽度”的情形。

一个被绑到 wire 的节点还可能是“自决定”形态（concat、slice、bit-select、比较、`$signed` 的实参…）：
这些本来就不吃 context。ANF 把剩下所有 context-determined 的节点都保护起来了。

**例**：§1.5.1 的 `wrapCtx` 的 core（`a,b:hBits4`，`y:hBits8`，`y = eResize(eUBin[4](ubAdd,a,b),8)`）
在新 printer 下是：

```verilog
module wrapCtx (
  input  wire [3:0] a,
  input  wire [3:0] b,
  output wire [7:0] y
);
  wire [3:0] t0;
  assign t0 = a + b;              // 4-bit context → 4 位回绕（bitsAdd）
  assign y  = {4'b0000, t0};       // eResize 的显式零扩（concat 自决定，8 位）
endmodule
```

`eResize` 的打印规则**不是透传**，要在 `VExpr` 里显式造：`w2>w: {{k{1'b0}}, a}`；`w2<w: a[w2-1:0]`；
（`hSInt` 时用符号位重复 / `$signed` 包；§2.3）。

#### 2.2.2 signedness 纪律

- **所有 wire 声明为 unsigned**（`wire [w-1:0]`，SInt 也不写 `signed`）；signedness 只在算子里显式造。
- 对类型 `t` 的 atom：`S(x) ≡ $signed(x)` 当 `t=hSInt`；unsigned（`hBits`/`hUInt`）wire 本来就是 unsigned。
  需要 signed/unsigned 解释的算子操作数上包。例：`eSIntCmp` → `(S a < S b)`；`eUCmp` → `(U a < U b)`；
  `eSIntShr` → `(S a >>> n)`；`eSIntToBits` → `$unsigned(a)`；`eBitsToSInt` → `$signed(a)`。
- 经典规则：任一操作数 unsigned ⇒ 整式 unsigned。所以**带符号的算子两边都要 `$signed`**；
  无符号算子两边都要 unsigned（否则 `eSIntToBits(s)` 裸着会漏 signedness）。
- part-select / bit-select / concat / 比较结果在 Verilog 里总是 unsigned；`$signed(...)`/`$unsigned(...)`
  只改 signedness、**不改宽度**，且它们的实参是 self-determined。
- 证明里对应不变量：`sign (emit e) = kind t`（hBits/hUInt → unsigned，hSInt → signed）。
- 声明 signed wire 是另一条等价路线（在无符号用点补 `$unsigned`）；选前者，因为 signedness 只有一个
  来源（算子上的 cast），不用记全局声明表。

**literal**：统一成 **sized**：`w'b<msb..lsb>`（从 LSB-first 的 `bits` 反转拼），SInt 需要时包
`$signed(...)`。不用无宽十进制（IEEE：无宽整数至少 32 位；且不能进 concatenation）。`eBool` → `1'b0/1'b1`。
`Printable` 要求宽度 ≥ 1：0 宽 vector 在 Verilog 里没有表示。

#### 2.2.3 端口、命名、层次

- `CoreSig` 只有 `name: String`（**没有 SigId**）。所以定理要带一个 **renaming map**
  `ρ : String → String`：在 sig 名上单射、合法标识符、避开所有临时名/关键字/实例名。ANF 的临时名用
  确定性后缀（`t0`, `t1`, …），避开 `ρ(sigs)` 与 inst/端口名。证明先证 α-renaming 不变性：
  `denot (ρ·M) (ρ·env) = denot M env`。
- 端口：`input wire [w-1:0] name`、`output wire [w-1:0] name`；Bool 是标量 wire；`hSInt` 同样声明 unsigned
  （signedness 由算子处 cast 给）；`dInternal` → `wire [w-1:0] name;`。
  旧 printer 按 when 驱动把 output 声明成 `output reg` 或加 clock；**新 comb printer 没有 when**，
  恒为 `wire` + `assign`，不需要 when-driven 分类。
- `defs`：`assign target = <emit>;`（内部 wire 也 `assign`）。可按 defs 列表顺序写（连续赋值语义无序）；
  也可先做确定性拓扑排序（只为可读性）。每个非输入恰好一条 def 是 `coreSigsWellFormed` 的保证。
- 模块名：顶层用 `M.name`；子模块**按实例路径命名**（`<top>__<inst>__<…>`）而不是按子 `CombCore.name`
  去重——名字不是身份，重名会撞，而且结构去重还要 `CombCore` 的结构相等判定（没有）。按路径每个实例
  打一份 module：文本变多，但定理不受影响；以后可加经证明的 dedup pass。
- **实例 / `eInstOut`**（不是 first slice）：
  - `insts` 的 entry = `(instName, childCore, conns)`。对每个 entry 打一个子 module 定义，
    在父 module 里 `ChildInst childInst (.inPort(e_i), ..., .outPort(t_ij));`。
  - validated core 里子 core 的每个 `dIn` 有且只有一条 `CoreConn`（`coreSigConnOK`），其 `CoreBox`
    的 ty 与端口 ty 相等（`coreConnValueOK`）。**connection 的值是 `CoreBox`，要用 `emitE` 在
    它自己的类型上转出来**。
  - 子输出：给每个子 `dOut` 建一个 fresh wire（如 `instName_port`），连到子实例的 output 端口；
    `eInstOut inst port` 就打这个 wire（flat 名，与旧 `subSignal` 的命名约定对齐）。
    必须**连全部**子输出（缺端口的 Verilog 输出行为不定），不能只连被读的那些。
  - 定理：`eInstOut` 的值 = `coreInstOut parent env inst port`；由子 module 的保持性定理（归纳假设）
    + connection 表达式求值 = `coreInstEnvWith`。`coreAcyclicC` 已把通过实例的环折进 pending 集
    （`corePendingOf` 用 `coreInstNamesReads`），实例依赖是良基的。
  - **校验缺口**：`coreInstEntriesOK` 只查 `coreChildBasicOK`（子 sigs/defs wellformed+typed）与 conn
    合法性，**不递归**查子的 refs/无环（`docs/hdl-typed-core-design.md` §23.5 已记）。定理前提应是
    递归的 `ValidCore`（printer 入口可自己做有 fuel 的递归校验），不能假定 `lowerCombCore` 已给全。

### 2.3 每个 TExpr 构造子的打印规则（目标）

记号：`a,b` 是 t 型 atom（ANF 后是 wire 名或 sized literal，可按类型包 `S()`/`U()`）；
`w` 是位宽；`w'c` 是 w 位常量；`⟨e⟩` 的语义就是 §3 的 `vden e |t|`。
所有规则都在“结果 wire 的 context = 结果类型宽度”里发生（ANF）。`S(x)`/`U(x)` 见 §2.2.2。

#### 2.3.1 全部构造子（分组）

| 构造子 | 输出（VExpr 形状） | 语义（引理/语义表） |
|---|---|---|
| `eBool b` | `1'b1` / `1'b0` | `b` |
| `eBitsLit w bits` | `w'b<msb..lsb>` | `bits`（LSB-first 存，打印反序） |
| `eUIntLit w bits` | 同 eBitsLit | `bits`（hUInt 的位值） |
| `eSIntLit w bits` | `$signed(w'b<…>)` | `bits` 作补码（高位为 1 仍是负值） |
| `eVar n` | `ρ n` | env t n（输入）/ `coreEvalQuery` 查 def |
| `eNot a` | `(!a)` | `a.not` |
| `eAnd` / `eOr` / `eXor` | 逻辑与 / 逻辑或（双竖线）/ 按位异或（^） | 对应布尔函数 |
| `eEq` / `eNeq` | `(a == b)` / `(a != b)` | `hvalEq` / its not（同 t） |
| `eUNot a` | `(~a)` | `bitsNot` |
| `eUBin w op a b` | `(a <op> b)`，op 由 `ubinOpStr` | `ubinBits op`：ubAdd↔`bitsAdd`，ubSub↔`bitsSub`，ubMul↔`natToBits[w](bitsToNat x * bitsToNat y)`，ubAnd↔`bitsAnd`，ubOr↔`bitsOr`，ubXor↔`bitsXor` |
| `eUCmp w op a b` | `(a <op> b)`（两边必须 unsigned） | `ucmpBits op`（ucLt↔`nat_lt (bitsToNat x) …`，ucLe/ucGt/ucGe 同表） |
| `eBitSel w a idx` | `a[idx]` | `bitsBitAt a idx`；**Printable: idx < w** |
| `eSlice w a hi lo` | `a[hi:lo]` | `bitsSlice a hi lo`；**Printable: lo ≤ hi < w**（宽度 > 0） |
| `eWord1 a` | `{a}`（concat 1 位；`eBool` 可 `1'b0/1`） | `word1Bits b` |
| `eConcat l r a b` | `{a, b}`（a 高、b 低） | `concatBits a b`；l,r ≥ 1（空 concat 非法） |
| `eResize w a w2` | w2>w: `{{k{1'b0}}, a}`；w2=w: `a`；w2<w: `a[w2-1:0]` | `resizeUBits a w2`（显式、不靠 context） |
| `eShl w a n` | `(a << n)` | `shiftLeftBits a n` |
| `eShr w a n` | `(a >> n)`（a unsigned） | `shiftRightBits a n` |
| `eShlVar w s a amt` | `(a << amt)` | `shiftLeftBitsVar a amt`（+ shiftAmt 引理） |
| `eShrVar w s a amt` | `(a >> amt)` | `shiftRightBitsVar a amt` |
| `eSIntShl w a n` | `(S a << n)` | `shiftLeftBits a n`（符号无关） |
| `eSIntShr w a n` | `(S a >>> n)` | `shiftRightArithBits a n` |
| `eSIntShlVar w s a amt` | `(S a << amt)` | `shiftLeftBitsVar a amt` |
| `eSIntShrVar w s a amt` | `(S a >>> amt)` | `shiftRightArithBitsVar a amt` |
| `eSIntNot a` | `(~(S a))` | `bitsNot` |
| `eSIntNeg a` | `(-(S a))` | `snegBits a`（= `bitsSub zeros a`） |
| `eSIntBin w op a b` | `(S a <op> S b)` | `sbinBits op`（sbAdd↔bitsAdd，sbSub↔bitsSub，sbMul↔natToBits∘乘，sbAnd/Or/Xor↔逐位） |
| `eSIntCmp w op a b` | `(S a <op> S b)` | `scmpBool op` |
| `eSIntResize w a w2` | 扩：`$signed({{k{a[w-1]}}, a})`；缩：`$signed(a[w2-1:0])`；等宽：`$signed(a)` | `resizeSBits a w2` |
| `eBitsToSInt w a` | `$signed(a)` | `bitsToSIntVal`（仅换索引） |
| `eSIntToBits w a` | `$unsigned(a)` | `sIntToBitsVal` |
| `eUDiv w a b` | guard 版：`(b == 0 ? w'd0 : U a / U b)`（或前提 b≠0） | `udivBits a b` |
| `eURem w a b` | 同 guard 版 `%` | `uremBits a b` |
| `eSIntDiv w a b` | `(b == 0 ? 0 : S a / S b)` | `sdivBits a b` |
| `eSIntRem w a b` | `(b == 0 ? 0 : S a % S b)` | `sremBits a b` |
| `eInstOut t inst port` | 实例输出 wire（`inst_port`） | `coreInstOut parent env inst port` |
| `eMux t c a b` | `(c ? a : b)`（分支同 t） | if c then a else b（HVal） |

> **guard vs precondition**：`eUDiv/eURem/eSIntDiv/eSIntRem` 的 core 语义把除零定义为 0，而 Verilog 除零是 x。
> 两种修补都可：printer 加 `b == 0 ? 0 : …` guard（推荐，定理变成全输入无前提），或 `Printable` 要求
> 对所有 env 除数非零（太难陈述）。加 guard 不改 core 语义，只多一次比较与 mux。

> **越界与 0 宽**：`eBitSel`/`eSlice` 的 core 语义是总函数（`bitsBitAt` 越界 false、`bitsSlice` 用
> `boolListTake/Drop` 补 false），Verilog 越界是 x；`eSlice` 的索引 `(hi-lo)+1`、`hi<lo` 也可能
> 变成 0 宽。**这些进 `Printable`（拒绝打印）**，不进入定理；不要把 x 冒充 false。

### 2.4 `Printable`（要单独定义的前置谓词）

`lowerValidatedCore` 只保证：每个非输入恰一 def、def 类型匹配、eVar 名字已声明、eInstOut 指向子 dOut、
无环、conn 合法。它**不**保证：select 索引在范围内、slice 边界、宽度 > 0、除数非零。定理要的 `Printable`：

```
PrintableE e  := emitE e 返回 Some
              ∧ 所有 eBitSel: idx < w ; eSlice: lo ≤ hi < w ; 所有宽度 ≥ 1
              ∧ 所有 eUDiv/… 的除数：要么给它加 guard（推荐），要么 ∀env ≠0
              ∧ eConcat 的 l,r ≥ 1
              ∧ eVar / eInstOut 在 ρ 的 domain；名字合法
PrintableCore M := ValidCore M（递归）∧ 所有 defs 的 rhs PrintableE ∧ 所有 conn 的 value PrintableE
```

`Printable` 最好实现成可判定的 `Dec`/`Bool`（concrete 索引下 `Nat` 比较可归约）；
它失败就退回 legacy 并给诊断。**不要**把“取值范围不对”的 core 证明过的东西拿来打印成另一回事。

### 2.5 分阶段计划（建议）

| 阶段 | 内容 | 交付/验收 |
|---|---|---|
| P0 | 现状探针、`Printable` 表、本文档 | 覆盖度 40/40、50/50；width probe；无产品 code |
| P1 | Typort 里只做**表达式子集**：`VExpr` + `emitE` + `veval` + 5–8 条 `L-c` | 新 `examples/`（gate 由 lead 加）；l13a check Ok；不碰产品 printer |
| P2 | 模块层：`emitModule`（ANF + ports + assigns + 名字 `ρ`），无实例 first | 对 `mux2`/`fullAdder1` 的 `CombCore`：`VDenot (emitModule c) = coreDenot c` 的（带前提）定理或初版引理 |
| P3 | 层次：insts/coreConn/`eInstOut` + 实例路径命名 + 递归 `ValidCore` | 用 `composeLeaf/composeMid/composeTop` 的 core 对拍（例子已有） |
| P4 | 文本层：`render` 的语法与 parser lemma；`print := render ∘ emit` | 对 IEEE 子集的 size/signed 规则证明；差分测试（Verilator/iverilog） |
| P5 | 切 gate：`lowerCombCore Some` 走新 printer（新 API，保住旧 API）；只在新路径 grep gate，逐例换 golden | 旧文本 golden 变；旧 API 留着；`None` 的 module 仍 legacy + 诊断 |
| S5 | `SeqCore`（reg/enable/次态）+ 新的 step/trace 定理 | 不在本稿，另设计 |

---

## 3. 保持性定理：陈述草图

### 3.1 `⟦·⟧_V` 怎么定义

**值域（先 2-state）**：

```
B = {false, true}（Typort 的 Boolean）
ValV(hBool) = B
ValV(hBits w) = ValV(hUInt w) = ValV(hSInt w) = Vec[Boolean] w     （下标 0 = LSB，同 core）
```

**语法层**：`VExpr(t)`（§2.2）以及

```
VModule = { vname; ports : List[(name, t, dir)];
            wires; assigns : List[(name : String, VExpr ty)]; instances : ... }
```

**Verilog 子集语义**（IEEE 1364-2005 §5.4/§5.5 的受限形式；只覆盖我们发射的形状）：

1. **size（自底向上）**：literal `w'b…` → w；identifier → 声明的宽度；加减乘除/位运算 → 两操作数 max；
   关系/相等/逻辑 → 1；左移/右移 → 左操作数宽（右操作数 self-determined）；`{a,b}` → 和；
   `c ? a : b` → 两分支 max。
2. **context**：assignment 的 context 先按 LHS 宽度与 RHS size 取 max，再向 context-determined 操作数下传。
   `concat`、关系/比较、移位右操作数 是 self-determined，不接 context；`$signed`/`$unsigned` 的实参在 ANF 下
   总已是定宽 atom，不依赖 context。
3. **signedness**：任一操作数 unsigned ⇒ 结果 unsigned；`$signed`/`$unsigned` 宽度不变、只改 signedness；
   part-select/bit-select/concat/比较结果 unsigned。
   `>>>` 在左操作数 signed 时才是符号填；`>>` 永远 logical→0 填。
   比较在 signed 时按补码序；除法向零截断，余数随 dividend。
4. **拼接 / 下标**：`{a,b}` 的 a 是高位；`a[i]` 取 bit i；`a[hi:lo]` inclusive。位序与 core 的
   LSB-first `Vec[Boolean] w` 用 `concatBits`/`bitsSlice` 对齐。
5. **x/z**：本模型先不建模（4-state 是后续精化，见 §5）。

**带 context 的求值函数**（形式化时写的版本）：

```
vden : (W : Nat) -> VExpr t -> Vec[Boolean] W          -- W = 该表达式被求值时的 context 宽度
```

在 ANF 下我们只会用 `W = |t|`。核心引理（context sealing）说：若 e 的所有 context-determined 子式都
已被 wire 封好（atom），则 `vden |t| e` 的递归式就是下表那套 **typed operator** 语义，没有隐藏扩位。

对外的两套“denotation”：

```
⟦e⟧_V          := vden |t| (emitE e)           -- VExpr 层（主定理用这个）
⟦vmodule⟧_V    := 给输入 σ，取 netlist 方程（全部 assign 同时成立）的唯一解，读 outputs
⟦s⟧_V（String）:= 还缺一个 parse；本稿不把它当语义对象（见 §3.4）
```

VModule 无环（来自 ValidCore），所以 `assign` 方程组的解存在且唯一（`N5` 引理）；`⟦vmodule⟧_V` 就是
组合函数 `inputs → outputs`。与 core 的 denotation 对齐：

```
coreDenot M env := λ o. coreOut[ty o] M env (name o)        （o : CoreSig, o.dir = dOut）
```

`coreOut`/`coreEvalQuery` 的 `eInstOut` 是**层次**语义（hdl-core-sem:616-619），
`cirEval` 的 `eInstOut` 是平坦 env 名字（hdl-core:778）。**定理不能直接拿 `cirEval` 对含实例的 core**；
对无内部 def、eVar 都是输入的表达式，`coreEvalQuery` 与 `cirEval` 在 env 一致时相等；带 eInstOut 的桥要
另把扁平名 `inst_port` 映射到子输出。

### 3.2 定理陈述（草）

```
Theorem emitE_value :
  ∀ (t : HType) (e : TExpr t), PrintableE e
  → bitsEq (vden |t| (emitE e)) (cirEval e) = true
    -- t = hBool 时是 Boolean 等式；闭项上也可写 Eq … = rfl。

Theorem emitModule_value :
  ∀ (M : CombCore) (hV : ValidCore M), PrintableCore M
  → ∀ (env : CoreEnv) (o : CoreSig), o.dir = dOut
  → bitsEq (vout (emitModule M) env o) (coreOut M env o) = true

Theorem printer_preservation（文字层，先要 §3.4 的 syntax-faithfulness） :
  ∀ M, ValidCore M → PrintableCore M → ⟦print M⟧_V = coreDenot M
```

说明：

- 用 `bitsEq ... = true` 而不是 `Eq (Vec[Boolean] w) …`：Typort 的 `Eq (Vec[Boolean] w)` 是**定义相等**；
  对 neutral w，`natDecEq w w` 会卡（§32 的 wake 技术）。用 Boolean 的 `bitsEq` 更稳；
  闭宽度仍可 `rfl`（现有例子就这样做）。
- `ValidCore` 必须是**递归**的（子 core 也满足 sigs/defs wellformed、refs declared、无环、conns、…），
  因为 `lowerCombCore` 目前只查子 core 的 basic（§1.3/§2.2.3）。
- `PrintableCore`（§2.4）和 `ρ` 的良构（单射、fresh）是定理前提；env 只对输入名赋值，
  内部/输出 wire 的名字是 `ρ` 挂过去的。
- 文字层 `⟦print M⟧_V` 若要按 `String` 定义，需要先有 `parseV : String -> Option VModule`。

### 3.3 要证的“打印规则 ↔ denotation”引理

一般形状（c 是构造子，子式均为 atom、类型 t1…tk、结果 t）：

```
(L-c)   vden |t| (emitE (c e1 … ek))  =  sem_c (vden |t1| e1) … (vden |tk| ek)
```

按 §2.3 表逐行（语义一侧就是 `cirEval` 的对应 arm）：

| 引理 | 等式（左 = 打印侧语义，右 = core 语义） | 关键前提/备注 |
|---|---|---|
| L-eBool / L-eBitsLit / L-eUIntLit / L-eSIntLit | 字面量 bits = bits | 宽度、LSB 顺序；SInt 符号 |
| L-eVar | 读 wire 值 = env（或 def 展开） | `ρ`；scope |
| L-eNot/eAnd/eOr/eXor | 布尔运算 | 1-bit |
| L-eEq/eNeq | `bitsEq` / its not | 同 t；SInt 位相等即可 |
| L-eUNot | `bitsNot` | |
| L-eUBin-ubAdd | `bitsAdd` | a,b unsigned w；w-bit context（ANF） |
| L-eUBin-ubSub | `bitsSub` | 同上 |
| L-eUBin-ubMul | `natToBits[w] (bitsToNat x * bitsToNat y)` | 同上 |
| L-eUBin-ubAnd/Or/Xor | `bitsAnd/Or/Xor` | |
| L-eUCmp-ucLt/Le/Gt/Ge | `ucmpBits op` | 两边 unsigned（`U()`）；`nat_lt` |
| L-eSIntCmp-scLt/Le/Gt/Ge | `scmpBool op` | 两边 `$signed`；补码序 |
| L-eSIntBin-sbAdd/Sub/Mul/And/Or/Xor | `sbinBits op` | 两边 signed |
| L-eSIntNeg / L-eSIntNot | `snegBits` / `bitsNot` | 宽度 w |
| L-eSIntResize | `resizeSBits a w2` | 符号扩展/截断的 concat/slice 证明 |
| L-eBitsToSInt / L-eSIntToBits | `bitsToSIntVal` / `sIntToBitsVal` | 位不变，仅 kind |
| L-eResize | `resizeUBits a w2` | zero pad / slice；**不再透传** |
| L-eBitSel | `bitsBitAt a idx` | **idx < w**（Printable） |
| L-eSlice | `bitsSlice a hi lo` | **lo ≤ hi < w** |
| L-eWord1 | `word1Bits b` | 1-bit concat |
| L-eConcat | `concatBits a b` | a 高 b 低；l,r ≥ 1 |
| L-eShl/eShr | `shiftLeftBits` / `shiftRightBits` | a unsigned；context w |
| L-eShlVar/eShrVar | `shiftLeftBitsVar` / `shiftRightBitsVar` | + 引理 N2（numeric ↔ 逐位） |
| L-eSIntShl/SIntShr | `shiftLeftBits` / `shiftRightArithBits` | `$signed`；四处 `>>>` |
| L-eSIntShlVar/SIntShrVar | `shiftLeftBitsVar` / `shiftRightArithBitsVar` | 同上 |
| L-eMux | `if c then a else b`（HVal） | 分支同 t；c 1-bit |
| L-eUDiv / eURem | `udivBits` / `uremBits` | guard（b==0 选 0）或前提 b≠0 |
| L-eSIntDiv / eSIntRem | `sdivBits` / `sremBits` | 同上；向零/随 dividend |
| L-eInstOut | `coreInstOut`（经层次语义） | 子定理 + conn |

**不是构造子本地的附加引理**（缺它们定理拼不起来）：

```
N1 context sealing：ANF 后每个 context-determined 子式都是同宽 wire atom
   ⇒ vden |t| 的递归式 = typed operator 语义（没有隐藏扩位）。
N2 shift amount：shiftLeftBitsVar x (bitsToList amt) = shiftLeftBits x (bitsToNat amt)
   （w 位 x 与 s 位 amt；以及 right / arith / 变量算术版）。
   core 是“按 2^i bit 逐次移位”，Verilog 是“按数值移”；这是两者之间的桥。
N3 resize / 扩展：全零 concat + replicate 的位语义 = resizeUBits x (w+k)；
   符号位 replicate = resizeSBits；低位 slice = 截断。需要 w≥1。
N4 literal：w'b bits 反解；bitsToNat (natToBits w v) = v mod 2^w（natParity/natHalf 版）。
N5 DAG 解：ValidCore 的 acyclic defs ⇒ netlist 方程组的解存在唯一，且 = fuel-indexed 求值；
   core 的 coreEvalQuery 是 //#[trusted] 的递归函数，证明可能需要把 coreEvalQuery 展开/与 fuel 版对齐。
N6 层次：子 core 的保持性定理 + conn 的语义（coreInstEnvWith）⇒ eInstOut = coreInstOut；
   实例依赖按 coreAcyclicC 的 pending 闭包做良基归纳。
N7 α/ρ：ρ 在 sig 名上单射、避开 fresh 名 ⇒ denot (ρ·M) (ρ·env) = denot M env。
N8 文本：render 的形状被 IEEE grammar 解析回来（parseV (render e) = Some e），
   且其语义 = vden。全括号化、sized literal、replicate 的常数合法性。
```

**证明依赖顺序**：

```
N1 + 逐条 L-c（结构归纳）                 ⇒ 表达式层（emitE_value）
表达式层 + N5（DAG 唯一解）                ⇒ 模块层（无实例）
模块层 + N6 + 递归 ValidCore              ⇒ 层次
N8（或把它当信任基/差分测试）              ⇒ 字面 String 的 ⟦print M⟧_V = coreDenot M
```

### 3.4 文字层与 `String`

`print : CombCore -> String := render (emitModule M)`。要让 `⟦print M⟧_V` 有意义有两条路：

- **A（推荐先做）**：`⟦·⟧_V` 只定义在 `VExpr`/`VModule` 上；`print` 的文字层由
  “`render` 是 `VModule` 的忠实语法编码”这个 lemma 连接（N8）。本稿与 P1–P3 都只谈 A。
- **B（end-to-end）**：给发射子集写一个最小 parser `parseV : String -> Option VModule` 与
  `synth (render v) = Some v`，再 `⟦s⟧_V := parseV s 的语义`。完整 Verilog parser 不做，
  只做“printer 能产出的这个子集”。IEEE 的语法边角（size expression/replicate 常量的括号、
  十进制 literal 的位宽、`$signed` 调用、collapsed operator 的优先级）在 N8 里逐条对。
- 在 N8 证出来之前：printer 是**明确的信任基**；Verilator/iverilog 的差分仿真只用于经验验证，
  不冒充证明。`render` 做全括号化，不依赖优先级；不走无宽十进制；replicate 的 k 打 `nat_to_dec`。

---

## 4. 最小可行第一步建议

### 4.1 推荐：Typort 里 formalize 小算子子集（不碰产品 printer）

新 `examples/hdl_printer_subset_proof.typort`（名字待定；**不改 gate**，由 lead 统一加）：

- 复用 `HType`/`HVal`/`Vec[Boolean] w` 与现有 mark；新 `VExpr(t)` 的构造子**先只做**：
  `vBool`, `vBitsLit`, `vVar`, `vNot`, `vAnd/vOr/vXor`, `vUBin`(6 个 op), `vResize`, `vConcat`,
  `vMux`, `vSIntCmp`(4 个 op)、`vSIntLit`/`vSIntBin`（可选）。
- `emitE : TExpr t -> Option (VExpr t)` 只在这子集上（不 required 全 40）；
  `veval` 按“ANF sealed”的语义：操作数视作 atom，context = 类型宽度（§3.1）。
- 先证这些（按难度/价值）：
  1. Bool 四算子 + `eMux` 的 `L-c` 热身（1-bit，容易；但注意 `hvalEq`/`if_then_else` 形状）；
  2. **`L-eUBin` 六条**：`ubAdd ↔ bitsAdd` 是主菜（`bitsAdd` 是已有的结构 ripple add，
     不依赖 Nat 加法；并且能撞上 context width 的落点）；
  3. **`L-eResize`**（zext/trunc；对 `resizeUBits`）与 `L-eConcat`、`L-eBitSel/eSlice`（带 Printable 前提）；
  4. **`L-eSIntCmp`** 一条（signedness 核心）；或先 `L-eSIntToBits`/`L-eBitsToSInt`；
  5. 有余力再做 `eSIntBin` / `eSIntResize` / eShl（需要 N2 的 shift amount 引理）。
- 验收：
  - `target/debug/l13a.exe check examples/… --full-prelude --json` → `verdict: Ok`，输出含 true refl marker；
  - 新 `tests/hdl_printer_subset_tests.rs`（L13a only，只跑这个 suite，不跑全库）；
  - 若 `Eq` 卡住：用 `bitsEq ... = true` 形式；neutral w / `natDecEq` 的 wake 技术复用 §32 的
    `natDecEq_same` 一类 helper；
  - **不要**从 full 40 构造子或 DAG/层次开始；也**不要**先做 String。

### 4.2 便宜的 printer-independent “explain” 比较

在正式证明之前可以（也建议）做一层快速闭环：

- 固定小宽度（w = 1..4）、用 `allBits` 枚举全部输入 valuation（List `Vec[Boolean] w`）；
- 对每个小 `TExpr` 表达式比较 `cirEval e env` 与 `veval (emitE e)` 的 `bitsEq … = true`；
  闭项（具体 w）可用 `rfl` 归约；
- 只对 §4.1 的同一 restrict subset 做；每扩一个 arm 加一列。
- 它**不是证明**：只覆盖枚举的宽度/表达式，且若两边共用同一个语义 helper 还会循环。
  但它能很快抓到 eResize 这种位宽/sign 错误。真正的语义 oracle 是 Verilator/iverilog 差分。
- 另一个“explain”变体：写一个独立的 `explain : TExpr t -> String`（一构造子一行、操作数递归）与
  `emitE` 的结构对比，防止 `emitE` 静默丢节点（例如 eResize 被透传）。

### 4.3 之后的最小产品切片

1. 在 `hdl-core-sem` 之后的新 prelude 文件（如 `hdl-verilog-core.typort`）里加 `emitCoreV` / `render`，
   函数名先叫 `moduleTreeVLFromCore`，**不替换现有**；只对 `lowerCombCore = Some` 的 module 调。
2. 先支持 Bool + hBits（hUInt/hSInt 后跟），无实例，ANF。
3. 文本会换（单节点 wire、eResize 显式 concat…）→ **新增 golden**，旧 API 保留；gate 等 lead。
4. 只有在新路径 green 后才删旧的 `cirVL`/`Expr.tcore` 打印臂。

---

## 5. 风险 / 难点

| # | 风险 | 后果 | 对策 / 备注 |
|---|---|---|---|
| 1 | **context-determined width** | 内联子式被外层扩位（§1.5.1）；eResize 当透传是现行 bug | ANF wire-per-node 是核心对策；inline 顶多作为 future 的、**单独证过**的优化；不用 SV size cast 除非改目标子集 |
| 2 | **signedness 规则**（任一 unsigned ⇒ 整式 unsigned） | `eSIntToBits` 后的比较/移位按 signed 算；两边只包一个也不够 | 符号纪律（§2.2.2）：两边都 `$signed`/都 unsigned；part-select/concat/比较结果是 unsigned；`$signed` 不改宽度；用 `sign(emit e)=kind t` 不变量盯 |
| 3 | **literal 位宽** | 无宽十进制 ≥32 位、不能在 concat 里；`$signed(9)` 不是 4-bit −7 | 一律 sized `w'b`（+ `$signed`）；`w≥1`；task-5 的 eSIntLit 修正在路上 |
| 4 | **x/z / 4-state** | Verilog 除零/越界/未初始化产生 x；core 是 2-state Boolean，且把除零定义成 0 | 本定理先限 2-state 输入 + guard 除零 + Printable 拒绝越界；4-state 精化另立（`B4` 及“2-state 下不产生 x”的拒绝引理） |
| 5 | **越界 / 0 宽 / `hi<lo`** | core 的 `bitsBitAt`/`bitsSlice` 有 false 兜底，Verilog 越界是 x；`(hi−lo)+1` 可能 0 宽 | 进 `Printable` 拒绝；不要拿 core 的 total 语义冒充 Verilog。`Nat` 减法/加法的归一化也要当心 |
| 6 | **shift 语义** | core 的 variable shift 是“按 bit 选 2^i 逐次移位”，Verilog 是按数值移 | 引理 N2（numeric ↔ 逐位）；shift 右操作数 self-determined；位宽可能超 w（两边都给 0/符号填，要证） |
| 7 | **除零** | Verilog x vs core 0 | printer 加 `b==0 ? 0 : …` guard（推荐）或 Printable 前提；`−8/−1` 4-bit 回绕、余数随被除数也要和核心对齐 |
| 8 | **层次校验不递归** | `coreInstEntriesOK` 只查子 core 的 basic；子 core 可能不是 ValidCore | 定理前提取递归 `ValidCore`（printer 入口自己 fuel 校验）；不要假定 lower 已给全 |
| 9 | **名字不是身份（无 SigId）** | 重名、关键字、临时名/端口名撞；同名子模块 dedup 不可判定 | 显式 ρ 重命名 + fresh 名 + α 引理；子模块按实例路径命名；不早期做 structural dedup |
| 10 | **hUInt 休眠** | TExpr 的无符号算子全以 hBits 索引；hUInt 只在字面量/泛型节点 | 定理按 `t` 做（hBits 与 hUInt 都映射到 unsigned 位向量）；不要声称 hUInt 有独立语义/算子 |
| 11 | **trusted / neutral w 的证明工程** | `coreEvalQuery` 是 `//#[trusted]` 的非结构递归；`Eq (Vec w)` 对 neutral w 卡 `natDecEq` | 用 fuel-indexed evaluator 与 DAG 解引理对齐；陈述用 `bitsEq = true`；复用 §32 的 wake 技术；先 concrete w 再推广 |
| 12 | **文字层没证** | `render`→String→Verilog parser 的语法边角（优先级、replicate 常数、sized literal、`$signed` 调用） | 全括号化、只用简单形状；N8 的 parse/synth lemma；在 N8 之前把 printer 当信任基 + 差分测试（不冒充证明） |
| 13 | **迁移 / 回归** | 旧 golden 文本全变（ANF 多 wire、eResize 显式…）；旧 printer 与新 printer 并存 | 新 API 先行、旧 API 保留；只对 `Some` gate；新增 golden；不把大改 golden 当“证明”；`None` module 继续 legacy 并显式诊断 |
| 14 | **性能/文本量** | 每节点一 wire 会膨胀；大宽度 literal/replicate 的字符串大；`nat_to_dec` 慢 | 先正确后优化；以后做证过的 inline/dedup pass；literal 用 `w'b…` 而不是 huge repeat；有预算 |
| 15 | **S5 / 时序** | 现在的 theorem 不覆盖 reg/clock/reset；`when` statement 只 legacy | CombCore 定理先做；S5 的 `SeqCore`/step 语义另立（§5.1）；不把 reg 塞进 CombCore |
| 16 | **其它消费者** | manifest JSON / hdl-check 的 exprKey/read 集也从 Expr 读 | 不属语义 printer；新 printer 切换时各自另开 slice，别顺带改；hdl-check 的 key 不能当语义相等 |

### 5.1 与时序（S5）的关系

- **组合 `when`**：builder 已在 `coreFoldBranches` 把 when 链合成为嵌套 eMux（原始分支条件；嵌套本身表达
  else-if 否则，不需要证 `c ∨ ¬c`）。`CombCore` 里**没有 when 节点**。新 printer 不打 `if` 语句，
  只需要 `eMux` 的引理。想打印“像源码的 if”是**可读性**，不是语义必需，且要另证还原的等价性。
- **时序 `when`**：S5 才引入 reg/clock/reset、次态方程、enable、多时钟域。它需要新的核心
  （暂名 `SeqCore`：状态 + 次态表达式）与**另一种定理**：step / trace 语义（例如
  `step (print S) s = step S s`），不是 CombCore 的 denot 等式。printer 也需要新的 statement 级语义
  （always_ff、nonblocking `<=` vs blocking `=`、reset 优先级）。**不要把 reg/clock 推进 CombCore，
  也不要把 when 语句塞回 CombCore printer。**
- 过渡期：含 reg 的 module 仍走 legacy（不受本定理覆盖）。S5 之前，本设计只对 `lowerCombCore Some` 的
  module 声称保持性。

---

## 6. 附录：探针与复现

探针都在 `target/printer-core-probe/`（target 不入库；**没有动产品代码**）。

### 6.1 覆盖度探针（静态）

```text
node target/printer-core-probe/coverage_probe.mjs
```

输出（写入 `coverage_probe.out.txt`）：

```text
TExpr constructors                : 40
cirVL top-level arms              : 40  (coverage 40/40)
cirEval top-level arms            : 40  (coverage 40/40)
cirVL missing                      : []
Expr constructors                  : 50
exprVL top-level arms             : 55  (coverage 50/50)
exprVL_proc top-level arms        : 55  (coverage 50/50)
exprVL missing                    : []
exprVL_proc missing               : []
```

（`55` 是正则抓到嵌套 `case` 的原始数；按构造子名去重后覆盖 50/50。探针只做正则级抽取，
用于防“新增构造子但某消费面漏 arm”，**不是证明**。）

### 6.2 宽度上下文探针（Typort，`target/printer-core-probe/wrap_probe.typort`）

```typort
def lit4(v: Nat): TExpr (hBits 4) = eBitsLit(4, natToBits[4] v)
def wrapped: TExpr (hBits 8) = eResize(eUBin[4](ubAdd, lit4 15, lit4 1), 8)
def envEmpty: CoreEnv = t => name => zeroVal t
def hardVal: Vec[Boolean] 8 = match cirEval wrapped envEmpty { case vBits(_, bits) => bits }
println("cirEval-wrapped-nat = " + nat_to_dec (bitsToNat hardVal))
println("cirVL-wrapped = " + cirVL wrapped)
…
```

`target/debug/l13a.exe check target/printer-core-probe/wrap_probe.typort --full-prelude --json` 输出：

```text
verdict: Ok
cirEval-wrapped-nat = 0
cirVL-wrapped = (15 + 1)
cirVL-inner4 = (15 + 1)
cirVL-resized-sint = 9          （基线 7ba2b7a9；task-5 之后可能变）
```

### 6.3 端到端 module 探针（`target/printer-core-probe/wrapctx_probe.typort`）

```typort
module wrapCtx {
    input a = UInt[4]
    input b = UInt[4]
    output y = UInt[8]
    y := (a + b).resize[8]
}
println(moduleTreeVL(wrapCtx.create.tree))
```

`l13a check … --full-prelude --json` 的 output 段：

```verilog
module wrapCtx (
  input wire [3:0] a,
  input wire [3:0] b,
  output wire [7:0] y
);
  assign y = (a + b);
endmodule
```

core 语义（`eResize(eUBin[4](ubAdd, a, b), 8)`）：a=15,b=1 → `bitsAdd 15 1 = 0`（4 位回绕），零扩 = 0。
Verilog 8 位 context → 操作数先扩到 8，15+1=16。**不依赖任何仿真器**：这是 IEEE 1364 的
context-determined width 规则 + 4-bit 加法的定义。
（本机 iverilog 12.0 报 STATUS 0xC0000139（DLL 入口点缺失），verilator 4.024 也起不来；
所以没跑通差分仿真。正式验证按 §3 的引理走，不依赖仿真。）

### 6.4 锚点索引（基线 `7ba2b7a9`，符号为准）

| 符号 | 文件:行 |
|---|---|
| `HType` / `TExpr` | `hdl-core.typort:15-20` / `:65-127` |
| `cirEval` | `hdl-core.typort:694-785` |
| `cirVL` / `cirCondVL` | `hdl-core.typort:799-850` / `:854-863` |
| `CoreSig` / `CoreConn` / `CoreDef` / `CombCore` | `hdl-core.typort:1128-1155` |
| `CoreCtl` / `CoreFrame` / `CoreBranch` | `hdl-core.typort:1179` / `:1172` / `:1165` |
| `Expr` | `hdl-core.typort:1432-1571` |
| `ModuleDef` / `ModuleTree` | `hdl-core.typort:2146-2157` / `:2172-2178` |
| `coreRecordStmt` | `hdl-core.typort:2344-2390` |
| `whenBegin`…`whenEnd` / core hooks | `hdl-core.typort:2530-2570` / `:2455-2458` |
| `createSignalExpr`（coreRecord 调用） | `hdl-core.typort:2639-2641` |
| `exprVL_proc` / `emitCondStr` / `exprVL` | `hdl-verilog.typort:169-273` / `:279-290` / `:306-408` |
| `moduleDefVLPlain` / `moduleDefVL` / `moduleTreeVL` / `designVL` | `hdl-verilog.typort:2005` / `:2142` / `:2171` / `:2238` |
| `lowerCombCore` / `lowerTopTree` | `hdl-core-sem.typort:455-464` / `:466-467` |
| `coreEvalQuery` / `coreOut` | `hdl-core-sem.typort:522-635` / `:642-649` |
| PRELUDE_HDL 顺序 | `src/L13_namespace/mod.rs:5003-5030` |

> 行号是基线值；写作期间 task-5 改了 `hdl-core.typort` 的 `cirVL`，故实际行号会漂一点。
> 以符号名和本节表里的范围为锚即可。
