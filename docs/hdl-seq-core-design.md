# HDL 顺序核心（SeqCore）设计：核心优先 printer 的时序对应物

> **task-13** · 2026-12-23 · 只设计 + 只读探针；**不改产品代码、不碰 prelude**。
> 写作起点 HEAD `b0d5cac5`；写作期间并行 task-14 提交了 `9d814b0c`（`hdl-core-sem.typort` 的实例输入
> ANF 打印）。本文行号锚点按写作时工作树快照；以**符号名**为准（附录 §7.1）。
> 探针：`examples/hdl_seq_core_probe.typort`（只读观测 + rfl 证明，verdict=Ok）。

## 0. 结论摘要

1. **现状：寄存器完全进不了 CombCore。** 14 个寄存器声明构造子（`createReg*`/`createOutReg*`/`createSIntReg*`）
   和 `regAssign`/`regAssignCd` 在 `coreRecordStmt` 里都没有 arm，全部落进 `case _ => coreUnsupported`
   （粘性 `supported := false`）；于是 `lowerCombCore`/`lowerTopTree` 对含 reg 的 module 永远 `None`。
   探针用 rfl 直接钉住 `(md.core).supported = false`（不只是 “lowering 失败”）。
   打印侧仍走 legacy `moduleTreeVL`：`always @(posedge clk ...)`、以初值驱动的 if/else reset 分支、
   每个 when 一条独立的 `if (cond) begin ... end`（**无 else**，hold 靠 Verilog 语义）。
   核心优先 printer（`moduleTreeVLFromCore`）对 reg/mem module **逐字回退**，探针用 `str_eq ... = true` 的 rfl 证明。
2. **提议 `SeqCore = 组合部分 + 带类型的 state 变量表 + 每变量一条次态方程。**
   组合部分沿用 `CombCore` 的类型/校验/ANF；state 变量单独列表；每个寄存器有**一条**
   `SeqNext`：`body : TExpr ty`（when 使能链折叠后的值，fallback 是寄存器自己）+ `reset : Option[SeqReset]`
   （`cond` 是该域的有效复位条件，`value` 是初值或 `eVar q`）。
3. **`when` 不需要新形式。** tree 里每个时钟赋值已经携带**完整 flat 使能条件**
   （`wrapLevels` 把嵌套/elsewhen/otherwise 折成 `andCond`/`negatePrev` 链；探针 case 6 实测 `(r == 3) && en`）。
   SeqCore 只把这些 `(enable, value)` 对按**源序**折叠成嵌套 `eMux`，fallback 是 `eVar q`（hold）；
   折叠方向取 **last-wins**（与 Verilog 非阻塞赋值“块内最后一条生效”一致）。
   因为 `when`/`otherwise` 的条件由构造互斥（`!prev`），折叠次序对生成树不产生语义差异；
   也**不需要**证明 `c ∨ ¬c`。
4. **打印 canonical form。** 每个寄存器**一条**非阻塞赋值，RHS 顶层是复位三目
   `rst ? init : body`（无初值的寄存器写 `rst ? q : body`；整域都没有初值则没有复位项）；
   `body` 用**现有 `coreVAnf`** 在 always 外做 ANF（临时 wire `cv<k>`），always 体内只剩三目与原子名。
   **复位三目绝不能 ANF 到 always 外**：异步复位边会引入组合 wire 的 delta race（§3.4）。
   每域一个 `always @(...)`；时钟沿 / 复位极性 / Sync-Async 只改 always 头，不改方程。
5. **定理分两层：** `step (print S) = step S`（per-cycle，含复位采样）与
   `reset (print S) = reset S`（异步复位事件）；多周期（trace）要对 event 序列
   （`Clk d | Rst d`）做归纳。真正的信任基仍是“发射文本 ↔ VModule AST”的 parse/语义桥，
   与 `docs/hdl-printer-core-design.md` §3.4 的 N8 同一档。
6. **最小切片 Seq-0：** 单时钟域（module 默认域）、Async / RisingEdge / ActiveHigh、
   **全部寄存器都有 literal 初值**、每寄存器一条无条件全宽 `regAssign`、只支持 hBits、
   无 when / 无 mem / 无层次 / 无 Verilog-compat。它覆盖 `regBasic` / `regInitNat` 这类最常见形态；
   enable（when）是 Seq-1（因为“hold fallback”是要单独证的语义）。
7. **最大风险：** hold fallback 漏掉（会静默改变行为）、无初值寄存器“reset 期间 hold”的语义、
   多域 `when` 的旧 collector 重复发射、部分写（bitsel/partsel）的位手术、
   层次需要新的 builder 快照、未初始化寄存器的 x/z、以及新文本 golden 全变。

---

## 1. 现状：时序面在哪、为什么被 CombCore 拒绝

### 1.1 Expr 里的时序构造子

`Expr`（hdl-core，`enum Expr`）里与寄存器和时钟有关的面：

| 家族 | 构造子 | 携带的信息 | 去向 |
|---|---|---|---|
| 内部寄存器（dInternal） | `createReg(name)`；`createRegWidth(name,w)`；`createRegWidthInit(name,w,initVal)`；`createRegWidthCd(name,w,cd)`；`createRegWidthInitCd(name,w,initVal,cd)`；`createSIntRegWidth(name,w)`；`createSIntRegWidthInit(name,w,initVal)`；`createSIntRegWidthCd(name,w,cd)`；`createSIntRegWidthInitCd(name,w,initVal,cd)` | 名字、宽度、可选初值 `Expr`、可选 `ClockDomain` | 声明节点；legacy 打 `reg [w-1:0] name;` |
| 输出寄存器（dOut） | `createOutReg(name)`；`createOutRegWidth(name,w)`；`createOutRegWidthInit(name,w,initVal)`；`createSIntOutRegWidth(name,w)`；`createSIntOutRegWidthInit(name,w,initVal)` | 同上的 out 形态；**没有 Cd 变体**；有初值变体 | legacy 打 `output reg ... name` |
| 时钟赋值 | `regAssign(lhs,rhs)`；`regAssignCd(lhs,rhs,cd)` | LHS 可含 `bitsel`/`partsel`（`isRegExpr` 会穿透）；Cd 变体带域 | legacy 进 `always` 块，`lhs <= rhs;` |
| 存储 | `createMem(name,wordCount,width)`；`memRead(mem,addr)`；`memWrite(mem,addr,data,enable)` | 数组状态 | legacy `reg [...] name [0:n-1];` + `if (enable) name[addr] <= data;` |
| 时钟断言 | `assertExpr(cond,msg,sev)` / `assertExprCd(...,cd)` | 时钟块里的仿真断言 | 不在本文范围 |

**时钟域描述**（`struct ClockDomain`）：`clockName` / `resetName` / `config`（`Sync`/`Async`）/
`clockEdge`（`RisingEdge`/`FallingEdge`）/ `resetPolarity`（`ActiveHigh`/`ActiveLow`）。
`defaultClockDomain = ClockDomain.mk "clk" "reset" Async RisingEdge ActiveHigh`。
每个 module 有一个默认域 `ModuleDef.cd`（module 宏的 `[cd]` 参数可绑；缺省是 default）；
每个 `create*Cd` / `regAssignCd` 节点又各自带一个域值。**域身份按 (clockName, resetName) 比较**
（`cdEq`/`chkCdEq`），config/edge/polarity 不参与比较。

> 重要观察：legacy 里 “reg” 这个关键字不是“状态变量”的判据。组合 when 驱动的信号也被声明成
> `reg`（`whenSigs`，进合并的 `always @(*)` 用阻塞赋值）；Verilog-compat 里 `always @(*)` 内对 reg
> 的写经 `pickAssign` 落成**普通 `assign` 节点**（HDV002），由 `assignLhsIsReg` 再收进 `always @(*)`
> 做阻塞赋值。**SeqCore 的 state 判据是“被 regAssign/regAssignCd 驱动”**，不是声明关键字（§2.1）。

### 1.2 Builder 的拒绝点：一次 `supported := false` 就够了

`createSignalExpr` 进门第一件事就是 `coreRecord(e)`（hdl-core，`createSignalExpr` 第一行），
所以**每个**声明/语句都会先过一遍 `coreRecordStmt`。它的 arm 表（hdl-core，`coreRecordStmt`）是：

- `coreSigOfBoolDecl`：只认 `create` / `createIn` / `createOut`（`hBool` 声明）；
- 宽度声明：`createWidth` / `createInWidth` / `createOutWidth` → `hBits w`；
  `createSIntWidth` / `createSIntInWidth` / `createSIntOutWidth` → `hSInt w`；
  `createInOutWidth` / `createSIntInOutWidth` 显式 unsupported；
- `assign(lhs,rhs)`：LHS 必须是**非输入**的已声明 core sig（`coreAssignLhsName` 只认 create 家族），
  RHS 走 `toCore[ty]`；`assign(subSignal(inst,port), rhs)` 走 `coreRecordConn`；
- `nop` / 纯表达式节点（`literal`/`sizedLiteral`/`mux`/`bitsel`/`partsel`/`memRead`/`subSignal`）忽略。
- **其余全部** `case _ => coreUnsupported`。

因此：

| 节点 | `coreRecordStmt` 命中 | 结果 |
|---|---|---|
| 任一 `createReg*` / `createOutReg*` 声明 | 没有 arm → `case _` | `supported := false` |
| `regAssign` / `regAssignCd` | 没有 arm → `case _` | `supported := false` |
| `createMem` / `memWrite` | 没有 arm → `case _` | `supported := false` |
| `assertExpr*` / `bbMarkerExpr` | 没有 arm → `case _` | `supported := false` |
| `assign` 到 reg 名（compat 的 HDV002 分支） | `coreAssignLhsName` 对 reg 返回 `None` | `supported := false` |

`coreUnsupported` 是**粘性**的（`CoreCtl.mk(false, ...)`；之后所有 `match c.supported { case false => c ... }` 都短路），
所以一个 module 里**只要出现一条**寄存器声明或一条 `regAssign`，整个 module 就永远没有 CombCore。
`lowerCombCore` 的第一行就是 `match md.core.supported { case false => None ... }`。

探针的直接证据（不是推断）：`seqProbeReg` / `seqProbeRegInit` / `seqProbeRegWhen` / `seqProbeIfElse` /
`seqProbeElseWhen` / `seqProbeCounter` / `seqProbeCross` / `seqProbeRegNext` / `seqProbePart` / `seqProbeMem`
每个都有 `Eq (...Ctl.supported) false = rfl`（builder 状态位），而组合对照 `seqProbeComb` 有 `= true = rfl`。

**一处潜在不一致（不影响上面的结论，但值得记）：** `toCoreBool` 把 `createReg` / `createOutReg`
当**读变量**接受（`Some (coreVar[hBool] name)`），`toCoreBits/UInt/SInt` 则**不**接受任何 reg 读。
因为声明本身已把 `supported` 打 false，这个 arm 目前永远不会在“有 reg 的 module”里真正生效；
它说明 builder 的“读侧”与“写侧/声明侧”对 reg 的态度本来就不一致。SeqCore 不存在这个问题（状态是显式的）。

### 1.3 当前 printer 的时序形态（legacy `hdl-verilog.typort`）

`moduleDefVLPlain` 的 section 顺序（实测探针文本与代码一致）：端口 → wire → reg → mem → 连续赋值 →
时钟块（`clockedVL`）→ 断言块 → 合并组合 `always @(*)` → 实例。逐条：

1. **reg 声明**：`collectRegLines` 输出 `  reg [w-1:0] name;`（SInt 是 `reg signed`，Bool 是 `reg name;`）；
   名字已经在端口表里的跳过（`output reg` 端口行自己就是声明）。`output reg` 端口由 `portLineSingle` 直接打。
2. **时钟/复位端口合成**：`has_seq` = 主域时钟块非空（或主域有断言）；为真且 `clk` 不是用户端口时追加
   `input wire <clockName>`。复位端口：只有当**主域**有 `*Init` 行（`collectInitLinesCd` 非空）且 `resetName`
   不是用户端口时才追加 `input wire <resetName>`。额外域由 `extraCdPortsVL` 追加 `<clk>`，
   **只有该域有 `*InitCd` 行时**才追加 `<reset>`。
3. **always 头**：`clockEdgeStr`（posedge/negedge 时钟）、`resetEdgeStr`（posedge/negedge 复位，按极性）；
   敏感表只在 `Async` 且（需要复位分支或有用户声明的 reset）时包含复位边；`Sync` 不含。
   `if (resetCond) begin <init 行> end else begin <clocked 行> end` 只在有 init 行时生成。
4. **clocked 行收集**：`collectClockLinesCd(es, cd, isMain)`——`regAssign`/`memWrite` 只属主域；
   `regAssignCd(cd)` 按 `cdEq` 匹配；`when` 节点在 `hasMainClocked(e)`（主域）或 `hasRegAssignCd(e,cd)`（额外域）
   为真时整棵收进来，再 `exprVL_proc` 递归打印（每个赋值带完整 flat 条件，打独立的 `if`）。
   行本身按 `list_reverse` 回到源序。
5. **过程式表达式**：`exprVL_proc` 对 `regAssign*` 打 `lhs <= rhs;`；对 `assign` 打阻塞 `lhs = rhs;`；
   对 `when` 打 `if (cond) begin ... end`（**没有 else**）；只有 `elseBody = Some` 时才重建 else-if 链，
   而生成树里 `when` 只在 `wrapWithWhenContext` 一处构造、`elseBody` 恒为 `None`。
6. **初值文本**：`collectInitLinesCd` 用 `exprVL(initVal)`，所以 `literal(3)` 打成**无宽十进制** `3`（探针 case 2）。
   复位值可以是任意表达式（`regInit(a + 1)` 这种也合法发射，但综合要求为常量）。

### 1.4 现有时序语义的“事实清单”（SeqCore 必须忠实复刻的几条）

- **无 else = hold**：`when` 分支外寄存器保持原值。这是 Verilog 寄存器语义，不是“未赋值 = 无所谓”。
- **块内 last-wins**：同一 always 块内对同一寄存器/同一位段的多条非阻塞赋值，源序最后一条生效。
- **reset 期间无初值寄存器 hold**：`if (reset) ... else ...` 的 reset 分支只列有初值的寄存器；
  其余寄存器在 reset 保持期间**不更新**（复位边沿与时钟边沿都一样）。
- **reset 端口存在 ⇔ 该域至少一个初值**：没有初值的域根本没有复位端口（探针 case 7：`clk2` 有、`rst2` 无）。
- **域独立**：每个域一个 always 块、自己的 clk/rst 端口；域间没有同步语义（CDC 是用户/库的事）。
- **部分写是真状态更新**：`r[0] := x`、`r.slice[2, 1] := y` 经 `pickAssign`（`isRegExpr` 穿透 bitsel/partsel）
  落成 `regAssign(bitsel/partsel(r,...), rhs)`，legacy 打 `r[0] <= x;` / `r[2:1] <= y;`（探针 case 9）。
- **同一 `Expr` 节点两种语义**：`assign` 在 LHS 是 reg 时进 `always @(*)` 阻塞赋值（compat），否则连续赋值。
  所以“哪些声明是 state”只能由 `regAssign*` 的存在判定。

### 1.5 探针观测（`examples/hdl_seq_core_probe.typort`，可复现）

命令与结果：

```text
$ target/debug/l13a.exe check examples/hdl_seq_core_probe.typort --full-prelude --json
verdict = "Ok"   error = ""   parse_errors = 0   [hdl] warnings = 0   (~6 s)
```

每个 case 打三行观测：`lowerTopTree` 的 Some/None、legacy Verilog、
以及 rfl 证明的核心路径回退相等性。**所有 rfl 证明都通过**（verdict=Ok）。
探针里另有 `Eq ...Ctl.supported false = rfl`（或 comb 的 true）证明拒绝发生在 builder 状态位。

| case | module | lowering | 关键观测（legacy 文本） |
|---|---|---|---|
| 0 | `seqProbeComb`（`y := a + b`） | **Some** | legacy `assign y = (a + b);`；核心路径出 `cv0` ANF 临时 wire |
| 1 | `seqProbeReg`（`output reg r`，无初值） | None | `always @(posedge clk) begin r <= a; end`；只有 `clk` 端口，**无 reset** |
| 2 | `seqProbeRegInit`（`init 3`，`r := a + 1`） | None | `always @(posedge clk or posedge reset)`；`if (reset) r <= 3; else r <= (a + 1);`（**初值无宽度**） |
| 3 | `seqProbeRegWhen`（`when en { r := a }`） | None | `always @(posedge clk) begin if (en) begin r <= a; end end`（**无 else**） |
| 4 | `seqProbeIfElse`（`when sel / otherwise`，`init 0`） | None | reset 分支里**两条独立 if**：`if (sel) ...` 与 `if (!sel) ...`，不是 if/else 链 |
| 5 | `seqProbeElseWhen`（`when en / elsewhen sel`） | None | 第二条的条件已折成 `sel && !en` |
| 6 | `seqProbeCounter`（`when en { when (r === 3) { r := 0 } otherwise { r := r + 1 } }`） | None | reset 分支里 `if ((r == 3) && en) r <= 0;` 与 `if (!(r == 3) && en) r <= (r + 1);`——**读取自己的状态** |
| 7 | `seqProbeCross`（`bufferCCUIntCd(a, 1, clk2/rst2)`） | None | 额外域块 `always @(posedge clk2) begin synced_sync <= a; end`；端口只有 `clk2`，**无 rst2** |
| 8 | `seqProbeRegNext`（`let d = regNext(a)`） | None | 隐式内部 reg `d`：`reg [3:0] d;` + `always @(posedge clk) d <= a;` + `assign q = d;` |
| 9 | `seqProbePart`（`r[0] := x` + `r.slice[2,1] := y`） | None | 同一 always 里 `r[0] <= x;` 与 `r[2:1] <= y;`——**部分位写** |
| 10 | `seqProbeMem`（`memUInt(4,4)` 写 + 异步读） | None | `reg [3:0] ram [0:3];` + `if (en) ram[addr] <= d;` + `assign out = ram[addr];` |

几条对设计最要紧的观测：

1. **gate 是二值的、没有中间态**：`lowerTopTree` 只给 `Some`/`None`；`None` 的 module 在
   `moduleTreeVLFromCore` 里**逐字**回到 legacy（探针用 `str_eq ... = true` 的 rfl 证明），
   没有“半核心”文本，也没有诊断。做 SeqCore 时建议**同时**给 `Option` 加显式的 “why unsupported” 诊断，
   否则用户看到的就是“和以前一样”。
2. **`when` 的 flat 条件顺序是 inner-first**：`(r == 3) && en`（探针 case 6）。
   实现 SeqCore 时直接**复用 tree 里的 cond**，不要重新推条件、也不要重建 if/else 链。
3. **`when/otherwise` 的两条 if 是互斥的**（`sel` / `!sel`），因此既可以看成“独立 if”，
   也可以看成“一个 mux 链”。SeqCore 的折叠对两种情况都给同一值（§2.4）。
4. **reset 与初值耦合**：没有初值的域没有复位端口（case 7）。SeqCore 的复位项必须按这个规则生成，
   不能凭空给一个域加 reset。
5. **部分写是常态 API**：`r[0] := x` / `r.slice[2,1] := y` 已经是一等语法（`examples/hdl/06-select-cat.typort`），
   次态方程必须能表达“只改一段、其余 hold”，不能只支持整寄存器写。

---

## 2. SeqCore 设计

### 2.1 边界：SeqCore 是什么、不是什么

```
CombCore  :  inputs ──────────────► outputs                   （denot: env → HVal）
SeqCore   :  inputs + state ──────► outputs                   （组合部分，同一个 CombCore 形状）
             state ──(next eq)────► state                       （时序部分，本文新增）
```

- **输入来源：`ModuleDef`（`name` / `cd` / `expr` / `expr_num`），不新增 builder 字段。**
  理由：切片需要的全部信息 legacy tree 已经带着——寄存器声明（含 init、含 Cd）、`regAssign`/`regAssignCd`、
  `when` 的**完整 flat 条件**、`bitsel/partsel` LHS、以及 `createMem/memWrite` 等可拒绝节点。
  `lowerSeqCore` 做一个**纯读取器**（`ModuleDef -> Option SeqCore`），因此：
  - **零 builder 改动**（不用给 `ModuleDef` 加字段、不用改 module 宏的常量、不用碰前向引用）；
  - 对“打印 IR”，SeqCore 是它的**语义解读**，而不是又一份并行记录——
    printer-core 设计 §1.1 抱怨的“两条记录无相互检查”在这个层上不存在；
  - 代价：只支持 tree 能表达的形态（例如部分写的下标必须是静态 `literal`；tcore LHS 视图要单独处理），
    不认识的形态必须 `None` 回退。

  备选方案（**推迟**）：builder 侧加 `SeqCtl`（并存 state/next map，像 `CoreCtl` 的对偶）。
  好处是部分写能保留结构化信息、层次能存子 SeqCore 快照；代价是 `ModuleDef` 加字段（所有 `ModuleDef.mk` 调用点
  和宏里写死的常量都要改）、`createSignalExpr`/when hooks 要加第二套调用、且 `SeqCtl` 类型必须定义在
  `createSignalExpr` 之前（前向引用约束）。切片 0/1 用不上这些收益。

- **state 变量的判据**：**被 `regAssign`/`regAssignCd` 驱动**的寄存器声明。
  一个 `createReg*` 声明如果只被 `assign` 驱动（compat `always @(*)` 的 HDV002 路径），它是**组合**语义
  （Verilog 里 `reg` 也可以是组合变量）；切片 0 直接 `None`（§6 风险 8）。
- **不为以下内容建模**（保持 `None` 回退）：mem、assert、blackbox、`instance`/`instanceWithPorts`、
  `inout`、Bundle/Stream 聚合（surface 展开后的除外）、`switch` 语句形态、`initial`/仿真初始化、
  Verilog-compat module（用户自己声明 `clk`/`reset` 并自己写 always 的形态）。

### 2.2 类型（Typort 草图；这是设计，不是已编译代码）

```typort
// 一个状态变量（寄存器声明 + 它的类型/方向/域/初值）
struct SeqReg {
    name: String
    ty: HType                 // hBool / hBits w / hSInt w（由声明形态映射，见下表）
    dir: SigDir               // dInternal：内部 reg；dOut：output reg（端口）
    cd: ClockDomain           // 声明域（无 Cd 的声明 = md.cd）
    init: Option[CoreBox]     // *Init 变体的初值；类型由 ty 给出（toCore[ty] 转出来）
}

// 一条次态方程（enabled/hold/partial 折叠之后的语义形态）
struct SeqNext {
    target: String
    ty: HType
    body: TExpr ty            // hold fallback 已显式写成 eVar q
    reset: Option[SeqReset]   // 该域没有复位（没有初值）时是 None
}

// 复位选择子：cond 是“有效复位”，value 是初值或 eVar q（无初值时 hold）。
// value 用 CoreBox 打包存在类型索引，消费时按 SeqNext.ty 解包；校验要求 box.ty = ty。
struct SeqReset {
    cond: TExpr hBool
    value: CoreBox
}

// 一个顺序 module
struct SeqCore {
    name: String
    cd: ClockDomain           // 主域（module 默认域）
    comb: CombCore            // 纯组合部分：sigs/defs；reg 名不在这里
    regs: List[SeqReg]
    next: List[SeqNext]       // 与 regs 一一对应
}
```

要点：

1. **`comb : CombCore` 但 reg 名不在 `comb.sigs` 里。** 组合 defs 可以 `eVar q` 读状态；
   求值时由 `seqEnv` 把 `eVar q` 路由到 state（§2.6），所以 `coreEvalQuery` 原样可用。
   校验要复用 `coreSigsWellFormed` / `coreDefsWellFormed` / `coreDefsTyped` / `coreAcyclicC`，
   但 `coreDefsRefsDeclared` 要换成“引用 ⊆ sigs ∪ reg 名”的 `seqDefsRefsDeclared`（§2.7 V3）。
2. **寄存器类型映射**（与 `coreRecordStmt` 对 wire 的映射一致）：

| 声明 | HType | 备注 |
|---|---|---|
| `createReg` / `createOutReg` / `createRegWidthCd(n,1,cd)` 等 1-bit 非 SInt | `hBool`（`createReg`/`createOutReg`）；`hBits 1`（width 形态） | 两者打印分别是 `reg name;` / `reg [0:0] name;`，语义相同 |
| `createRegWidth*` / `createRegWidthInit*` / `createRegWidthCd*` / `createOutRegWidth*` / `createOutRegWidthInit*`（非 SInt） | `hBits w` | legacy 分不清 Bits/UInt，SeqCore 同样只承诺 hBits |
| `createSIntRegWidth*` / `createSIntOutRegWidth*` | `hSInt w` | 打印 `reg signed [w-1:0]` / `output reg signed` |

3. **`init : Option[CoreBox]`**：`toCore[ty] initVal` 转出来；`CoreBox` 是带存在类型索引的打包，
   消费时用 `coreBoxAt[ty]` 取回。切片 0 要求 init 是**闭的 literal**（不允许读 input/state），
   这样 reset 后状态是常量、trace 定理有定义（§4.4）。
4. **`SeqNext.body` 已经包含当拍可组合的部分，`reset` 是独立字段而不是 body 里的 mux。**
   为什么不让 reset 留在 body：打印时必须把复位三目留在 always 体内（§3.4），独立字段让 printer
   不用“识别 TExpr 形状”；语义上 `next = if reset then value else body`，两者等价。

### 2.3 时钟域与复位描述

- `SeqCore.cd` 是主域（`md.cd`，即 module 的默认域或 `module m[cd]` 绑定的域）。
  额外域从 `regAssignCd` / `create*Cd` 节点收集，按 **(clockName, resetName)** 去重（与 `cdEq` 一致）。
- **复位存在性规则（忠实 legacy）**：域 `d` 有复位 ⇔ `d` 里**至少一个寄存器有初值**。
  该域每个寄存器的 `reset`：
  - 有初值的：`SeqReset.mk (rstEff d) initExpr`；
  - 无初值但同域有别的初值寄存器：`SeqReset.mk (rstEff d) (eVar q)`（reset 期间 hold，**必须显式**）；
  - 同域无初值：`reset = None`（该域不生成复位项，也没有复位端口）。
- `rstEff d`：`ActiveHigh → eVar d.resetName`；`ActiveLow → eNot (eVar d.resetName)`。
  printer 侧打印成 `reset` / `!reset`（§3.3）。
- **Sync vs Async 在 cycle 语义里是同一个方程**（都在时钟事件上采样复位）；区别只在
  (a) always 敏感表是否包含复位边，(b) **异步复位边本身是一个 event**（§4.4 的 `Rst d`）。
  `FallingEdge` 同理：只改变事件发生的时刻，不改变“采样什么”。
- **域身份检查**：同名 `clockName` 但 `resetName` / config / edge / polarity 不同的两个 `ClockDomain` 值，
  在 legacy 里会被 `collectClockCds`（按 clockName 去重）**静默合并**成一个块；
  SeqCore 校验直接拒绝（`None`），不让它变成静默错码（§6 风险 9）。
- **不允许**时钟/复位名字出现在值端口表里（compat），也不允许 comb defs / next body 读它们。

### 2.4 次态方程：从 tree 的赋值事件到 `SeqNext`

对每个 state 寄存器 `q`，`lowerSeqCore` 按**源序**收集它的时钟赋值事件：

```text
update(q)  ::= (clockDomain, enable : Option[TExpr hBool], hi, lo, value)
```

其中 `hi..lo` 由 LHS 决定：整寄存器 = `0..w-1`；`bitsel(r, i)` = `i..i`；`partsel(r, hi, lo)` = `hi..lo`。
`enable` 来自包住该语句的 `when` 节点的**完整 flat 条件**（没有 when 就是 `None`）。
`value` 是 RHS 按 LHS 宽度类型转换出来的 TExpr（整寄存器 = `q.ty`；位选 = `hBool`；片选 = `hBits (hi-lo+1)`）。

**折叠（必须显式写 hold）**：

```text
apply(cur, u) = match u.enable {
    None    => (整宽写: u.value ; 部分写: bitsWrite(cur, u.hi, u.lo, u.value))
    Some(en) => eMux en (同上) cur          // 未使能 ⇒ 保持 cur
}
body(q) = foldl (λ cur u. apply(cur, u)) (eVar q) (updates(q))     // 源序；后写的在外层
```

- **为什么 fallback 必须是 `eVar q`**：Verilog 里未执行的寄存器赋值 = 保持。漏掉 fallback 会把
  “使能为 0 时不变” 静默改成 “使能为 0 时清零/变成上一条的值”，是这类 lowering 里最危险的一类错。
- **为什么 `foldl`（后写在外层）而不是 `foldr`**：同一 always 块内多条非阻塞赋值，**源序最后一条生效**
  （NBA 按顺序更新左值）。`when/otherwise` 的条件由构造互斥（`!prev`），两种方向结果相同；
  但两个**独立**的 `when` 可以同时为真，此时只能按 last-wins。
- **为什么不需要布尔完备性**：`when/otherwise` 的条件是 `andCond`/`negatePrev` 折出来的 flat 条件，
  互斥性由构造保证；fold 本身对任意条件都有定义（fallback 兜底）。所以既不要证 `c ∨ ¬c`，
  也不要把条件“简化”成 if/else——原样保留 tree 的条件，证明和实现都更稳。

**`bitsWrite`（部分写的位手术）**：

```text
bitsWrite(cur : hBits w, hi, lo, v : hBits (hi-lo+1)) : hBits w =
    concat3( slice(cur, w-1, hi+1), v, slice(cur, lo-1, 0) )
// 零宽的部分直接省略（hi+1 == w / lo == 0）；1-bit 的 v 用 eWord1 折成 hBits 1。
```

`hi/lo` 必须是**静态 Nat**（tree 里 `bitsel/partsel` 的下标是 `Expr`，通常 `literal(n)`；
非 `literal` 的索引一律 `None` 回退）。拼接的宽度等式在具体 Nat 上归约，切片 0 用不到；
切片 2 才做部分写。

**复位折到独立字段**：

```text
reset(q) = match 域(q) 有初值 {
    false => None                                     // 该域没有复位端口
    true  => Some (SeqReset.mk (rstEff 域(q)) (初值 或 eVar q))
}
```

其中 `rstEff = eVar resetName`（ActiveHigh）或 `eNot (eVar resetName)`（ActiveLow）；
无初值的寄存器在同域有复位时写 `eVar q`（**reset 期间 hold**，不是“清零”）。
语义上的完整方程是 `next(q) = match reset { None => body ; Some r => eMux r.cond r.value body }`。

#### 2.4.1 三个 worked example（对应探针 case）

**A. 无条件 + 初值（探针 case 2）**：`output reg r = UInt[4] init 3; r := a + 1`

```text
updates(r) = [(mainCd, None, 3,0, eUBin[4](ubAdd, eVar "a", eBitsLit 4 [0,0,0,1]) )]
body(r)    = foldl apply (eVar r) updates = eBitsLit 4 (a + 1 bits)   // 整宽无条件 ⇒ cur 被覆盖
reset(r)   = Some (rstEff mainCd, eBitsLit 4 (natToBits 3))
next(r)    = eMux (eVar "reset") (4'd3) (eUBin[4](ubAdd, a, 1))
```

**B. when 使能（探针 case 3 的 init 版本）**：`init 0; when en { q := d }`

```text
updates(q) = [(mainCd, Some (eVar "en"), 3,0, eVar "d")]
body(q)    = eMux (eVar "en") (eVar "d") (eVar "q")            // 不使能 ⇒ hold
reset(q)   = Some (eVar "reset", 4'd0)
next(q)    = reset ? 4'd0 : (en ? d : q)
```

legacy 文本是 `if (reset) q <= 0; else if (en) q <= d;`（**无 else**）。两者在复位/时钟事件上逐点相等：
reset 时三目取 0；非 reset 且 en 取 d；非 reset 且 !en 两边都保持。

**C. 计数器（探针 case 6）**：`when en { when (r === 3) { r := 0 } otherwise { r := r + 1 } }`

探针实测两条 flat 条件是 `(r == 3) && en` 与 `!(r == 3) && en`（inner-first）。令
`c1 = eAnd(eEq(eVar r, 3), eVar en)`、`c2 = eAnd(eNot(eEq(eVar r, 3)), eVar en)`，则

```text
updates(r) = [(main, Some c1, 3,0, 0), (main, Some c2, 3,0, r+1)]
body(r)    = c2 ? (r+1) : (c1 ? 0 : r)      // 源序后写在外层
next(r)    = reset ? 0 : body
```

legacy 的 else 分支是 `if (c1) r <= 0; if (c2) r <= r+1;`。因为 `c1/c2` 互斥，
`c2 ? (r+1) : (c1 ? 0 : r)` 与它同值；即使不互斥，last-wins 也一致。

### 2.5 组合部分

- **来源**：tree 里的 `assign(lhs, rhs)`（LHS 非寄存器）→ `toCore[ty]`，按 CombCore 的规则组成
  `comb.sigs` / `comb.defs`。这与 `coreRecordStmt` 对纯组合 module 的规则**同构**，只是重新从 `md.expr` 读
  （因为含 reg 的 module 的 `md.core` 已经是 `supported=false`，不能直接用）。
- **重复驱动**：切片 0 对同一目标的多条 `assign` 一律 `None`（Verilog 连续赋值多驱动是 x，
  而 CombCore 的 map 折叠是 last-wins——两边语义不一致，不猜）。
- **when 包住的组合赋值暂不支持**（§2.1 / §6 风险 10）：flat 条件在 tree 里已经丢失链的归属，
  仅凭条件无法重建“缺省路径是 latch 还是组合”。策略：见到 `when(_, assign(...), _)` 就 `None`。
  同理，`createReg*` 只被 `assign` 驱动的 compat 形态也 `None`。
- **寄存器名不在 `comb.sigs`**：组合 defs 读状态就是 `eVar q`；校验时用“引用 ⊆ sigs ∪ reg 名”的规则
  （§2.7 V3）。求值时 `seqEnv` 把 `eVar q` 路由到 state（§2.6）。
- **output reg**：不在 `comb.sigs` 里，是 `SeqReg(dir=dOut)`；它的端口值 = 该寄存器当前状态。
  其余 `dOut` 信号仍是普通 def（组合输出）。

### 2.6 语义（step / reset / out）

```typort
def SeqState: Type 0 = (t: HType) -> String -> HVal t

// 组合求值的环境：寄存器名读 state，其余名字读输入 env。
def seqEnv(S: SeqCore, st: SeqState, env: CoreEnv): CoreEnv =
    t => n => match seqRegName S.regs n {
        case true  => st t n
        case false => env t n
    }

// 一条 TExpr（组合 def / 次态 body / 复位值）在 (state, inputs) 下的值。
def seqEval[t: HType](S: SeqCore, st: SeqState, env: CoreEnv, e: TExpr t): HVal t =
    coreEvalQuery S.comb (seqEnv S st env) (qExpr e)

// 一拍（时钟事件）：每个寄存器用自己折叠好的 body 在 PRE-STATE 里同时求值。
def seqStep(S: SeqCore, st: SeqState, env: CoreEnv): SeqState =
    t => n => match seqFindReg S.regs n {
        case None => st t n
        case Some(r) => match hTypeDecEq r.ty t {
            case yes(h) => castHVal[r.ty, t] h (seqNextValue S st env r)
            case no(_)  => st t n
        }
    }

// 异步复位事件：有初值 ⇒ 初值，无初值 ⇒ 保持。
def seqReset(S: SeqCore, st: SeqState): SeqState =
    t => n => match seqFindReg S.regs n {
        case None => st t n
        case Some(r) => match r.init {
            case None => st t n
            case Some(box) => match coreBoxAt[r.ty] box {
                case None => st t n
                case Some(v) => match hTypeDecEq r.ty t {
                    case yes(h) => castHVal[r.ty, t] h (initVal r v)   // 闭初值：与 state/env 无关
                    case no(_)  => st t n
                }
            }
        }
    }

// 输出（组合输出用 def；output reg 用 state）。
def seqOut[t: HType](S: SeqCore, st: SeqState, env: CoreEnv, name: String): Option[HVal t]
```


**`seqStep` 是 PRE-STATE 求值**：所有 RHS 都在同一个 `(st, env)` 里算，正是非阻塞赋值
（`<=`）的语义。如果打印成阻塞赋值，后写的表达式会看到前面写后的值——语义就变了（§3.2）。

**`seqEval` 复用 `coreEvalQuery`**：`eVar q` 不在 `comb.defs` 里，于是落到 `seqEnv` 的 state 分支；
组合信号照旧走 defs；input 照旧走 env。没有任何新的求值器要证。

**类型化取值**用 `hTypeDecEq` + `castHVal`（与 `coreOut` 同一套 plumbing）。
`seqFindReg` 找不到名字时返回原 state（总函数，非寄存器名对 state 无意义）。

**`seqReset` 与 `seqStep` 在 `rst=1` 下的一致性**是要证的引理（S7），不是定义相等——
但 `next(q)` 的复位选择子让两者在语义上都是“初值或 hold”。

### 2.7 `ValidSeqCore`（定理前提，printer 入口自己校验）

不能假定 legacy 检查器（`checkModuleTreeAll`）已经保住了下面每一条；printer 入口要自己做一次有界校验。
切片 0 的清单：

| # | 条件 | 为什么需要 |
|---|---|---|
| V1 | reg 名互不重复，且与 `comb.sigs` 名字不相交 | 同名会让 state/输入/内部 wire 混淆 |
| V2 | `next` 中每个 target 恰是 `regs` 里一个寄存器、类型相等、regs 每个都有 next | 缺一条方程 = 隐式 hold/未定义；多一条 = 无主 |
| V3 | 组合部分：sigs well-formed / defs well-formed / defs typed / **refs ⊆ sigs ∪ reg 名** / acyclic / （切片 0 无 insts） | 复用 CombCore 的校验，只放宽“引用”一条 |
| V4 | 每条 body 的 TExpr 可被 printer 的 ANF 接受（`coreVAnf` 返回 `Some`）；所有宽度大于等于 1 | 否则 `None` 回退，绝不发半截文本 |
| V5 | 每个寄存器的所有 update 的域等于它的声明域（`regAssign` 即 md.cd；`regAssignCd(cd)` 即 cd） | 域混用会让“哪拍更新”无定义 |
| V6 | `clockName` / `resetName` 不在值端口表里、彼此不相等；comb defs / body 不读它们 | compat 形态/自引用时钟不在切片 |
| V7 | 域按 (clockName, resetName) 去重；同名不同 reset/config 的两个域值回退 | 旧 collector 按 clockName 静默合并（§6 风险 9） |
| V8 | 每个 reg 至少一条 update（不允许未驱动 state） | 未驱动寄存器在 Verilog 里是 x，2-state 模型不承诺 |
| V9 | 切片 0：`init` 全部存在且是**闭 literal**；没有 `*Cd` 寄存器；只有一个域；无 when；hBits only | 让 trace 定理从 reset 状态起步（§5） |
| V10 | 没有 mem / memWrite / assert / instance / inout / 不认识的节点 | 切片外 |
| V11 | 打印用的临时名（`cv<k>`）不与任何用户 sig/reg 名冲突 | 防静默重名；实现上先 ANF 一遍收集临时名，冲突则回退 |
| V12 | 所有 update 的 `value` 宽度 = `hi-lo+1`，`lo ≤ hi < w` | 位手术前提 |

---

## 3. 打印规则（canonical form）

### 3.1 目标形态

一个含寄存器的 module 打成：

```verilog
module m (
  input  wire [3:0] a,
  output reg  [3:0] r,
  input  wire       clk,
  input  wire       reset
);
  wire [3:0] cv0;
  assign cv0 = ($unsigned(a) + $unsigned(4'd1));
  always @(posedge clk or posedge reset) begin
    r <= (reset ? 4'd3 : cv0);
  end
endmodule
```

与 legacy 的差异（以探针 case 2 对照）：

```verilog
// legacy（moduleTreeVL）
always @(posedge clk or posedge reset) begin
  if (reset) begin
    r <= 3;                 // 初值无宽度
  end else begin
    r <= (a + 1);           // 内联表达式
  end
end
```

canonical form 的三个决定：

1. **每个寄存器一条赋值**，RHS 顶层是复位三目；**不再有 if/else 结构**（结构化的等价形态是可选渲染，§3.6）。
   这样 `step` 的每个寄存器值就是“一条表达式在 pre-state 的求值”，定理不需要 statement 级的 if 语义。
2. **复位三目留在 always 体内**（不 ANF 到 wire），理由见 §3.4。
3. **body 用 `coreVAnf` 在 always 外 ANF**（临时 wire `cv<k>`，与 comb printer 同名规则），
   让 always 体内只有“同宽原子的三目选择”。这是 comb printer §2.2.1 的 context-sealing 不变量
   在时序侧的对应：**赋值上下文宽度 = 寄存器宽度，所有 context-determined 子式都已经封在等宽 wire 上**。

### 3.2 ANF、nonblocking 与类型纪律

```text
组合 defs:       coreVAnf(rhs) → (decls + assign 行, atom)        // 沿用现有 printer
次态 body:       coreVAnf(body) → (decls + assign 行, atom)       // 可能读 eVar q（合法：wire 可读 reg）
初值:            切片 0 要求 literal atom（eBitsLit/eBool/eSIntLit）
always 行:       q <= (rst ? initAtom : bodyAtom);
```

- **临时名计数器跨 comb defs 与所有 next body 连续**（`cv0, cv1, ...` 全局递增，避免同名）。
  实现顺序：先打 comb defs（`coreVDefs`，返回下一个 k），再逐条 next 打 body；
  也可以反过来——定理不依赖顺序，但文本要稳定（建议固定为“comb 先、reg 按 `regs` 序”）。
- **所有状态更新必须 `<=`（nonblocking）**。阻塞赋值会让后写的 RHS 看到前面已经更新的寄存器值，
  与 `seqStep` 的 pre-state 语义不同；也会把“独立寄存器并行更新”变成顺序依赖。
  always 体内**不出现**阻塞赋值（切片 0 也没有组合 always）。
- **ANF 是逐节点的 context 隔离**：`coreVAnf` 对每个非原子节点建一条与 `t` 同宽的 wire（见 `docs/hdl-typed-core-design.md` §38.1），
  所以 `q <= (rst ? init : atom)` 里三相的宽度都恰好是 `|ty|`，没有隐藏的 Verilog context 扩位。
  `rst` 是 1-bit，三目条件合法。
- **`hSInt` 的原子**：与 comb printer 一致，`wire signed [w-1:0]` 的临时/寄存器直接按 signed 解释；
  `eSIntToBits` 等跨 kind 转换在 `coreVAnf` 里已经显式 `$unsigned`。
- **初值必须是 sized literal**（`4'd3`），不用 legacy 的无宽十进制 `3`。两者在“赋给 w 位 LHS”的
  上下文里位模式相同（`natToBits` 截断 = Verilog 截断），但 sized 形式不依赖上下文规则，
  也让“宽度 ≥ 1 / 可打印”检查更直接。

### 3.3 端口 / 声明 / always 头

渲染语法沿用 Verilog-2001 的 `always @(<edge> clk [or <edge> rst]) begin ... end`（与 legacy 及
comb printer 的目标子集一致）。SystemVerilog 的 `always_ff @(...)` 是**同一块的等价语法变体**，
只是把“时序块”的约束显式化；要切到 `always_ff` 需要单独一层语法/语义桥（算在 S8 的文字层），
不改变本文的任何语义规则。

| 元素 | 文本 | 备注 |
|---|---|---|
| `dIn` comb sig | `input wire [w-1:0] name`（`hBool` 是 `input wire name`） | 顺序 = `comb.sigs` |
| `dOut` comb sig | `output wire ...` | 组合输出 |
| `dInternal` comb sig | `wire ...` | 组合内部 |
| `dOut` reg | `output reg [w-1:0] name`（SInt 加 `signed`，`hBits 1` 用 `[0:0]`） | 端口值 = state |
| `dInternal` reg | `reg [w-1:0] name;`（Bool `reg name;`，SInt `reg signed ...`） | |
| 时钟端口 | 每个有寄存器的域一条 `input wire <clockName>` | 主域也照样合成（不是用户声明的） |
| 复位端口 | 该域至少一个初值寄存器时 `input wire <resetName>` | 无初值域没有复位端口（探针 case 7） |
| always 头 | `always @(<edge> <clk>)`；`Async` 且有复位时 `always @(<edge> <clk> or <rstEdge> <rst>)` | `edge`：RisingEdge→`posedge`，FallingEdge→`negedge`；`rstEdge` 按极性 |
| 复位条件 | ActiveHigh → `reset`；ActiveLow → `!reset` | 与 `rstEff` 一致 |
| 有初值 | `name <= (<rstCond> ? <initAtom> : <bodyAtom>);` | |
| 无初值（同域有复位） | `name <= (<rstCond> ? name : <bodyAtom>);` | reset 期间 hold |
| 无复位 | `name <= <bodyAtom>;` | 该域没有初值 |
| 组合赋值 | `assign name = <atom>;` | 沿用 comb printer |
| 实例 | 切片 0 无 | 层次见 §5/§6 |

顺序：端口（先 comb sigs、再 clocks/resets；实际顺序可固定成“input/output 交替不必须”，但要确定性）→
wire/reg 声明 → 连续赋值 → always 块（主域第一，额外域按首次出现序）→ 实例（无）。
寄存器在 `always` 里的行序 = `regs` 源序；**同一寄存器只有一条行**。

### 3.4 为什么复位三目不能 ANF 到 always 外（异步复位 delta race）

一个**看起来**更整齐、实际不等价的写法：

```verilog
assign t = (reset ? 4'd3 : cv0);
always @(posedge clk or posedge reset) q <= t;
```

在 `reset` 的**上升沿**（异步复位的触发事件），`always` 和连续赋值 `t` 会在同一时间步被触发；
IEEE 1364 不保证两者的执行顺序。`always` 体内 `reset` 已是新值 1，但它若先执行，读到的 `t` 还是
**复位边到来之前**（`reset=0` 时）算出的旧值 `cv0`，于是 `q <= cv0`——复位值被吞掉。
正确的写法把选择放在事件体内部：

```verilog
always @(posedge clk or posedge reset) q <= (reset ? 4'd3 : cv0);
```

此时 `reset` 是触发信号，事件体里 `reset` 已是新值 1，三目必然选 `4'd3`；`cv0` 的旧/新与结果无关。
同理 `if (reset) q <= 4'd3; else q <= cv0;` 也与三目在每个 always 事件上逐点相等（对 `reset` 分情况）。

这条与 §3.2 的 context-sealing 不冲突：ANF 封的是**表达式宽度上下文**；复位选择是**事件上下文**，
必须留在 always 体内。实现时 `SeqNext.reset` 是独立字段（§2.2），printer 不做“形状识别”。

### 3.5 多个时钟域

- 每域一个 `always` 块，块里只放该域的寄存器；主域第一，额外域按首次出现的源序。
- 每个域自己的 `clockName/resetName/edge/polarity/config`；`Sync` 域没有复位边。
- 域间**没有**同步/顺序语义：`step` 对多域要按事件索引（§4.4）；单域切片先做。
- 端口去重：一个 `ClockDomain` 值一个 clk 端口；复位按“该域有初值”决定。
- 旧 collector 的坑（§6 风险 9）：`when` 里同时含主域与 Cd 赋值时，legacy 可能把整棵 `when` 发进**两个**块。
  SeqCore 的 per-assignment 模型在结构上没有这个问题（每条 update 自带域），但**源级**不鼓励这种写法。

### 3.6 可选的结构化渲染（if/else、逐使能 if）

为了可读性和 golden 接近，可以额外提供：

```verilog
always @(posedge clk or posedge reset) begin
  if (reset) begin
    q <= 4'd0;
  end else begin
    if (en) q <= d;
  end
end
```

它需要两条**额外**的语义引理（不在 canonical form 的证明路径上）：

- **E1（no-else = hold）**：`if (c) q <= v;`（无 else）在事件上等价于 `q <= c ? v : q;`；
- **E2（源序 last-wins）**：同一 always 里对同一寄存器的多条 `if` 赋值按源序 last-wins，
  等价于 §2.4 的 `foldl`。

这两条都是真实 Verilog 语义、可以证明，但会让证明多一层 statement 语义。建议 canonical form 先落地，
结构化渲染作为**独立开关 + 独立 golden**，且必须带 E1/E2 的证明或明确标记为未证。

### 3.7 命名、Printable 与文字层

- **α-renaming `ρ`**：与 comb printer §2.2.3 相同，printer 输出里的用户名字应满足单射、合法标识符、
  避开临时名/关键字/时钟复位名。切片 0 的实现可以简单做：先跑一遍 ANF 得到临时名列表，
  如果任何用户 sig/reg 名等于其中某个名字则 `None` 回退（而不是改名）。
- **PrintableSeqCore** 前提（§2.7 V4/V9/V11/V12）：所有 body 可 ANF、宽度 ≥ 1、初值是 sized literal、
  临时名不撞名。失败就 `None` + 显式诊断（不要静默“差不多”）。
- **文字层信任**：`printSeq : SeqCore -> String` 与 `⟦·⟧` 的关系仍要先有“发射子集 ↔ VModule AST”的
  语法忠实性（printer-core 设计 §3.4 的 N8）。本稿的定理全部只谈 `VSeqModule` AST；
  在 N8 证出来之前，printer 继续是**信任基**，Verilator 差分只能当经验验证。

---

## 4. 保持性定理草图

### 4.1 打印出来的虚拟 module（`VSeqModule`）与它的语义

定理不谈 `String`，只谈 printer 产出的**AST**（与 comb printer 设计 §3.1/§3.4 一致）：

```text
VSeqModule = { name; ports; decls; assigns : List[(name, VExpr ty)]; blocks : List[VAlways] }
VAlways    = { clockName; clockEdge;                    // posedge / negedge
               reset : Option[(resetName, resetEdge, VExpr hBool)];   // resetEdge 只在 Async 出现
               updates : List[(regName, VExpr ty)] }    // 每寄存器一条；RHS 是（可嵌套的）三目
```

`VExpr(t)` 与 `veval` 直接沿用 `docs/hdl-printer-core-design.md` §2.2/§3.1 的定义（带 context 的求值、
ANF 封好的 atom 纪律）；本节只是把“模块层”从组合网络换成**状态更新网络**。

```text
-- VModule 语义：一拍 = 每个 always 块里所有 updates 同时用 pre-state 求值
vstep M st env = λ t n. match findUpdate (all blocks of M) n {
    None   => st t n
    Some(u)=> cast (veval (u.rhs) (st, env)) (declTy u) t
}
vout M st env o = 组合 def 或 reg 的 state（out-reg）
```

注意 `vstep` 的“同时”来自 `<=`：所有 RHS 都在**同一个** `(st, env)` 里求值，之后再一起更新。

### 4.2 主定理

```text
Theorem seq_step_preservation (S : SeqCore) :
  ValidSeqCore S -> PrintableSeqCore S ->
  forall (st : SeqState) (env : CoreEnv),
  vstep (printSeq S) st env = seqStep S st env

Theorem seq_reset_preservation (S : SeqCore) (d : ClockDomain) :
  ValidSeqCore S -> PrintableSeqCore S ->
  d 是 S 的 Async 域且 d 有复位 ->
  forall (st : SeqState),
  vreset (printSeq S) d st = seqReset S st

-- vreset = 该域的 always 块在 rst_d = true 时的那次事件求值（初值是闭常量，所以不需要 env）

Theorem seq_out_preservation (S : SeqCore) :
  ... vout (printSeq S) st env o = seqOut S st env o
```

`seqNextValue`（单寄存器）是主定理的核心：

```text
Lemma next_value_lemma (r : SeqReg) :
  veval (rhsOf (printSeq S) r) (st, env) = seqNextValue S st env r
```
其中 `seqNextValue = match reset { None => seqEval body ; Some z => if seqEval z.cond then seqEval z.value else seqEval body }`。

### 4.3 引理清单（证明分解）

| 引理 | 内容 | 依赖 / 状态 |
|---|---|---|
| **S1** | 表达式层 ANF 保持：`veval (coreVAnf e) (st,env) = seqEval e (st,env)`；`eVar q` 的 atom 值 = `st q` | comb printer 的 `L-c`/N1 的直接扩展；**在 comb printer 的表达式引理证出来之前是未证前提** |
| **S2** | 三目：`veval (c ? a : b)` = if `veval c` then `veval a` else `veval b`（分支同 `t`） | VExpr 三目语义 + 分支同宽 |
| **S3** | 使能折叠：`veval (foldl apply (eVar q) us)` = `foldl (λacc (en,v). if en then v else acc) (st q) us` | 对 us 归纳；每步用 S2 与 S1 |
| **S4** | 部分写：`veval (bitsWrite cur hi lo v)` = `bitsUpdate (bits of cur) hi lo (bits of v)` | eSlice/eConcat 引理 + 具体 Nat 的宽度归一化（切片 2） |
| **S5** | 组合 defs 的 DAG 解：打印的 `assign` 网络在 pre-state 里有唯一解，且 = `coreEvalQuery` 的结果 | comb printer 模块层（N5）；seq 只把 reg 名当环境 |
| **S6** | always 同时性：n 条 `<=` 的块 = 同一 pre-state 求值后一起更新 | VAlways 语义定义 + IEEE `<=` 信任基 |
| **S7** | 异步复位事件：敏感表含复位边时，`rst=1` 的 always 事件 = `seqReset` | S2 + reset 字段；要求 `clockDomain.config=Async` 且该域有初值 |
| **S8** | 文字层：`render` 是 `VSeqModule` 的忠实语法编码（`parseV (render m) = Some m`） | **未证**，与 comb printer N8 同档的信任基 |

证明顺序：`S1` → `S2` → `S3`（单寄存器方程）→ `S5`（组合网络）→ `S6`/`S7`（块/事件）→ 模块层；
`S8` 永远最后、且可以先不做（只声称 AST 层）。

### 4.4 多周期（trace）需要什么

单拍定理不够：**异步复位可以在两个时钟边之间发生**，`step`（时钟事件）与 `reset`（复位事件）是两类事件。
所以 trace 陈述要用事件序列：

```text
Event   = evClk (d : Domain) | evRst (d : Domain)        -- evRst 只对 Async 域且该域有复位存在
run M   = λ evs st0. foldl (λ st ev. stepOf ev M st envAt ev) st0 evs

Theorem seq_trace_preservation :
  ValidSeqCore S -> PrintableSeqCore S ->
  forall evs st0,
  run (printSeq S) evs st0 = run S evs st0
```

前提/约定：

1. **事件词表**：`evClk d` 对每域；`evRst d` 只在 `Async` 且该域有复位时出现。`Sync` 域的复位只在 `evClk` 采样。
   事件序列里“复位保持期间”的语义由环境（`rst=1`）决定，不由重复的 `evRst` 表达。
2. **环境序列**：每个事件带当时的输入值；两边用同一序列。
3. **初始状态**：trace-from-reset 陈述要求所有寄存器有初值（切片 0），`st0 = seqReset`；
   任意 `st0` 的陈述对 2-state 模型成立，但不承诺真实上电（未初始化寄存器在 Verilog 里是 x）。
4. **多域独立**：`evClk d1` 与 `evClk d2` 之间没有顺序/同步承诺；`run` 是状态乘积上的独立折叠。
   任何跨域关系（CDC、metastability）都**不在**定理里。
5. **输出 trace**：`map (seqOut st_i env_i) states` 逐拍相等，由单拍 out 引理直接得到。

### 4.5 定理**不**覆盖什么（信任基清单）

- **文字层**：`render`→`String`→真实 Verilog 的 parse 与 IEEE 事件语义（S8 未证前 printer 是信任基）。
- **4-state**：x/z 不建模；除零/越界/未初始化寄存器与 comb printer 同样的 2-state 限制。
- **时间/物理**：时钟是抽象事件，不含 setup/hold、glitch、时钟树、功耗、异步复位释放的亚稳态。
- **多域交互**：CDC/同步器（`bufferCC*` 等）的“跨域正确性”本来就不是本定理能说的；它们只能逐域看。
- **mem / assert / blackbox / 层次**：切片外（§5/§6）；`designVL`/manifest/`hdl-check` 仍读 legacy tree，不受本定理影响。
- **legacy 文本**：定理只谈 SeqCore 的新打印；`moduleTreeVL` 的旧文本继续原样输出（回退路径不声称保持性）。

---

## 5. 最小切片与分阶段计划

### 5.1 可接受的第一切片（Seq-0）

**只做这些：**

- 单时钟域：`md.cd`（module 默认域或 `module m[cd]` 绑定的域），要求 `Async / RisingEdge / ActiveHigh`；
- 只有 hBits 寄存器，且**每个都有 literal 初值**（`createRegWidthInit`；不允许 `createReg` / `createSIntReg*`）；
- 每个寄存器正好一条**无条件全宽** `regAssign`（没有 `when`；部分写不做）；
- 组合部分：只有无 when 的 `assign`（wire/输出），可用 `coreVAnf` 打印；
- 无 `*Cd`、无 mem/assert/instance/inout/compat、无 `initial`；
- 打印 canonical form（§3.1）；新增 API `moduleTreeVLFromSeqCore`（`None` → 旧 `moduleTreeVL`）；
- 不替换现有 printer，不改任何 golden。

**为什么这条切片值得先做：** 它覆盖 `regBasic` / `regInitNat` / `regNext` 这类最常见形态，
而且它已经引入本文两个最关键的语义决定（**显式 hold fallback** 与 **复位三目留在事件体内**），
却在证明上不依赖 when 折叠、部分写、多域。

**验收（建议）：**

1. `l13a check examples/hdl_seq_core_probe.typort --full-prelude --json` → `verdict=Ok`（已有）；
2. 新 example（lead 定名/gate）里对一个 4-bit 寄存器 module：`SeqCore` 的 `body`/`reset` 与 legacy 文本
   的 rfl 语义合同（`Eq (seqStep ... ) (expected ...) = rfl`，具体宽度可归约）；
3. `str_eq (moduleTreeVLFromSeqCore m) <期望文本> = true` 的 golden 断言（具体文本可 rfl）；
4. 回退用例：一个含 `when`/`mem` 的 module 必须逐字回到 legacy（`str_eq = true` 的 rfl 证明）。

### 5.2 分阶段（在 Seq-0 之后）

| 阶段 | 内容 | 依赖/验收 |
|---|---|---|
| S5-P1 | `SeqCore` 类型 + `lowerSeqCore` + `seqVL` + `moduleTreeVLFromSeqCore`（Seq-0） | 新增 prelude 文件（§5.3）+ 新 API；旧文本不变；Seq-0 验收 1-4 |
| S5-P2 | `when` 使能折叠（Seq-1）：flat 条件 → update 列表 → `foldl` + hold fallback；hBool 寄存器； | S3 引理；worked examples（§2.4.1 B/C）；新 golden |
| S5-P3 | 部分写（bitsel/partsel，静态下标）+ SInt 寄存器 + out-reg 全覆盖 + 无初值/hold-through-reset | S4 引理；V12；reset 存在性规则 |
| S5-P4 | 多域（Cd 声明/赋值、端口合成、`when`+Cd 的源级限制）+ 事件索引 step/reset + trace 定理 | §4.4；V5/V7；golden |
| S5-P5 | mem（数组 state）、层次（子 SeqCore 快照）、assert/blackbox；或者明确宣布永远不在定理内 | 子 core 快照需要 builder 改动或 registry 走查（§6 风险 12） |
| S5-P6 | gate + 诊断：`Some` 走核心打印，`None` 退回 legacy 并给出**原因**；逐步换 golden；旧 API 保留 | 只有新路径全绿才动默认输出 |

### 5.3 代码落点与新增 API（建议）

- 新文件 `src/prelude/hdl/hdl-seq-core.typort`，**追加在 `hdl-core-sem` 之后**（`PRELUDE_HDL` 末尾）。
  它要用 `CombCore`/校验/`coreEvalQuery`/`coreVAnf`，这些都在 core-sem 里定义；
  两引擎共用这份 prelude 表，所以文件里的 **def 不许用 `String + String`**（Reference 兼容），
  字符串拼接一律 `string_concat`/`cvCat*`/`str_join`。
- 新增（**全部是 additive**）：

```text
def lowerSeqCore(md : ModuleDef) : Option SeqCore
def seqVL(S : SeqCore) : Option String
def moduleTreeVLFromSeqCore(t : ModuleTree) : String     // None -> moduleTreeVL(t)
```

- 不在本切片：改 `moduleTreeVL` 的默认行为、改 `hdl-check`、改 `PRELUDE_HDL` 顺序（除追加新文件）。
- 如果后续要层次/部分写的结构化信息，再考虑 builder 侧 `SeqCtl`（§2.1 的备选），
  那需要给 `ModuleDef` 加字段并同步所有 `ModuleDef.mk` 调用点（与 `CoreCtl` 当年同样的迁移成本）。

### 5.4 在声称“保持性”之前必须证明的东西

1. **S1**（表达式 ANF 保持，含 `eVar q`）：可以先复用 comb printer 的 `L-c` 证明；它没证完之前，
   SeqCore 继承 comb printer 的“更高置信度但未证”的状态，**不能**写“已证”。
2. **S3**（foldl + hold fallback）与 **S2**（三目）：这两条是本设计真正新增的语义，必须单独证。
3. **S6/S7**（always 同时性 + 异步复位事件）：要先把 VAlways 的语义定下来，再对 `<=`/敏感表做假设。
4. **ValidSeqCore → Print 的前提**（V1-V12）：printer 入口自己校验，不能依赖 `checkModuleTreeAll`。
5. **S8** 文字层：证出来之前，printer 是信任基；不能把 Verilator 差分当证明。

明确**不做**的声称：legacy 文本的保持性、未初始化寄存器的上电行为、CDC 正确性、真实时序收敛。

---

## 6. 风险清单（按后果排序）

| # | 风险 | 后果 | 对策 |
|---|---|---|---|
| 1 | **hold fallback 漏写** | 使能为 0 时寄存器被静默改值（行为级错，仿真未必立刻炸） | `body = foldl apply (eVar q)` 写死在 lowering 里；S3 引理；example 钉一个 `when` 保持的 rfl 合同 |
| 2 | **无初值寄存器的 reset 语义** | 误写成“复位清零”或“reset 时也更新 body” | `reset` 独立字段：无初值但同域有复位 ⇒ `rst ? eVar q : body`；整域无初值 ⇒ 无复位项/无复位端口 |
| 3 | **复位三目被 ANF 到 always 外** | 异步复位边 delta race，复位值被旧 body 吞掉（§3.4） | printer 只把 body ANF；`reset` 三目留在 always 行；golden 断言 `always @(... ) begin ... <= (` 形状 |
| 4 | **折叠方向错（foldr vs foldl）** | 两条独立 when 同时为真时优先级反了 | 明确 last-wins：后写在外层；S3 的归纳陈述按源序 |
| 5 | **重新推导/简化 when 条件** | `when/otherwise` 的互斥依赖 `!prev` 构造；重建 if/else 需要 `c ∨ ¬c`，会引入不必要的证明负担，且容易和 tree 的 flat 条件不一致 | 原样复用 tree 的 cond；不简化；`when(literal 1)`（FSM 默认赋值）当普通 enable 处理 |
| 6 | **部分写（bitsel/partsel）** | 只支持整寄存器写会漏 `r[0] := x` / `r.slice[2,1] := y`（探针 case 9）；下标非静态时不可构造类型化 update | 切片 0 拒绝；切片 2 用 `bitsWrite` + 静态 Nat 下标；非 literal 索引回退 |
| 7 | **kind 映射（hBits vs hSInt vs hBool；1-bit 两种声明）** | `createRegWidth(_,1)` 与 `createReg` 都可能是 Bool 语义；legacy 分不清 Bits/UInt | 沿用 CombCore 的映射（§2.2 表）；hBits 1 允许；SInt 只在 `createSInt*` 声明；1-bit 两种都接受但各自保留声明形态 |
| 8 | **compat `always @(*)` 驱动 reg** | `pickAssign`（HDV002）把 reg 写落成 `assign`，语义是**组合**；若按寄存器建模会错 | 判据用“被 regAssign/Cd 驱动”；只有 assign 驱动的 createReg* ⇒ `None`（直到单独建模“组合 reg”） |
| 9 | **多域同名不同 reset/config** | legacy `collectClockCds` 按 clockName 去重，两个域值会静默合并成一个块；`when` 里混合主域/Cd 赋值可能被发进两个块（旧 collector 的已知类 bug） | V7 按 (clockName, resetName) 去重并拒绝不一致；SeqCore 的 per-assignment 域模型结构上避免重复发射；源级限制写进文档 |
| 10 | **含 reg 的 module 里的组合 when** | tree 里 flat 条件丢失了链归属；把 `when(c)`/`when(!c)` 当两条连续赋值会变成多驱动 x，按独立 if 又会变成 latch | 切片 0/1 见到 `when(_, assign(...), _)` 就回退；切片 2+ 需要 builder 侧 `SeqCtl` 记录 frame（§2.1 备选） |
| 11 | **when 包住 memWrite/assert** | 这些节点既不是 state 也不是组合 def，直接回退可能大面积丢覆盖 | 明确 `None` + 诊断；mem/assert 是独立切片（§5.2 S5-P5） |
| 12 | **层次（子 module 也含寄存器）** | 子 SeqCore 需要快照；`CoreCtl.insts` 只存 `CombCore`；`ModuleRegistry` 走查被中性 `num` 投影卡住（typed-core 设计 §37.4） | 切片 0-4 全是 `instances` 非空即 `None`；层次放 S5-P5，先决定“builder 侧 seq 快照 vs registry 走查” |
| 13 | **未初始化寄存器 x/z** | 2-state 模型给了某个位，真实 Verilog 是 x；上电行为无法声称 | 切片 0 要求全初值；documented limitation；trace 只从 reset 状态起步（§4.4） |
| 14 | **同一 wire 多驱动** | CombCore 的 map 折叠是 last-wins，Verilog 连续赋值多驱动是 x | SeqCore 对重复 assign 目标直接 `None`（切片 0/1），不猜 |
| 15 | **临时名/用户名字冲突** | `cv<k>` 与用户 sig/reg 同名 → 静默重名 | 先 ANF 一遍收集临时名，冲突则 `None`；后续做 ρ 重命名（comb printer §2.2.3） |
| 16 | **文字层没证（S8）** | `render`→String→真实 Verilog 的语义仍是信任基 | 与 comb printer 同档；差分仿真只作经验证据；不把它写成“已证” |
| 17 | **golden 大改** | canonical 文本与 legacy 完全不同（ANF wire、sized init、三目 reset、无 if/else） | 新增 API + 新 golden；`moduleTreeVL` 默认不变；只有新路径全绿才切默认（§5.2 S5-P6） |
| 18 | **其它消费者** | `designVL` / manifest JSON / `hdl-check` / `hdl-check-graph` 仍读 `md.expr` 和 `ModuleRegistry` | 不在本定理内；新 printer 切换时各自另开 slice，别顺带改 |
| 19 | **性能/文本量** | 每节点一条 wire + 每寄存器一条 assign，宽寄存器 literal/replicate 会让文本膨胀；`nat_to_dec` 在大 Nat 上慢 | 先正确后优化；以后做**证过的** inline/dedup；名字确定性；有文本预算 |
| 20 | **scope creep** | `initial` 块、`switch` 语句、`inout`、Bundle/Stream/Vec 聚合、blackbox、`assertCd`、`crossClock` 旧 helper 都可能被“顺手”塞进来 | 每个都是独立切片；切片 0/1 的 `None` 必须保守 |
| 21 | **用户自己声明 clk/reset（compat）** | 复位/时钟是用户端口，always 体是用户写的，语义不在隐式域里 | 检测 `clockName`/`resetName ∈ 值端口` ⇒ `None`；compat 单独建模 |

---

## 7. 附录

### 7.1 符号锚点（写作时工作树快照；`hdl-core-sem` 正被 task-14 改，符号名为准）

| 符号 | 文件:行 |
|---|---|
| `enum HType` / `enum TExpr` | hdl-core:15 / :65 |
| `enum SigDir` / `CoreSig` / `CoreConn` / `CoreDef` / `CombCore` | hdl-core:1137 / :1143 / :1150 / :1156 / :1165 |
| `CoreBind` / `CoreBranch` / `CoreFrame` / `CoreCtl` / `emptyCoreCtl` | hdl-core:1173 / :1180 / :1187 / :1194 / :1202 |
| `coreMergeMaps` / `coreFoldBranches` | hdl-core:1241 / :1255 |
| `struct ClockDomain` / `defaultClockDomain` | hdl-core:1410 / :1427 |
| `enum Expr` / `createRegWidth` / `createRegWidthInit` / `createRegWidthCd` | hdl-core:1447 / :1467 / :1469 / :1471 |
| `regAssign` / `regAssignCd` / `when` | hdl-core:1516 / :1518 / :1520 |
| `isRegExpr`（穿透 bitsel/partsel） | hdl-core:2129 |
| `isDeclaredSignal` | hdl-core:2160 |
| `struct ModuleDef` | hdl-core:2199 |
| `addExprToModuleHelper` / `updateCoreCtl` / `coreUnsupported` | hdl-core:2257 / :2283 / :2291 |
| `coreSigOfBoolDecl` / `coreAssignLhsName` | hdl-core:2293 / :2300 |
| `coreRecordStmt`（拒绝表） | hdl-core:2397 |
| `coreWhenBegin` / `coreCloseWhenBranch` / `coreWhenEnd` / hooks | hdl-core:2460 / :2492 / :2498 / :2506-:2509 |
| `wrapWithWhenContext` / `addWhenContext` / `createSignalExpr` | hdl-core:2661 / :2672 / :2690 |
| `hasRegAssign` | hdl-core:2794 |
| `combDepth` / `pickAssign`（HDV002 在 :3202） | hdl-core:3166 / :3190 |
| `exprVL_proc` / `exprVL` | hdl-verilog:169 / :313 |
| `collectPortLines` / `portsVL` | hdl-verilog:571 / :615 |
| `collectRegLines` / `regsVL` / `hasOutRegPorts` | hdl-verilog:785 / :1437 / :845 |
| `cdEq` / `hasRegAssignCd` / `hasMainClocked` | hdl-verilog:859 / :868 / :921 |
| `collectClockCdsOne` / `collectClockCds` / `collectClockLinesCd` | hdl-verilog:1039 / :1087 / :1098 |
| `collectClockLines` / `assignLhsIsReg` / `assignLineCheck` | hdl-verilog:1138 / :1229 / :1249 |
| `alwaysVL`（合并 `always @(*)`） | hdl-verilog:1422 |
| `clockEdgeStr` / `resetEdgeStr` / `resetCondStr` | hdl-verilog:1470 / :1477 / :1485 |
| `collectInitLinesCd` | hdl-verilog:1625 |
| `clockedBlockExtraVL` / `clockedBlockVL` / `clockedVL` | hdl-verilog:1669 / :1723 / :1805 |
| `extraCdPortsVL` | hdl-verilog:1986 |
| `moduleDefVLPlain` / `moduleDefVL` / `moduleTreeVL` / `designVL` | hdl-verilog:2026 / :2163 / :2192 / :2259 |
| `CoreEnv` | hdl-core-sem:27 |
| `coreSigsWellFormed` / `coreDefsRefsDeclared` | hdl-core-sem:189 / :275 |
| `lowerValidatedCore` / `lowerCombCore` / `lowerTopTree` | hdl-core-sem:408 / :455 / :466 |
| `coreEvalQuery` / `coreOut` | hdl-core-sem:522 / :642 |
| `coreVAnf` / `coreVDefs` / `coreVPorts` / `coreVInners` | hdl-core-sem:854 / :1067 / :1080 / :1088 |
| `coreVL` / `moduleTreeVLFromCore` | hdl-core-sem:1204 / :1305（写作起点 b0d5cac5 时为 1181 / 1279；task-14 的提交让行号漂移，符号为准） |
| `PRELUDE_HDL` 末尾（hdl-core-sem 是最后一个） | src/L13_namespace/mod.rs:5014-5040 |

### 7.2 探针复现

```text
$ cargo build --features l13a --bin l13a
$ target/debug/l13a.exe check examples/hdl_seq_core_probe.typort --full-prelude --json
```

- `verdict = "Ok"`，`error = ""`，`parse_errors = 0`，`[hdl]` 警告 0，约 6 s。
- stdout 共 209 行（11 个 case，编号 0-10；每 case 的 Some/None 与 legacy 文本；case 0 另打核心路径文本）。
- **Reference 引擎**（同一 prelude，`l13a ref`）：`verdict = "Ok"`（约 63 s；`ref` 只输出
  `{error,file,verdict}`，不含 println 文本）。这条证明 example 没有用 Reference 解析不了的
  `String + String` 等形态（lead 警告过的那类问题）。
- 兼容性回归：`$env:RUST_MIN_STACK='67108864'; cargo test --lib L13_namespace::legacy_tests::test_examples_hdl_dir`
  → `1 passed; 0 failed`（74.94 s，HEAD `9d814b0c`；本任务没有改 prelude，这条只是确认没被碰坏）。
- 通过的内核证明（都在探针里，`rfl`）：

| 证明 | 内容 |
|---|---|
| `seqProbeComb_lowers` / `seqProbeComb_supported` | 组合 module：`Some` 且 `supported = true` |
| 每个 reg case 的 `..._rejected` | `lowerTopTree = None`（`Eq (isSome ...) false = rfl`） |
| 每个 reg case 的 `..._supportedFalse` | builder 状态 `supported = false`（拒绝发生在 `coreRecordStmt`，不是校验偶然失败） |
| 每个 reg case 的 `..._fallsBack` | `str_eq (moduleTreeVLFromCore m) (moduleTreeVL m) = true`（核心路径逐字回退） |

代表性输出片段（case 2 / 3 / 6 / 7 的 legacy 文本）：见 §1.5 的表；完整 stdout 可由上面的命令复现。

### 7.3 当前拒绝路径的代码对应

```text
createSignalExpr(e)  ──(第一步)──►  coreRecord(e)  ──►  coreRecordStmt
  任何 createReg* / regAssign* / mem* / assert*  ──►  case _ => coreUnsupported  ──►  supported = false
lowerCombCore(md)  ──►  match md.core.supported { case false => None ... }
moduleTreeVLFromCore(t)  ──►  lowerCombCore None  ──►  moduleTreeVL t（legacy，逐字）
```

### 7.4 待定问题（交给后续切片/lead 决定）

1. **SeqCore-from-tree vs builder `SeqCtl`**：前者零 builder 改动但组合 when 无法支持、部分写只能静态；
   后者要动 `ModuleDef` 字段。建议 Seq-0/1 用前者，S5-P2/P5 再评估后者。
2. **初值泛化**：`literal` 之外（`regInit(a + 1)` 这种）需要 ANF 初值 wire；异步复位边上读组合 wire
   是否安全取决于初值是否闭/常量——建议只允许闭常量表达式，并在 Printable 里拒绝其它。
3. **out-reg 打印形态**：`output reg`（legacy 风格）vs 内部 `reg` + `assign` 到 `output wire`。
   两者定理等价；`output reg` 文本更短，但会改变端口声明行（golden）。
4. **`coreVAnf` 复用 vs 独立 `seqVAnf`**：前者已覆盖 40 个构造子里的绝大多数；
   若后续要拒绝“读 clk/rst”或做时序专用优化，独立一层更干净。
5. **`when(literal 1)` 包装**：`tboolOf` 对 `literal(1)` 得 `eBool true`；折叠后 `eMux true v q`
   是否在 printer 里简化为 `v`（可读性），还是原样打（证明简单）？建议原样打、优化另证。
6. **诊断**：`lowerSeqCore` 只给 `Option` 不够；建议给一个 `SeqUnsupported` 原因枚举（与 printer-core
   设计的“Printable 失败要给诊断”一致），否则用户看不出为什么回退。
7. **example 是否进 gate/测试**：本任务只交付 example；gate 与测试归 lead（不改 `tests/`）。

