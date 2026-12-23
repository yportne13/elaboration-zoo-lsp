# HDL SeqCore Seq-0 + Seq-1 + Seq-2：顺序核心的实体化（lowering + canonical printer）

> **task-15**（Seq-0）· **task-18**（Seq-1）· **task-20**（Seq-2）· 2026-12-23 · Seq-2 起点 HEAD `f8309309`。
> 设计依据：`docs/hdl-seq-core-design.md` §2（SeqCore 类型）、§2.3/§2.4（位手术 + when 折叠 + hold fallback）、
> §3（打印规则）、§5.1（Seq-0）、§5.2 S5-P2（Seq-1）、**§5.2 S5-P3（Seq-2：部分写 + SInt + out-reg）**、
> §2.7（ValidSeqCore）。本文只记录**已落地**的部分与**实测**数据；未做的语义定理在 §7 明确列出。
> 被否掉的寄存器叶子实验见 `docs/hdl-reg-leaf-experiment-rejected.md`（与本文 §2.2 的输入形态限制直接相关）。

## 0. 交付物与一句话结论

| 文件 | 行数 | 内容 |
|---|---|---|
| `src/prelude/hdl/hdl-seq-core.typort`（新，task-15 建；task-18/20 扩展） | 1283 | `SeqReg`/`SeqReset`/`SeqNext`/`SeqCore`/`SeqUpd`/`SeqUpdKind`/`SeqLhs` + `lowerSeqCore`/`seqVL`/`moduleTreeVLFromSeqCore` + 校验/扫描/折叠/打印 helper |
| `examples/hdl_seq_core.typort`（新，task-15 建；task-18/20 扩展） | 269 | 16 个 case：Seq-0 计数器 / 数据寄存器 / 纯组合对照；Seq-1 when / when+otherwise / when+elsewhen；**Seq-2 部分写（bit+slice）、gated 部分写、SInt 累加器、内部 SInt 寄存器、SInt literal 体**；回退：无初值、when body 读寄存器、when 条件读寄存器、**非 literal 下标的部分写、SInt 部分写** |
| `tests/hdl_seq_core_tests.rs`（新，task-15 建；task-18/20 扩展） | 411 | 19 个测试：打印形状（Seq-0/1 + Seq-2 的 bitsWrite 拼接 / gated hold / SInt signed 声明 / 端口不丢失）、ANF/复位三目位置、组合对照、六类回退、L13a 无 ERROR |

> 装载点（task-15 落地、未变）：`src/L13_namespace/mod.rs` 与 `src/L13a_hybrid/prelude.rs` 的 `PRELUDE_HDL`
> 末尾各追加一条 `hdl-seq-core` entry（两引擎同一顺序、同一份文件）。

**结论：** Seq-0 的 lowering/canonical 打印/逐字回退、Seq-1 的 when/elsewhen/otherwise 使能折叠
（`foldl (en,v). eMux en v acc` + 显式 hold fallback），以及 Seq-2 的**静态部分写**（`bitsWrite` =「未动的高位段, v, 未动的低位段」）
与 **SInt 寄存器**（同 literal 初值纪律，typed SInt 次态体，`reg signed`/`output reg signed`）均已落地并通过全部验证。
**语义保持性（`seqStep`/`seqReset`/trace、设计 §4 的 S1–S8）仍不在本切片，本文不做任何“已证”声称。**

设计 §5.1/§5.2 的验收对照：

| # | 验收 | 状态 |
|---|---|---|
| 1 | 探针 `l13a check examples/hdl_seq_core_probe.typort --full-prelude --json` → Ok | **√ 复跑 Ok**（209 行观测输出与设计 §1.5 一致） |
| 2 | 新 example 里 `SeqCore` 的 body/reset 与 legacy 文本的 **rfl 语义合同** | **未做**（需要 §2.6 的 `seqStep`/`seqEval` 语义层，见 §7）；本切片给的是**结构性** rfl：`lowerSeqCore` 成功/拒绝判定 + 回退文本相等 |
| 3 | `str_eq (moduleTreeVLFromSeqCore m) <期望文本> = true` 的整段 golden rfl | **部分**：回退路径有整段 `str_eq` rfl（6 条）；成功路径用测试的打印形状断言（bitsWrite 拼接、折叠 mux、复位三目、ANF 位于 always 外、signed 声明等），未把整段 golden 写成 rfl |
| 4 | 切片外 module 逐字回退的 rfl 证明 | **√**（6 个回退 case 的 `str_eq ... = true` 都是 rfl，测试断言无 `cv*` 泄漏） |

## 1. 落点与 API

### 1.1 加载顺序

`hdl-seq-core` 用 `hdl-core-sem` 的 `CombCore`/校验/`coreVAnf`/`coreVDefs`/`coreVInners`/
`coreVChildMods` 与 `hdl-core` 的 `TExpr`/converters/`coreBoxAt`/`tExprBaseName`，因此**追加在两份 `PRELUDE_HDL` 的末尾**（设计 §5.3）。
两处都是**单行 entry**，顺序一致；`hdl-seq-core` 之前的所有文件、之后只有 `show`。

### 1.2 新增 API（task-15 建立；task-18/20 只扩展内部形状）

```typort
struct SeqReg   { name; ty: HType; dir: SigDir; cd: ClockDomain; init: Option[CoreBox] }
struct SeqReset { cond: TExpr hBool; value: CoreBox }
struct SeqNext  { target; ty: HType; body: TExpr ty; reset: Option[SeqReset] }
struct SeqCore  { name; cd: ClockDomain; comb: CombCore; regs: List[SeqReg]; next: List[SeqNext] }

def lowerSeqCore(md: ModuleDef): Option[SeqCore]
def seqVL(S: SeqCore): Option[String]
def moduleTreeVLFromSeqCore(t: ModuleTree): String
```

类型层面的形状变化只发生在**内部**收集结构（4 个公开类型的字段不变）：

```typort
enum SeqUpdKind {
    seqUpdFull(value: CoreBox)              // 整寄存器写：值按 r.ty 打包
    seqUpdPart(hi: Nat, lo: Nat, value: CoreBox)  // 静态部分写：值恰好 hi-lo+1 位
}
struct SeqUpd { target: String; enable: Option[TExpr hBool]; kind: SeqUpdKind }
enum SeqLhsKind { seqLhsWhole; seqLhsBit(idx: Nat); seqLhsSlice(hi: Nat, lo: Nat) }
struct SeqLhs { name: String; kind: SeqLhsKind }
```

`enable = None` 是无条件写；`Some en` 是该条写语句从 tree 原样带出的**完整 flat 使能条件**
（`when` 嵌套 → `inner && outer`，`elsewhen` → `cond && !prev`，`otherwise` → `!prev`）。
`SeqReset.cond` 仍是该域的有效复位谓词（ActiveHigh → `eVar reset`），`value` 是初值按 `SeqNext.ty` 打包。

### 1.3 为什么从 `md.expr` 重读组合部分

含寄存器的 module 在 builder 里早已 `supported=false`，`md.core.sigs/cur` 只保留第一条寄存器语句之前的部分，不可用。
`lowerSeqCore` 因此把 `md.expr` 逆成源序后：

1. 组合语句**重新喂给同一个 `coreRecordStmt` 钩子**（跳过寄存器声明与时钟赋值），所以组合部分与
   “现有 core 能 lower 的组合 module”是**同一套规则、同一份代码**；
2. 寄存器声明、时钟赋值（含 when 包裹的、含部分写 LHS）由独立扫描收集。

组合部分随后用 `LowerValidatedCore` 的同一组谓词 + **放宽的引用规则**（引用 ⊆ sigs ∪ reg 名，设计 §2.7 V3）校验。
纯组合 module（无寄存器）**不进 SeqCore**（`lowerSeqCore = None`），保持现有 core-first 路径。

## 2. 覆盖与拒绝

### 2.1 覆盖（只做这些）

| 维度 | 接受 |
|---|---|
| 时钟域 | 只有 `md.cd` 一个域；`Async` + `RisingEdge` + `ActiveHigh`（入口先查 `seqDomainSupported`） |
| 寄存器声明 | `createRegWidthInit` / `createOutRegWidthInit`（hBits）与 **`createSIntRegWidthInit` / `createSIntOutRegWidthInit`（hSInt，Seq-2）**，`w ≥ 1` |
| 初值 | **必须是 `literal(v)`**；hBits 走 `toCore[hBits w]`（`eBitsLit`），hSInt 走 `toCore[hSInt w]`（`eSIntLit`）；reset 文本打成 sized literal（`4'd3` / `8'd5`） |
| 时钟赋值 | 每个寄存器**至少一条**时钟赋值；LHS 可为整寄存器，或 **hBits 寄存器的静态位选/片选（Seq-2）**；每条可无条件，或由 `when`/`elsewhen`/`otherwise` 包裹（可与部分写混用） |
| 部分写的下标 | `bitsel(regDecl, literal i)` / `partsel(regDecl, literal hi, literal lo)` 且 `literal` 的 Nat 经 `nat_is_ground` 判定为 ground；要求 `lo ≤ hi < w`（V12′） |
| 部分写的值 | bit 写：RHS 经 `toCoreBool` 再 `eWord1`（恰好 1 位）；slice 写：RHS 经 `toCore[hBits (hi-lo+1)]`（恰好跨度位宽） |
| 整寄存器写值 | RHS 经 `toCore[r.ty]`（hBits 或 hSInt 成套转换；SInt：literal / `sa + sb` / resize / cast 等 typed SInt 路径已建的形状） |
| 使能条件 | typed Bool 叶子（`toCoreBool` 已经收的 tcore/mux/create*/literal/subSignal）；**外加** when context 折出的 `! X` 与 `X && Y` 包装（`seqCondOf` 精确结构化转换，不下推否定、不再化简） |
| 组合部分 | 无 when 的 `assign`（到已声明、非输入的 comb sig）；重复驱动目标直接拒绝（设计风险 14） |
| 其它 | 无 `*Cd`、无 mem/assert/blackbox/instance/inout/compat、无 `initial`、无组合 when |

> **`switch` 的说明**：surface `switch` 由 hdl 宏直接脱糖成 when/elsewhen/otherwise 链（不产生 `switch` Expr 节点），
> 所以 switch 驱动的时钟赋值在 tree 里就是若干条带 flat 条件的 `when(cond, regAssign, None)`；Seq-1/2 按同一套折叠处理
> （条件由构造互斥，last-wins 与 Verilog 一致）。`seqStmtRejected` 仍保留 `switch(_, _)` 拒绝，用于兜底真正的节点形态。

### 2.2 拒绝（任一命中 ⇒ 整个 module `None`，逐字回退）

| 节点/形态 | 拒绝点 |
|---|---|
| `regAssignCd` / 任一 `*Reg*Cd` 声明 | `seqStmtRejected` / `seqScanRegDecl`（多域在切片外） |
| 非时钟 `when`（body 是 `assign`/`memWrite`/`assert`/嵌套 when…，即组合 when） | `seqClockWhen` false ⇒ `seqStmtRejected`；设计风险 10 |
| 带 `Some elseBody` 的 when | builder 从不生成；`seqClockWhen`/`seqUpdScanWhen` 保守拒绝 |
| **非 literal / 非 ground 下标的位选、片选写** | `seqLhsOfExpr` 的 `seqGroundLit` 返回 `None` ⇒ `seqUpdBad` ⇒ 回退（绝不当静态位段猜） |
| **SInt 寄存器上的部分写** | `seqLhsOfKind` 只在 `hBits` 上建 `seqUpdPart`，`hSInt` 返回 `None` ⇒ 回退 |
| **越界/反向的位段**（`hi ≥ w` 或 `lo > hi`） | `seqIdxOK` false ⇒ 回退 |
| 部分写 RHS 无法按跨度宽度转换 | `toCoreBool`/`toCore[hBits span]` = `None` ⇒ 回退 |
| 寄存器一次都没被写 | `seqRegsHaveUpd` false ⇒ `None`（V8） |
| `when` 的 RHS 不能按寄存器 HType 转 typed core | `toCore[r.ty]` = `None` ⇒ 拒绝 |
| `when` 的条件不能转 typed Bool | `seqCondOf` = `None` ⇒ 拒绝 |
| `createMem` / `memWrite` / `assertExpr(Cd)` / `bbMarkerExpr` / `instance(WithPorts)` | `seqStmtRejected` |
| `createInOut` / `createInOutWidth` / `createSIntInOutWidth` | `seqStmtRejected` |
| `tcore` 作为顶层语句 | `seqStmtRejected`（语句位置出现 tcore 不可分类） |
| 非 `*Init` 的寄存器（`createReg`/`createRegWidth`/`createOutReg*`/`createSIntReg*`/…） | `seqScanRegDecl` → `seqRegBad`（无初值形态一律拒绝） |
| 初值非 `literal`（如 `regInit(a+1)`）、宽度 0 | `seqRegInit`/`seqRegInitSInt` → `seqRegBad` |
| `assign` 到寄存器名（compat `always @(*)` 形态） | `coreRecordStmt` 的 `coreAssignLhsName` 拒收 ⇒ `supported=false` ⇒ `None` |
| 组合 def 读未声明名字、多驱动、组合环 | coreRecordStmt/校验 ⇒ `None` |
| **when body / when 条件直接读寄存器** | `toCore*`/`toCoreBool` 不接受 `create*Reg*` 叶子 ⇒ `None` ⇒ 回退（见下） |

> **已知的输入形态限制（重要，Seq-2 仍然成立）：** typed 工厂的 `toCoreBitsOp`/`toCoreSIntOp` **不接受寄存器声明节点**，
> 所以 `r := r + 1`、`when (r === 3) { … }` 里的 `r` 会降级成 legacy `binary`/`binary(…, "===", …)`，
> `toCore[r.ty]`/`seqCondOf` 对它返回 `None` ⇒ 整个 module 回退 legacy。
> example 的自引用计数器/累加器因此用 `seqStateUInt` / `seqStateSInt` 显式构造 `tcore(corePack[...] (eVar "r"))`
> 把状态读进 typed 表达式（PRE-STATE 读，body 里就是 `eVar r`）。
> **这是工厂侧的覆盖缺口，不是 lowering 的语义问题**；widening 六个 `toCore*` 转换器接受 `create*Reg*` 叶子的实验
> 已试过并回退（会翻转 HDL036 域集消息顺序、让 `isRegExpr` 对 `t.slice[…]` LHS 失去 reg 性、并大面积 churn golden），
> 见 `docs/hdl-reg-leaf-experiment-rejected.md`。要真正支持它，正确顺序是先把 LHS/typed 读视图与读集合源序作为独立切片。

> **部分写的 LHS 形态**：自然写法 `r[0] := x` / `r.slice[2,1] := y` 在寄存器声明叶子上走 hdl-ops 的 **legacy 回退**
> （`toCoreBitsOp` 拒收 reg 叶子），所以 tree 里是 `bitsel(regDecl, literal k)` / `partsel(regDecl, literal hi, literal lo)`。
> `seqLhsOfExpr` 同时接受 tcore 左值（`eVar` / `eBitSel(a, ground)` / `eSlice(a, ground, ground)`，基座名经 `tExprBaseName`），
> 这样手工 typed 状态视图（`seqStateUInt`) 上的部分写也能进 SeqCore；cast/eResize 视图故意不分类（其视图类型不必等于寄存器类型，交给 RHS 转换拒绝）。

### 2.3 回退链

```text
moduleTreeVLFromSeqCore(t)
  ├─ lowerSeqCore(head) = Some S 且 seqVL S = Some m  →  canonical 顺序文本
  └─ 否则 / seqVL 失败                                →  moduleTreeVLFromCore(t)
                                                       └─ lowerCombCore None → moduleTreeVL(t)（legacy，逐字）
}
```

- 含寄存器但 SeqCore 不收的 module：builder 的 `supported` 必为 false，所以 `moduleTreeVLFromCore` 也**必然**回退到
  `moduleTreeVL`——回退路径不会“半核心”打印；
- 纯组合 module：`lowerSeqCore = None` ⇒ 保持现有 core-first 行为（与改前完全一致）；
- `seqVL` 自己还会因 `coreVAnf` 失败 / 临时名撞名 / 复位值非 atom / `coreBoxAt` 宽度运输失败返回 `None` → 同样回退（绝不发半截文本）。

## 3. 次态折叠（Seq-1 + Seq-2，设计 §2.4）

对每个寄存器 `q`，按**源序**收集它的时钟赋值事件：

```text
update(q) ::= (enable : Option[TExpr hBool], kind : SeqUpdKind)
SeqUpdKind ::= Full(v : TExpr q.ty)
             | Part(hi, lo, v : TExpr (hBits (hi-lo+1)))
}
```

折叠（必须显式写 hold；**承载在 CoreBox 上**，因为部分写结果宽是「从 ground 下标算出的 Nat 表达式」，
definitionally 等于寄存器宽但不是语法相同，逐步用 `coreBoxAt` 运输而不是发明 unsafe cast）：

```text
applyBox(cur, Full v)      = Some v                       // 无条件：覆盖
applyBox(cur, Full v) en   = eMux en v cur                // 使能：未使能保持 cur
applyBox(cur, Part hi lo v)= bitsWrite(cur, hi, lo, v)    // 见下
bodyBox(q) = foldl applyBox (corePack (eVar q)) updates(q)  // 源序；后写的在外层
body(q)    = coreBoxAt[q.ty] bodyBox(q)                   // ground 宽度处定义等价 ⇒ Some
}
```

**`bitsWrite`（部分写的位手术）**——与设计 §2.4 的 helper 同语义，三种边界省略空段
（`eSlice` 宽度恒 ≥ 1，构造不出零宽节点）：

```text
bitsWrite(cur, hi, lo, v) =
  lo = 0 ? (hi+1 = w ? v : { slice(cur,w-1,hi+1), v })
         : (hi+1 = w ? { v, slice(cur,lo-1,0) } : { {slice(cur,w-1,hi+1), v}, slice(cur,lo-1,0) })
}
```

- **为什么 fallback 必须是 `eVar q`**：Verilog 未执行的寄存器赋值 = 保持。漏掉 fallback 会把“使能为 0 时不变”
  静默改成“使能为 0 时清零/变成上一条的值”。实现里 seed 写死在 `seqNextOf`（`seqFoldBox upds (corePack (eVar q))`），不可能漏。
- **为什么 `foldl`（后写在外层）**：同一 always 块内多条非阻塞赋值**源序最后一条生效**。`when/otherwise` 的条件由构造互斥，
  两种方向结果相同；但两个**独立**的 when 可以同时为真，此时只能按 last-wins。测试
  `seq_core_folds_when_otherwise_with_the_later_write_outer` 钉住“后写的 mux 包住先写的”。
- **部分写与 hold 的组合**：gated 部分写 = `eMux en (bitsWrite cur hi lo v) cur`，第一条 update 时 `cur = eVar r`，
  正是任务要求的 `eMux en (bitsWrite ...) (eVar r)`；example `seqPartWhen` 与测试
  `seq_core_composes_a_gated_partial_write_with_the_hold_fallback` 钉住形状。
- **多条部分写**：同一寄存器可有多条（bit 写 + slice 写），按源序折叠；后写的位段覆盖先写的重叠位段（NBA last-wins），
  不重叠时等价于两次独立位更新。`seqPart` 的两条 update 就是该形态。
- **为什么不简化条件**：`when/otherwise` 的 flat 条件由 `andCond`/`negatePrev` 构造保证互斥，fold 对任意条件都有定义（fallback 兜底）。
  所以既不要证 `c ∨ ¬c`，也不要把条件改写成 if/else——`seqCondOf` 只做 **Expr → typed core 的结构翻译**
  （`! X → eNot`、`X && Y → eAnd`），不重排、不化简。
- **多个无条件写**：合法（Verilog 块内 last-wins），fold 会保留最后一条的值（前面的被覆盖）。这是语义正确的，不发明诊断。

### 3.1 实测打印（Seq-2 的两个代表 case）

`seqPart`（`init 0`；`r[0] := x` 后 `r.slice[2,1] := y`）——第一条 update 的 `bitsWrite` 是「未动的 r[3:1] + x」，
第二条在该**折叠结果**上再拼「未动的 cv2[3] + y + 未动的 cv2[0]」：

```verilog
wire [2:0] cv0;
assign cv0 = (r[3:1]);
wire [0:0] cv1;
assign cv1 = (x);
wire [3:0] cv2;
assign cv2 = {cv0, cv1};        // bitsWrite(r,0,0,x)
wire [0:0] cv3;
assign cv3 = (cv2[3:3]);
wire [2:0] cv4;
assign cv4 = {cv3, y};           // bitsWrite(cv2,2,1,y) 的高半段
...
wire [3:0] cv9;
assign cv9 = {cv4, cv8};         // 再拼上未动的低位段
always @(posedge clk or posedge reset) begin
  r <= (reset ? 4'd0 : cv9);
end
```

`seqPartWhen`（`when en { r[0] := x }`）——gated 部分写的 hold fallback 就是寄存器自己：

```verilog
wire [2:0] cv0;
assign cv0 = (r[3:1]);
wire [0:0] cv1;
assign cv1 = (x);
wire [3:0] cv2;
assign cv2 = {cv0, cv1};
wire [3:0] cv3;
assign cv3 = (en ? cv2 : r);
always @(posedge clk or posedge reset) begin
  r <= (reset ? 4'd0 : cv3);
end
```

> **文本重复（诚实记录）**：`bitsWrite` 的 `cur` 在 hi/lo 两段各出现一次，printer 的 `coreVAnf` 没有 CSE，
> 因此 N 条部分写的 body 里折叠链会被重复 ANF 约 2^N 次（example 的 2 条 update 已可见 `r[3:1]`/`x` 的第二次拷贝）。
> 语义正确；性能/文本预算另开切片（设计风险 19）。

## 4. 打印规则（canonical form，设计 §3.1）

每个寄存器**一条**非阻塞赋值，RHS 顶层是复位三目；组合 def 与所有次态 body（含 when 折叠出的 mux 链、
部分写的 concat 链）都用现有 `coreVAnf` 在 always **外**做 ANF（临时名 `cv<k>`，计数跨组合 defs 与所有 body 连续）；
always 体内只剩三目与原子名。

| 元素 | 文本 | 说明 |
|---|---|---|
| 组合端口/内部 wire | 沿用 `coreVPorts`/`coreVInners`/`coreVDefs` | 与 comb printer 同一套 helper（hSInt 自动 `wire signed`） |
| `output reg` 端口 | `  output reg [w-1:0] name`；SInt：`  output reg signed [w-1:0] name` | 端口行即声明，不再重复打 `reg` |
| 内部 reg | `  reg [w-1:0] name;`；SInt：`  reg signed [w-1:0] name;` | dInternal，与 legacy `collectRegLines` 同形 |
| 时钟端口 | `  input wire <clockName>` | 每个顺序 module 一条（追加到端口表末尾） |
| 复位端口 | 该域至少一个初值时 `  input wire <resetName>` | 无初值域没有复位端口（忠实 legacy；lowering 只产出全初值） |
| always 头 | `  always @(<edge> <clk> or <rstEdge> <rst>) begin` | `Async` 才含复位边；`Sync` 只在时钟沿采样复位 |
| 有初值 | `    name <= (<rstCond> ? <sizedInit> : <bodyAtom>);` | 初值 sized（`8'd7`），不再是无宽 `7` |
| 组合 def | `  assign name = <atom>;` | 沿用 comb printer |
| **when 折叠的 body** | `  assign cv<k> = (<en> ? <v> : <cur>);` 链，最后 `name <= (rst ? init : cv<k>);` | 后写的 mux 在外层；false 臂逐层回落到寄存器（hold） |
| **部分写的 body** | `  assign cv<k> = { <high>, <v>, <low> };`（边界段省略） | 未动的段来自 `eVar r`/折叠结果，绝不整宽覆盖 |

**为什么复位三目绝不能 ANF 到 always 外（设计 §3.4）：** 异步复位边与连续赋值在同一时间步被触发，
IEEE 1364 不保证先后；若 `assign t = reset ? init : cv0; always … q <= t;`，事件体可能读到复位边之前的旧 `t`，
复位值被吞掉。三目留在事件体内时 `reset` 已是新值，结果与 `cv0` 新旧无关。测试
`seq_core_anfs_the_body_outside_and_keeps_the_reset_ternary_inside` 断言 `assign` 行不含 `reset ?`、且 `reset ?` 只出现一次。

**顺带修掉的端口拼接 bug（task-20 实测暴露）：** `seqVPortsText` 的 `first` 标志原本只按“上一个端口组是否为空”传递，
而 `seqVAddPort(first=true, acc, line)` 会**丢弃 acc**；当组合 sig 组与 out-reg 组都为空（内部寄存器 module: `seqSIntInner`）时，
时钟/复位端口把前面所有端口文本覆盖掉（只剩 `clk/reset`）。修复：`afterRegs = afterSigs && (not hasOutRegs)`（只有真的一条端口都没发时才传 first=true）。
测试 `seq_core_prints_an_internal_sint_register_without_losing_ports` 钉住。

## 5. ValidSeqCore 检查（设计 §2.7）

`lowerSeqCore` 在返回前调用 `seqCoreValid`；`seqVL` 入口**再查一次**（不信任调用者手工构造的 SeqCore）。

| # | 条件 | 实现 |
|---|---|---|
| V1 | reg 名互不重复、与 comb sig 不相交 | `seqRegsDisjoint` |
| V2 | 每个 next 的 target 是 reg、类型相等；每个 reg 恰一条 next | `seqNextsTargetOK` + `seqRegsCovered` |
| V3 | 组合部分 well-formed/typed/无实例/无环；引用 ⊆ sigs ∪ reg 名；**次态 body（含部分写拼进 concat 的状态名/值名）同样只能引用 sigs ∪ reg 名** | `seqCombOK` + `seqDefsRefsDeclared` + `seqNextRefsDeclared`（`cirReads` 对 eConcat/eSlice 递归） |
| V4 | 每条 body 可被 `coreVAnf` 接受；宽度 ≥ 1 | `seqVL` 中 `coreVAnf` 返回 `None` ⇒ `None`；lowering 拒绝 `w=0` |
| V5 | update 的域 = 声明域 | 结构性：plain `regAssign` 属 `md.cd`、`*Cd` 全拒；`seqRegsSingleDomain` |
| V6 | clk/rst 不在值端口；comb defs/body 不读它们 | `seqSigNamesReserved`/`seqRegNamesReserved` + `seqDefReadsClean`/`seqNextReadsClean` |
| V7 | 域按 (clockName, resetName) 去重；不一致回退 | 单域构造；`seqDomainEq`（全 5 字段）拒收手工多域 |
| V8 | 每个 reg **至少一条** update；update 目标已由 `seqUpdOf` 限定为 reg | `seqRegsHaveUpd` |
| V9 | 单域 / Async / RisingEdge / ActiveHigh / 全 `*Init` / hBits+hSInt / 无 `*Cd` | `seqDomainSupported` + `seqScanRegDecl` |
| V10 | 无 mem/assert/instance/inout/组合 when/未知节点 | `seqStmtRejected` + `seqClockWhen` 分流 |
| V11 | `cv<k>` 临时名不与任何用户 sig/reg/clk/rst 名冲突 | `seqVTempCollision` ⇒ 冲突则 `None`（不做 ρ-renaming） |
| V12′ | **部分写**：`lo ≤ hi < w`，值宽恰 `hi-lo+1`（bit 写 = `eWord1 b`；slice 写 `toCore[hBits span]`）；整写：值按 `r.ty` | `seqIdxOK` + `seqUpdKindOf` + `seqBitsWrite` 再查（防手工 SeqUpd） |
| V14 | 同一 comb sig 不允许重复 `assign` | `seqNamesUnique(seqAssignLhsNames …)` |

## 6. 验证（命令与实测，最终树）

### 6.1 构建

```text
$ cargo build --features l13a --bin l13a
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 7.56s
```

### 6.2 example（L13a，full prelude）

```text
$ target/debug/l13a.exe check examples/hdl_seq_core.typort --full-prelude --json
{"file":"examples/hdl_seq_core.typort","parse_errors":0,"verdict":"Ok","error":""}
（stdout 16 段；6 条 Seq-0/1 的 rfl 合同 + 9 条 Seq-2 的 rfl 合同全部通过）
```

### 6.3 回归探针（未被改坏）

```text
$ target/debug/l13a.exe check examples/hdl_seq_core_probe.typort --full-prelude --json
{"parse_errors":0,"verdict":"Ok","error":""}   （209 行输出，设计 §1.5 的 11 个 case 不变）
```

### 6.4 新测试套件

```text
$ cargo test --test hdl_seq_core_tests
test result: ok. 19 passed; 0 failed; 0 ignored; … finished in 8.58s
```

### 6.5 L13a examples gate / core printer 套件

```text
$ cargo test --test hdl_l13a_examples_gate
test result: ok. 1 passed; 0 failed; 0 ignored; … finished in 42.64s

$ cargo test --test hdl_core_printer_tests
test result: ok. 10 passed; 0 failed; 0 ignored; … finished in 13.73s
```

### 6.6 Reference 兼容（同一 prelude，L13 Reference 引擎）

```text
$ $env:RUST_MIN_STACK='67108864'
$ cargo test --lib L13_namespace::legacy_tests::test_examples_hdl_dir
test L13_namespace::legacy_tests::test_examples_hdl_dir ... ok
test result: ok. 1 passed; 0 failed; 0 ignored; 1538 filtered out; finished in 146.97s
```

这一条是**决定性**的：Reference 引擎装载同一份 `PRELUDE_HDL`（含 Seq-2 新增的 `SeqUpdKind`/`SeqLhs`/`seqBitsWriteExpr`/
`nat_is_ground` 下标判定等声明），随后逐个跑 `examples/hdl/*.typort`（28 个）。
**Seq-2 期间实测过一次 Reference 兼容回归并已修掉**：`def seqIdxOK(w,hi,lo) = nat_lt hi w && (...)` 在 Reference 里按
“infix 比 juxtaposition 结合更紧”解析成 `nat_lt hi (w && ...)`（报 `'w': Nat has no object '&&'`），
改为 `(nat_lt hi w) && (...)` 后 Reference 装载恢复；装齐后本测试通过。

### 6.7 FULL lib gate

```text
$ $env:RUST_MIN_STACK='67108864'
$ cargo test --lib L13_namespace::
test result: ok. 602 passed; 0 failed; 13 ignored; 0 measured; 924 filtered out; finished in 251.26s
```

602/0/13 与基线一致（Elapsed 偏大是并行 agent 在同一工作树编译/跑测试所致，不是 prelude 退化）。

### 6.8 结论汇总

以上 6.2–6.7 全部在**当前合并工作树**（含并行 agent 的 `hdl-core`/`hdl-verilog`/`hdl-check` 改动）上实跑，全绿；
FULL lib gate 最终跑分 **602 passed / 0 failed / 13 ignored**，与基线一致。

## 7. 已知限制（诚实清单）

1. **语义层未实现、保持性未证。** 本文只交付 lowering + 打印 + 回退；设计 §2.6 的 `SeqState`/`seqEnv`/`seqEval`/
   `seqStep`/`seqReset`/`seqOut`、§4 的 S1–S8 引理与 step/reset/trace 定理都**不在**本切片。example 的 rfl 是
   **结构性**合同（lowering 成功/拒绝、回退文本逐字相等），不是“打印保持语义”。
2. **工厂读寄存器的缺口（Seq-2 未解）。** `toCoreBitsOp`/`toCoreBool`/`toCoreSIntOp` 不接受 reg 声明，所以 body 或使能条件里
   直接写寄存器（`r := r + 1`、`when (r === 3)`）会被降级成 legacy 节点并整体回退；example 用 `seqStateUInt`/`seqStateSInt` 显式把
   状态读进 typed core。**这是输入形态的绕法，不是通用覆盖。** typed pre-state 读（`eVar r`）是支持的，SeqCore 语义就是 PRE-STATE 读。
3. **初值只接受 `literal`。** `sizedLiteral` 不被 `toCore` 接受；`regInit(expr)`（任意 Expr 初值）一律 `None` 回退。
4. **部分写的下标必须 ground literal。** `literal` 里夹带 dangling/computed Nat（模块/impl 参数残留、`~0` 这类表达式）一律回退。
5. **SInt 部分写不支持。** `s.slice[hi,lo] := y` 是合法的 hdl 表面形态，但 Seq-2 只对 hBits 建模位手术；SInt 回退（不猜符号位处理）。
6. **`bitsWrite` 无 CSE，文本按部分写条数平方级膨胀（~2^N）。** 语义正确；性能/文本预算另切片（设计风险 19）。
7. **切片边界**：单域 / Async / RisingEdge / ActiveHigh；无 Bool 寄存器；无无初值寄存器；无 `*Cd`；
   无 mem/assert/blackbox/instance/inout/组合 when/Verilog-compat/initial；out-reg 必须被写（V8）。
8. **无诊断原因枚举。** `lowerSeqCore` 只给 `Option`，回退原因是设计 §7.4-6 的 `SeqUnsupported` 枚举（未做）；
   用户看到的仍是“和以前一样”的 legacy 文本。
9. **`seqVL` 的复位条件只用 atom 文本。** `SeqReset.cond` 只接受 `eVar`/`eNot eVar`/`eBool`（`seqVBoolAtom`），从不 ANF；
   手工构造的奇异 cond 会被拒（回退）。
10. **单域打印。** `seqVL` 只按 `SeqCore.cd` 打一个 always 块；域字段不一致的手工 core 被拒。多域（S5-P4）未做。
11. **文字层未证（S8）。** `render` 生成的文本与真实 Verilog 的语义桥仍是信任基；Verilator 差分只能算经验证据。
12. **无 ρ-renaming。** V11 只做 `cv<k>` 撞名检测并回退，不改名；用户名字合法性/关键字检查未做。
13. **多个无条件写会被折叠成最后一条。** 语义正确（Verilog 块内 last-wins），但前面那条写的值不留在文本里；没有诊断。
14. **example 不在 gate 清单之外的范围**：它在 `tests/hdl_seq_core_tests.rs` 里有专门套件，也已在 `hdl_l13a_examples_gate` 清单内。

## 8. 工作树说明

task-20 只改 4 个路径：`src/prelude/hdl/hdl-seq-core.typort`、`examples/hdl_seq_core.typort`、
`tests/hdl_seq_core_tests.rs`、`docs/hdl-seq-core-impl.md`（本文件）。未提交、未 push。
工作树内并行 agent 改 `src/prelude/hdl/hdl-core.typort` / `hdl-check*.typort` / `hdl-verilog.typort` 与各自测试；
本任务未触碰、也未回退这些文件。验证期间曾因 Seq-2 的一行 Reference 不兼容写法（`nat_lt hi w && ...`）短暂让
full prelude 在 Reference 下装载失败，已当场修正并复跑 Reference sanity（§6.6）。

## 9. 复现命令

```powershell
cargo build --features l13a --bin l13a
target/debug/l13a.exe check examples/hdl_seq_core.typort --full-prelude --json
target/debug/l13a.exe check examples/hdl_seq_core_probe.typort --full-prelude --json
cargo test --test hdl_seq_core_tests
cargo test --test hdl_l13a_examples_gate
cargo test --test hdl_core_printer_tests
$env:RUST_MIN_STACK='67108864'
cargo test --lib L13_namespace::
cargo test --lib L13_namespace::legacy_tests::test_examples_hdl_dir
```
