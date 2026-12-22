# HDL SeqCore Seq-0 + Seq-1：顺序核心的实体化（lowering + canonical printer）

> **task-15**（Seq-0）· **task-18**（Seq-1）· 2026-12-23 · Seq-1 起点 HEAD `d7195149`。
> 设计依据：`docs/hdl-seq-core-design.md` §2（SeqCore 类型）、§2.4（when → 次态折叠 + hold fallback）、
> §3（打印规则）、§5.1（Seq-0 切片）、§5.2 S5-P2（Seq-1 切片）、§2.7（ValidSeqCore）。
> 本文只记录**已落地**的部分与**实测**数据；未做的语义定理在 §7 明确列出。
> 被否掉的寄存器叶子实验见 `docs/hdl-reg-leaf-experiment-rejected.md`（与本文 §2.2 的输入形态限制直接相关）。

## 0. 交付物与一句话结论

| 文件 | 行数 | 内容 |
|---|---|---|
| `src/prelude/hdl/hdl-seq-core.typort`（新，task-15 建，task-18 扩展） | 1045 | `SeqReg`/`SeqReset`/`SeqNext`/`SeqCore`/`SeqUpd` + `lowerSeqCore`/`seqVL`/`moduleTreeVLFromSeqCore` + 校验/扫描/折叠/打印 helper |
| `examples/hdl_seq_core.typort`（新，task-15 建，task-18 扩展） | 171 | 9 个 case：自引用计数器、数据寄存器、纯组合对照；**Seq-1：when / when+otherwise / when+elsewhen**；回退：无初值、when body 读寄存器、when 条件读寄存器 |
| `tests/hdl_seq_core_tests.rs`（新，task-15 建，task-18 扩展） | 266 | 11 个测试：打印形状（含 Seq-1 折叠/外层 mux/flat 条件）、ANF/复位三目位置、组合对照、四类回退、L13a 无 ERROR |

> 装载点（task-15 落地、未变）：`src/L13_namespace/mod.rs` 与 `src/L13a_hybrid/prelude.rs` 的 `PRELUDE_HDL`
> 末尾各追加一条 `hdl-seq-core` entry（两引擎同一顺序、同一份文件）。

**结论：** Seq-0 的 lowering/canonical 打印/逐字回退，加上 Seq-1 的 when/elsewhen/otherwise 使能折叠
（`foldl (en,v). eMux en v acc` + 显式 hold fallback）均已落地并通过全部验证；
**语义保持性（`seqStep`/`seqReset`/trace、设计 §4 的 S1–S8）仍不在本切片，本文不做任何“已证”声称。**

设计 §5.1/§5.2 的验收对照：

| # | 验收 | 状态 |
|---|---|---|
| 1 | 探针 `l13a check examples/hdl_seq_core_probe.typort --full-prelude --json` → Ok | **√ 复跑 Ok**（Seq-1 prelude 装载后，观测输出不变） |
| 2 | 新 example 里 `SeqCore` 的 body/reset 与 legacy 文本的 **rfl 语义合同** | **未做**（需要 §2.6 的 `seqStep`/`seqEval` 语义层，见 §7）；本切片给的是**结构性** rfl：`lowerSeqCore` 成功判定 + 回退文本相等 |
| 3 | `str_eq (moduleTreeVLFromSeqCore m) <期望文本> = true` 的整段 golden rfl | **部分**：回退路径有整段 `str_eq` rfl（4 条）；成功路径用测试的打印形状断言（折叠 mux、复位三目、ANF 位于 always 外等），未把整段 golden 写成 rfl |
| 4 | 切片外 module 逐字回退的 rfl 证明 | **√**（`seqLegacyReg`/`seqLegacyWhen`/`seqLegacyCond` 的 `str_eq … = true` 都是 rfl，测试断言无 `cv*` 泄漏） |

## 1. 落点与 API

### 1.1 加载顺序

`hdl-seq-core` 用 `hdl-core-sem` 的 `CombCore`/校验/`coreVAnf`/`coreVDefs`/`coreVInners`/
`coreVChildMods` 与 `hdl-core` 的 `TExpr`/converters，因此**追加在两份 `PRELUDE_HDL` 的末尾**（设计 §5.3）。
两处都是**单行 entry**，顺序一致；`hdl-seq-core` 之前的所有文件、之后只有 `show`。

### 1.2 新增 API（task-15 建立，task-18 只扩展内部形状）

```typort
struct SeqReg   { name; ty: HType; dir: SigDir; cd: ClockDomain; init: Option[CoreBox] }
struct SeqReset { cond: TExpr hBool; value: CoreBox }
struct SeqNext  { target; ty: HType; body: TExpr ty; reset: Option[SeqReset] }
struct SeqCore  { name; cd: ClockDomain; comb: CombCore; regs: List[SeqReg]; next: List[SeqNext] }

def lowerSeqCore(md: ModuleDef): Option[SeqCore]
def seqVL(S: SeqCore): Option[String]
def moduleTreeVLFromSeqCore(t: ModuleTree): String
```

task-18 唯一的形状变化在**内部**收集结构（不改变上面 4 个类型的字段）：

```typort
struct SeqUpd { target: String; enable: Option[TExpr hBool]; value: CoreBox }
```

`enable = None` 是无条件写；`Some en` 是该条写语句从 tree 原样带出的**完整 flat 使能条件**
（`when` 嵌套 → `inner && outer`，`elsewhen` → `cond && !prev`，`otherwise` → `!prev`）。
`SeqReset.cond` 仍是该域的有效复位谓词（ActiveHigh → `eVar reset`），`value` 是初值按 `SeqNext.ty` 打包。

### 1.3 为什么从 `md.expr` 重读组合部分

含寄存器的 module 在 builder 里早已 `supported=false`，`md.core.sigs/cur` 只保留第一条寄存器语句之前的部分，不可用。
`lowerSeqCore` 因此把 `md.expr` 逆成源序后：

1. 组合语句**重新喂给同一个 `coreRecordStmt` 钩子**（跳过寄存器声明与时钟赋值），所以组合部分与
   “现有 core 能 lower 的组合 module”是**同一套规则、同一份代码**；
2. 寄存器声明、时钟赋值（含 when 包裹的）由独立扫描收集。

组合部分随后用 `LowerValidatedCore` 的同一组谓词 + **放宽的引用规则**（引用 ⊆ sigs ∪ reg 名，设计 §2.7 V3）校验。
纯组合 module（无寄存器）**不进 SeqCore**（`lowerSeqCore = None`），保持现有 core-first 路径。

## 2. 覆盖与拒绝

### 2.1 覆盖（只做这些）

| 维度 | 接受 |
|---|---|
| 时钟域 | 只有 `md.cd` 一个域；`Async` + `RisingEdge` + `ActiveHigh`（入口先查 `seqDomainSupported`） |
| 寄存器声明 | `createRegWidthInit`（内部）与 `createOutRegWidthInit`（`output reg`），`hBits w`，`w ≥ 1` |
| 初值 | **必须是 `literal(v)`**；`toCore[hBits w]` 转成 `eBitsLit w`，reset 文本打成 sized literal（`4'd3`） |
| 时钟赋值 | 每个寄存器**至少一条**全宽 `regAssign`；每条可无条件，或由 `when`/`elsewhen`/`otherwise` 包裹（Seq-1，二者可以混用） |
| 使能条件 | typed Bool 叶子（`toCoreBool` 已经收的 tcore/mux/create*/literal/subSignal）；**外加** when context 折出的 `! X` 与 `X && Y` 包装（`seqCondOf` 精确结构化转换，不下推否定、不再化简） |
| 组合部分 | 无 when 的 `assign`（到已声明、非输入的 comb sig）；重复驱动目标直接拒绝（设计风险 14） |
| 其它 | 无 `*Cd`、无 mem/assert/blackbox/instance/inout/compat、无 `initial`、无组合 when |

> **`switch` 的说明**：surface `switch` 由 hdl 宏直接脱糖成 when/elsewhen/otherwise 链（不产生 `switch` Expr 节点），
> 所以 switch 驱动的时钟赋值在 tree 里就是若干条带 flat 条件的 `when(cond, regAssign, None)`；Seq-1 按同一套折叠处理
> （条件由构造互斥，last-wins 与 Verilog 一致）。`seqStmtRejected` 仍保留 `switch(_, _)` 拒绝，用于兜底真正的节点形态。

### 2.2 拒绝（任一命中 ⇒ 整个 module `None`，逐字回退）

| 节点/形态 | 拒绝点 |
|---|---|
| `regAssignCd` / 任一 `*Reg*Cd` 声明 | `seqStmtRejected` / `seqScanRegDecl`（多域在切片外） |
| 非时钟 `when`（body 是 `assign`/`memWrite`/`assert`/嵌套 when…，即组合 when） | `seqClockWhen` false ⇒ `seqStmtRejected`；设计风险 10 |
| 带 `Some elseBody` 的 when | builder 从不生成；`seqClockWhen`/`seqUpdScanWhen` 保守拒绝 |
| 部分写（`r[i] := x` / `r.slice[…] := y`） | LHS 不是整寄存器声明 ⇒ `seqRegDeclName(lhs) = None` ⇒ 拒绝（Seq-2） |
| 寄存器一次都没被写 | `seqRegsHaveUpd` false ⇒ `None`（V8） |
| `when` 的 RHS 不能按寄存器 HType 转 typed core | `toCore[r.ty]` = `None` ⇒ 拒绝 |
| `when` 的条件不能转 typed Bool | `seqCondOf` = `None` ⇒ 拒绝 |
| `createMem` / `memWrite` / `assertExpr(Cd)` / `bbMarkerExpr` / `instance(WithPorts)` | `seqStmtRejected` |
| `createInOut` / `createInOutWidth` / `createSIntInOutWidth` | `seqStmtRejected` |
| `tcore` 作为顶层语句 | `seqStmtRejected`（语句位置出现 tcore 不可分类） |
| 非 `*Init` 的寄存器（`createReg`/`createRegWidth`/`createOutReg*`/`createSIntReg*`） | `seqScanRegDecl` → `seqRegBad` |
| 初值非 `literal`（如 `regInit(a+1)`）、宽度 0 | `seqRegInit` → `seqRegBad` |
| `assign` 到寄存器名（compat `always @(*)` 形态） | `coreRecordStmt` 的 `coreAssignLhsName` 拒收 ⇒ `supported=false` ⇒ `None` |
| 组合 def 读未声明名字、多驱动、组合环 | coreRecordStmt/校验 ⇒ `None` |
| **when body / when 条件直接读寄存器** | `toCore*`/`toCoreBool` 不接受 `create*Reg*` 叶子 ⇒ `None` ⇒ 回退（见下） |

> **已知的输入形态限制（重要，Seq-1 仍然成立）：** typed 工厂的 `toCoreBitsOp` **不接受寄存器声明节点**，
> 所以 `r := r + 1`、`when (r === 3) { … }` 里的 `r` 会降级成 legacy `binary`/`binary(…, "===", …)`，
> `toCore[hBits w]`/`seqCondOf` 对它返回 `None` ⇒ 整个 module 回退 legacy。
> example 的自引用计数器因此用 `seqStateUInt[4] "r"` 显式构造 `tcore(corePack[hBits 4] (eVar "r"))`
> 把状态读进 typed 表达式（PRE-STATE 读，body 里就是 `eVar r`）。
> **这是工厂侧的覆盖缺口，不是 lowering 的语义问题**；widening 六个 `toCore*` 转换器接受 `create*Reg*` 叶子的实验
> 已试过并回退（会翻转 HDL036 域集消息顺序、让 `isRegExpr` 对 `t.slice[…]` LHS 失去 reg 性、并大面积 churn golden），
> 见 `docs/hdl-reg-leaf-experiment-rejected.md`。要真正支持它，正确顺序是先把 LHS/typed 读视图与读集合源序作为独立切片。

### 2.3 回退链

```text
moduleTreeVLFromSeqCore(t)
  ├─ lowerSeqCore(head) = Some S 且 seqVL S = Some m  →  canonical 顺序文本
  └─ 否则 / seqVL 失败                                →  moduleTreeVLFromCore(t)
                                                       └─ lowerCombCore None → moduleTreeVL(t)（legacy，逐字）
```

- 含寄存器但 SeqCore 不收的 module：builder 的 `supported` 必为 false，所以 `moduleTreeVLFromCore` 也**必然**回退到
  `moduleTreeVL`——回退路径不会“半核心”打印；
- 纯组合 module：`lowerSeqCore = None` ⇒ 保持现有 core-first 行为（与改前完全一致）；
- `seqVL` 自己还会因 `coreVAnf` 失败 / 临时名撞名 / 复位值非 atom 返回 `None` → 同样回退（绝不发半截文本）。

## 3. 次态折叠（Seq-1，设计 §2.4）

对每个寄存器 `q`，按**源序**收集它的时钟赋值事件：

```text
update(q) ::= (enable : Option[TExpr hBool], value : TExpr q.ty)
```

其中 `enable` 是包住该语句的 when 节点的**完整 flat 条件**（没有 when 就是 `None`）；
`value` 是 RHS 按 LHS 宽度类型转换出来的 TExpr。整寄存器写得 `q.ty`。

折叠（必须显式写 hold）：

```text
apply(cur, (None,    v)) = v                          // 无条件写：覆盖
apply(cur, (Some en, v)) = eMux en v cur              // 未使能 ⇒ 保持 cur
body(q) = foldl apply (eVar q) updates(q)             // 源序；后写的在外层
```

- **为什么 fallback 必须是 `eVar q`**：Verilog 未执行的寄存器赋值 = 保持。漏掉 fallback 会把“使能为 0 时不变”
  静默改成“使能为 0 时清零/变成上一条的值”，是这类 lowering 里最危险的一类错。实现里 seed 写死在
  `seqNextOf`（`seqFoldUpds[r.ty] upds (eVar[r.ty] r.name)`），不可能漏。
- **为什么 `foldl`（后写在外层）**：同一 always 块内多条非阻塞赋值**源序最后一条生效**。`when/otherwise` 的条件由构造互斥，
  两种方向结果相同；但两个**独立**的 when 可以同时为真，此时只能按 last-wins。测试
  `seq_core_folds_when_otherwise_with_the_later_write_outer` 钉住“后写的 mux 包住先写的”。
- **为什么不简化条件**：`when/otherwise` 的 flat 条件由 `andCond`/`negatePrev` 构造保证互斥，fold 对任意条件都有定义（fallback 兜底）。
  所以既不要证 `c ∨ ¬c`，也不要把条件改写成 if/else——`seqCondOf` 只做 **Expr → typed core 的结构翻译**
  （`! X → eNot`、`X && Y → eAnd`），不重排、不化简。
- **多个无条件写**：合法（Verilog 块内 last-wins），fold 会保留最后一条的值（前面的被覆盖）。这是语义正确的，
  不发明诊断。

### 3.1 实测打印（example 的三个 Seq-1 case）

`seqWhenReg`（`init 3; when en { r := a }`）——body 的 mux 被 ANF 到 always 外，false 臂就是寄存器自己（hold）：

```verilog
module seqWhenReg (
  input wire en,
  input wire [3:0] a,
  output reg [3:0] r,
  input wire clk,
  input wire reset
);
  wire [3:0] cv0;
  assign cv0 = (en ? a : r);
  always @(posedge clk or posedge reset) begin
    r <= (reset ? 4'd3 : cv0);
  end
endmodule
```

`seqWhenElse`（`when sel { q := a } otherwise { q := b }`，init 0）——otherwise 条件是 `!sel`，后写在外层：

```verilog
  wire cv0;
  assign cv0 = (!sel);
  wire [3:0] cv1;
  assign cv1 = (sel ? a : q);
  wire [3:0] cv2;
  assign cv2 = (cv0 ? b : cv1);
  always @(posedge clk or posedge reset) begin
    q <= (reset ? 4'd0 : cv2);
  end
```

`seqWhenElseWhen`（`when en { sw := a } elsewhen sel { sw := b }`，init 1）——elsewhen 的 flat 条件是 `sel && !en`（inner-first）：

```verilog
  wire cv0;
  assign cv0 = (!en);
  wire cv1;
  assign cv1 = (sel && cv0);
  wire [3:0] cv2;
  assign cv2 = (en ? a : sw);
  wire [3:0] cv3;
  assign cv3 = (cv1 ? b : cv2);
  always @(posedge clk or posedge reset) begin
    sw <= (reset ? 4'd1 : cv3);
  end
```

> 与设计 §2.4.1 B/C 的语义形状一致：设计写的是 `next = reset ? init : (en ? d : q)`；本 printer 把 `body` 整体
> ANF 成 `cv` 临时 wire（与 Seq-0 的 body 规则相同，设计 §3.1），三目在 always 体内只引用该 wire。
> 语义等价：`cv` 是 PRE-STATE 的组合函数，NBA 在时钟沿采样旧值；复位臂选择常量初值，不经过 `cv`。
> 因此“复位三目绝不 ANF 到 always 外”的纪律（§3.4）仍成立：ANF 走的是 body 的**组合**部分，不含 reset。

## 4. 打印规则（canonical form，设计 §3.1）

每个寄存器**一条**非阻塞赋值，RHS 顶层是复位三目；组合 def 与所有次态 body（含 when 折叠出的 mux 链）都用现有
`coreVAnf` 在 always **外**做 ANF（临时名 `cv<k>`，计数跨组合 defs 与所有 body 连续）；always 体内只剩三目与原子名。

| 元素 | 文本 | 说明 |
|---|---|---|
| 组合端口/内部 wire | 沿用 `coreVPorts`/`coreVInners`/`coreVDefs` | 与 comb printer 同一套 helper |
| `output reg` 端口 | `  output reg [w-1:0] name` | 端口行即声明，不再重复打 `reg` |
| 内部 reg | `  reg [w-1:0] name;` | dInternal |
| 时钟端口 | `  input wire <clockName>` | 每个顺序 module 一条 |
| 复位端口 | 该域至少一个初值时 `  input wire <resetName>` | 无初值域没有复位端口（忠实 legacy；lowering 只产出全初值） |
| always 头 | `  always @(<edge> <clk> or <rstEdge> <rst>) begin` | `Async` 才含复位边；`Sync` 只在时钟沿采样复位 |
| 有初值 | `    name <= (<rstCond> ? <sizedInit> : <bodyAtom>);` | 初值 sized（`8'd7`），不再是无宽 `7` |
| 无初值（同域有复位） | `    name <= (<rstCond> ? name : <bodyAtom>);` | reset 期间 hold，显式写出（手工 SeqCore 才有此形态） |
| 无复位 | `    name <= <bodyAtom>;` | 域无初值时 |
| 组合 def | `  assign name = <atom>;` | 沿用 comb printer |
| **when 折叠的 body** | `  assign cv<k> = (<en> ? <v> : <cur>);` 链，最后 `name <= (rst ? init : cv<k>);` | 后写的 mux 在外层；false 臂逐层回落到寄存器（hold） |

**为什么复位三目绝不能 ANF 到 always 外（设计 §3.4）：** 异步复位边与连续赋值在同一时间步被触发，
IEEE 1364 不保证先后；若 `assign t = reset ? init : cv0; always … q <= t;`，事件体可能读到复位边之前的旧 `t`，
复位值被吞掉。三目留在事件体内时 `reset` 已是新值，结果与 `cv0` 新旧无关。测试
`seq_core_anfs_the_body_outside_and_keeps_the_reset_ternary_inside` 断言 `assign` 行不含 `reset ?`、且 `reset ?` 只出现一次。

## 5. ValidSeqCore 检查（设计 §2.7）

`lowerSeqCore` 在返回前调用 `seqCoreValid`；`seqVL` 入口**再查一次**（不信任调用者手工构造的 SeqCore）。

| # | 条件 | 实现 |
|---|---|---|
| V1 | reg 名互不重复、与 comb sig 不相交 | `seqRegsDisjoint` |
| V2 | 每个 next 的 target 是 reg、类型相等；每个 reg 恰一条 next | `seqNextsTargetOK` + `seqRegsCovered`（`seqNextCount = succ zero`） |
| V3 | 组合部分 well-formed/typed/无实例/无环；引用 ⊆ sigs ∪ reg 名；**次态 body（含折叠进来的使能名）同样只能引用 sigs ∪ reg 名** | `seqCombOK`（复用 core-sem 谓词）+ `seqDefsRefsDeclared` + **`seqNextRefsDeclared`（task-18 新增）** |
| V4 | 每条 body 可被 `coreVAnf` 接受；宽度 ≥ 1 | `seqVL` 中 `coreVAnf` 返回 `None` ⇒ `None`；lowering 拒绝 `w=0` |
| V5 | update 的域 = 声明域 | 结构性：plain `regAssign` 属 `md.cd`、`*Cd` 全拒；`seqRegsSingleDomain` |
| V6 | clk/rst 不在值端口；comb defs/body 不读它们 | `seqSigNamesReserved`/`seqRegNamesReserved` + `seqDefReadsClean`/`seqNextReadsClean` |
| V7 | 域按 (clockName, resetName) 去重；不一致回退 | 单域构造；`seqDomainEq`（全 5 字段）拒收手工多域 |
| V8 | 每个 reg **至少一条** update（Seq-1 放宽：when 链可以有任意多条）；不允许 update 指向非 reg | `seqRegsHaveUpd`（task-18：由 `seqNatEq (#reg, #upd)` 改为“每 reg 至少一条”）；更新目标已由 `seqUpdOf` 限定为 reg |
| V9 | 单域 / Async / RisingEdge / ActiveHigh / 全 `*Init` / 仅 hBits / 无 `*Cd` | `seqDomainSupported` + `seqScanRegDecl` |
| V10 | 无 mem/assert/instance/inout/组合 when/未知节点 | `seqStmtRejected` + `seqClockWhen` 分流 |
| V11 | `cv<k>` 临时名不与任何用户 sig/reg/clk/rst 名冲突 | `seqVTempCollision(seqVUserNames S, finalK)` ⇒ 冲突则 `None`（不做 ρ-renaming） |
| V12 | update 值宽 = LHS 宽 | 整寄存器写 + `toCore[r.ty]`（宽度不匹配即 `None`） |
| V14 | 同一 comb sig 不允许重复 `assign` | `seqNamesUnique(seqAssignLhsNames …)`（CombCore map 是 last-wins，Verilog 多驱动是 x，不猜） |

## 6. 验证（命令与实测）

### 6.1 构建

```text
$ cargo build --features l13a --bin l13a
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 7.51s
```

### 6.2 example（L13a，full prelude）

```text
$ target/debug/l13a.exe check examples/hdl_seq_core.typort --full-prelude --json
{"file":"examples/hdl_seq_core.typort","parse_errors":0,"verdict":"Ok","error":""}
```

stdout 9 段：seqCounter / seqDataReg / seqCombCtrl / **seqWhenReg / seqWhenElse / seqWhenElseWhen** /
seqLegacyReg / seqLegacyWhen / seqLegacyCond。前 3 与后 3 的语义与 task-15 一致；三个 Seq-1 case 走新路径，
三个回退 case **逐字**回退 legacy。example 内 6 条 rfl 合同（3 条 `lowerSeqCore` 成功判定、3 条回退 `str_eq` 相等）
全部通过——这些 rfl 在 elaboration 期真实归约整个 lowering/fold/回退链。

### 6.3 回归探针（未被改坏）

```text
$ target/debug/l13a.exe check examples/hdl_seq_core_probe.typort --full-prelude --json
verdict = "Ok"   parse_errors = 0   error = ""   （设计 §1.5 的 11 个 case 输出不变）
```

探针的结论都建立在 `lowerTopTree`（CombCore）与 `moduleTreeVLFromCore`/`moduleTreeVL` 上，
Seq-1 只动 `lowerSeqCore`/`moduleTreeVLFromSeqCore`，因此不受影响。

### 6.4 新测试套件

```text
$ cargo test --test hdl_seq_core_tests
running 11 tests
test seq_core_lowers_a_counter_to_the_canonical_always_form ... ok
test seq_core_anfs_the_body_outside_and_keeps_the_reset_ternary_inside ... ok
test seq_core_prints_a_data_register_next_to_combinational_anf ... ok
test seq_core_keeps_a_comb_only_module_on_the_existing_core_path ... ok
test seq_core_folds_a_when_enable_into_a_hold_ternary ... ok
test seq_core_folds_when_otherwise_with_the_later_write_outer ... ok
test seq_core_folds_elsewhen_with_the_flat_condition_from_the_tree ... ok
test seq_core_falls_back_to_legacy_for_a_register_without_init ... ok
test seq_core_falls_back_when_a_when_body_reads_its_register ... ok
test seq_core_falls_back_when_a_when_cond_reads_its_register ... ok
test seq_core_example_has_no_errors_on_l13a ... ok
test result: ok. 11 passed; 0 failed; 0 ignored; … finished in 4.07s
```

### 6.5 L13a examples gate / core printer 套件

```text
$ cargo test --test hdl_l13a_examples_gate
test result: ok. 1 passed; 0 failed; 0 ignored; … finished in 43.10s

$ cargo test --test hdl_core_printer_tests
test result: ok. 10 passed; 0 failed; 0 ignored; … finished in 5.58s
```

### 6.6 Reference 兼容（同一 prelude，L13 Reference 引擎）

```text
$ $env:RUST_MIN_STACK='67108864'
$ cargo test --lib L13_namespace::legacy_tests::test_examples_hdl_dir
test L13_namespace::legacy_tests::test_examples_hdl_dir ... ok
test result: ok. 1 passed; 0 failed; 0 ignored; 1538 filtered out; finished in 191.01s
```

这一条是**决定性**的：Reference 引擎装载同一份 `PRELUDE_HDL`（含 Seq-1 新增的
`SeqUpd.enable : Option[TExpr hBool]`/`seqCondOf`/`seqFoldUpds` 等声明），随后逐个跑
`examples/hdl/*.typort`（28 个）。它同时证明：(a) 新 prelude 在 Reference 下能完整装载/精化；
(b) 既有 HDL 例子没有因追加 prelude 而回归。(191 s 比 task-15 的 72.77 s 慢，原因是验证时
另有并行 agent 在同一工作树跑 cargo；不是 prelude 退化。)

### 6.7 FULL lib gate

```text
$ $env:RUST_MIN_STACK='67108864'
$ cargo test --lib L13_namespace::
run 1: test result: ok. 602 passed; 0 failed; 13 ignored; 0 measured; 924 filtered out; finished in 153.72s
run 2: test result: ok. 602 passed; 0 failed; 13 ignored; 0 measured; 924 filtered out; finished in 158.26s
```

602/0/13 与 task-15 的基线一致。以上 6.2–6.7 全部在**合并工作树**上实跑：

- **run 1**（6.2–6.7 的主体）编译点早于并行 task-19 的最后一轮 `hdl-core`/`hdl-verilog` 改动；
- **run 2**（`L13_namespace::` 全量 158.26 s、examples gate 71.30 s、printer 10.19 s、Reference sanity 158.55 s）
  在对方改动落定后对**当前合并树**完整复跑，同样全绿，且 `hdl_seq_core_tests` 11/11 与 example `verdict=Ok`
  在复跑前也已单独复测。

task-18 的 4 个交付文件在两轮验证期间未再修改（时间戳早于测试启动）。

## 7. 已知限制（诚实清单）

1. **语义层未实现、保持性未证。** 本文只交付 lowering + 打印 + 回退；设计 §2.6 的 `SeqState`/`seqEnv`/`seqEval`/
   `seqStep`/`seqReset`/`seqOut`、§4 的 S1–S8 引理与 step/reset/trace 定理都**不在**本切片。example 的 rfl 是
   **结构性**合同（lowering 成功、回退文本逐字相等），不是“打印保持语义”。在 S1/S3 证出来之前，SeqCore 与 comb printer
   同档：**更高置信度但未证**。
2. **工厂读寄存器的缺口（Seq-1 未解）。** `toCoreBitsOp`/`toCoreBool` 不接受 reg 声明，所以 body 或使能条件里
   直接写寄存器（`r := r + 1`、`when (r === 3)`) 会被降级成 legacy 节点并整体回退；example 用 `seqStateUInt` 显式把
   状态读进 typed core。这是**输入形态**的绕法，不是通用覆盖。widening 实验已被否（`docs/hdl-reg-leaf-experiment-rejected.md`）。
   注意：typed pre-state 读（`eVar r`）是支持的，且 SeqCore 语义就是 PRE-STATE 读。
3. **初值只接受 `literal`。** `sizedLiteral` 不被 `toCore` 接受；`regInit(expr)`（任意 Expr 初值）一律 `None` 回退。
4. **切片边界**：单域 / Async / RisingEdge / ActiveHigh；无部分写（Seq-2）、无 SInt/Bool 寄存器、无无初值寄存器、
   无 mem/assert/blackbox/instance/inout/组合 when/Verilog-compat/initial。
5. **无诊断原因枚举。** `lowerSeqCore` 只给 `Option`，回退原因是设计 §7.4-6 的 `SeqUnsupported` 枚举（未做）；
   用户看到的仍是“和以前一样”的 legacy 文本。
6. **`seqVL` 的复位条件只用 atom 文本。** `SeqReset.cond` 只接受 `eVar`/`eNot eVar`/`eBool`（`seqVBoolAtom`），
   从不 ANF；这是事件上下文纪律的一部分，但也意味着手工构造的奇异 cond 会被拒（回退）。
7. **单域打印。** `seqVL` 只按 `SeqCore.cd` 打一个 always 块；`seqRegsSingleDomain` 拒收域字段与 `SeqCore.cd` 不一致的
   手工 core。多域（S5-P4）未做。
8. **文字层未证（S8）。** `render` 生成的文本与真实 Verilog 的语义桥仍是信任基；Verilator 差分只能算经验证据。
9. **无 ρ-renaming。** V11 只做 `cv<k>` 撞名检测并回退，不改名；用户名字的合法性/关键字检查未做。
10. **多个无条件写会被折叠成最后一条。** 语义正确（Verilog 块内 last-wins），但前面那条写的值/副作用不留在文本里；
    没有诊断。若以后要做“可疑多驱动”警告，应放在独立诊断切片。
11. **性能未测。** 新 prelude 给全量装载增加若干声明（文件 1045 行）；未做装载时间/文本量对比。
12. **example 不在 gate 清单、也不在 Reference lib test 的范围内**（后者只遍历 `examples/hdl/*.typort`）。
    它在 `tests/hdl_seq_core_tests.rs` 里有专门套件；是否加进 gate 由 lead 决定。

## 8. 工作树说明

task-18 只改 4 个路径：`src/prelude/hdl/hdl-seq-core.typort`、`examples/hdl_seq_core.typort`、
`tests/hdl_seq_core_tests.rs`、`docs/hdl-seq-core-impl.md`（本文件）。
工作树内并行 agent（task-19）在同时改 `src/prelude/hdl/hdl-core.typort` / `hdl-verilog.typort`（tcore reg lvalue 切片）。
验证期间曾短暂观测到共享 prelude 因对方的中间态（`strInList` 重定义）而装载失败；对方修正后，本节两轮
（第一次在合并树快照上、第二次在对方改动落定后的当前树上）命令全部通过，602/0/13 两次一致。
本任务未触碰、也未回退对方的文件；最终 `git status` 只含 task-18 的 4 个路径 + 对方的路径（`hdl-core.typort`、
`hdl-verilog.typort`、`docs/hdl-reg-leaf-experiment-rejected.md`、`tests/hdl_reg_lvalue_tests.rs`）
+ 共享的 `.local/` 临时目录，未提交。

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
