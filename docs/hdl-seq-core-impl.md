# HDL SeqCore Seq-0 + Seq-1 + Seq-2 + Seq-3：顺序核心的实体化（lowering + canonical printer）

> **task-15**（Seq-0）· **task-18**（Seq-1）· **task-20**（Seq-2）· **task-23**（Seq-3）· 2026-12-23 ·
> Seq-3 起点 HEAD `ba4e2e30`（寄存器叶子已扩宽，见 task-22）。
> 设计依据：`docs/hdl-seq-core-design.md` §2（SeqCore 类型）、§2.3/§2.4（位手术 + when 折叠 + hold fallback）、
> §3（打印规则）、§5.1（Seq-0）、§5.2 S5-P2（Seq-1）、**§5.2 S5-P3（Seq-2：部分写 + SInt；Seq-3：无初值 +
> Bool + out-reg）**、§2.7（ValidSeqCore）。本文只记录**已落地**的部分与**实测**数据；未做的语义定理在 §7 明确列出。
> 被否掉的寄存器叶子实验见 `docs/hdl-reg-leaf-experiment-rejected.md`（该实验的结论已在 task-22 反转：
> 寄存器声明叶子现在是 typed-core 叶子，body/条件可以直接读自己的寄存器 = PRE-STATE）。

## 0. 交付物与一句话结论

| 文件 | 行数 | 内容 |
|---|---|---|
| `src/prelude/hdl/hdl-seq-core.typort`（新，task-15 建；task-18/20/23 扩展） | 1357 | `SeqReg`/`SeqReset`/`SeqNext`/`SeqCore`/`SeqUpd`/`SeqUpdKind`/`SeqLhs` + `lowerSeqCore`/`seqVL`/`moduleTreeVLFromSeqCore` + 校验/扫描/折叠/打印 helper |
| `examples/hdl_seq_core.typort`（新，task-15 建；task-18/20/23 扩展） | 440 | 27 个 case：Seq-0 计数器 / 数据寄存器 / 纯组合对照；Seq-1 when / when+otherwise / when+elsewhen；Seq-2 部分写（bit+slice）、gated 部分写、SInt 累加器、内部 SInt 寄存器、SInt literal 体；**Seq-3 无初值-有复位（hold-through-reset）、无初值-无复位、Bool 内部寄存器、Bool out-reg、无初值 SInt out-reg、1-bit 宽度形态 out-reg**；回退：额外时钟域、when body/条件读寄存器（已支持）、非 literal 下标、SInt 部分写、**mem、宽度不匹配的部分写值、时钟断言、实例、用户声明 clk 的 compat 形态** |
| `tests/hdl_seq_core_tests.rs`（新，task-15 建；task-18/20/23 扩展） | 671 | 30 个测试：打印形状（Seq-0/1/2 + Seq-3 的复位三目 / 无复位形态 / Bool 无宽度声明 / out-reg 端口不重复）、ANF/复位三目位置、组合对照、**十类回退**、L13a 无 ERROR |

> 装载点（task-15 落地、未变）：`src/L13_namespace/mod.rs` 与 `src/L13a_hybrid/prelude.rs` 的 `PRELUDE_HDL`
> 末尾各追加一条 `hdl-seq-core` entry（两引擎同一顺序、同一份文件）。

**结论：** Seq-0 的 lowering/canonical 打印/逐字回退、Seq-1 的 when/elsewhen/otherwise 使能折叠
（`foldl (en,v). eMux en v acc` + 显式 hold fallback）、Seq-2 的**静态部分写**（`bitsWrite` =「未动的高位段, v, 未动的低位段」）
与 **SInt 寄存器**（同 literal 初值纪律，typed SInt 次态体，`reg signed`/`output reg signed`），以及 Seq-3 的
**无初值寄存器复位端口规则**（同域有初值 ⇒ `rst ? eVar q : body`（复位期间保持）；整域无初值 ⇒ 无复位端口、次态就是 body）、
**Bool 寄存器**（`reg flag;` / `output reg flag`，次态 typed hBool）与 **out-reg 全覆盖**
（`createOutReg`/`createOutRegWidth`/`createSIntOutRegWidth` 及其 `*Init` 形态）均已落地并通过全部验证。
**语义保持性（`seqStep`/`seqReset`/trace、设计 §4 的 S1–S8）仍不在本切片，本文不做任何“已证”声称。**

设计 §5.1/§5.2 的验收对照：

| # | 验收 | 状态 |
|---|---|---|
| 1 | 探针 `l13a check examples/hdl_seq_core_probe.typort --full-prelude --json` → Ok | **√ 复跑 Ok**（209 行观测输出与设计 §1.5 一致） |
| 2 | 新 example 里 `SeqCore` 的 body/reset 与 legacy 文本的 **rfl 语义合同** | **未做**（需要 §2.6 的 `seqStep`/`seqEval` 语义层，见 §7）；本切片给的是**结构性** rfl：`lowerSeqCore` 成功/拒绝判定 + 回退文本相等 |
| 3 | `str_eq (moduleTreeVLFromSeqCore m) <期望文本> = true` 的整段 golden rfl | **部分**：回退路径有整段 `str_eq` rfl（8 个回退 case）；成功路径用测试的打印形状断言（bitsWrite 拼接、折叠 mux、复位三目、无复位形态、Bool 无宽度声明、ANF 位于 always 外、signed 声明等），未把整段 golden 写成 rfl |
| 4 | 切片外 module 逐字回退的 rfl 证明 | **√**（10 个回退 case 的 `str_eq ... = true` 都是 rfl，测试断言无 `cv*` 泄漏） |
| 5 | Seq-3 两条复位存在性分支都钉住 | **√**（`seqNoInitHold` 打印 `q <= (reset ? q : d);` 且有 reset 端口；`seqNoInitBare` 无 reset 端口/无边沿/无三目） |
| 6 | Bool 声明形态 + out-reg 端到端 | **√**（`reg flag;` 无宽度、`output reg flag` 端口即声明、无初值 SInt out-reg、1-bit 宽度形态 out-reg 的 `[0:0]` 声明） |

## 1. 落点与 API

### 1.1 加载顺序

`hdl-seq-core` 用 `hdl-core-sem` 的 `CombCore`/校验/`coreVAnf`/`coreVDefs`/`coreVInners`/
`coreVChildMods` 与 `hdl-core` 的 `TExpr`/converters/`coreBoxAt`/`tExprBaseName`，因此**追加在两份 `PRELUDE_HDL` 的末尾**（设计 §5.3）。
两处都是**单行 entry**，顺序一致；`hdl-seq-core` 之前的所有文件、之后只有 `show`。

### 1.2 新增 API（task-15 建立；task-18/20/23 只扩展内部形状与声明表）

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
`SeqReset.cond` 仍是该域的有效复位谓词（ActiveHigh → `eVar reset`），`value` 是初值按 `SeqNext.ty` 打包；
Seq-3 起 `value` 还可能是 `eVar q`（无初值寄存器在同域有复位时的“复位期间保持”）。

`SeqReg.init : Option[CoreBox]` 自 Seq-3 起是**两个分支**：`Some` = `*Init` 声明的 literal 初值；
`None` = 无初值声明（`createRegWidth` / `createOutRegWidth` / `createSIntRegWidth` /
`createSIntOutRegWidth`，以及 Bool 的 `createReg` / `createOutReg`）。**`init = None` 不代表没有复位**：
复位由**域**决定（§2.3）。

### 1.3 为什么从 `md.expr` 重读组合部分

含寄存器的 module 在 builder 里早已 `supported=false`，`md.core.sigs/cur` 只保留第一条寄存器语句之前的部分，不可用。
`lowerSeqCore` 因此把 `md.expr` 逆成源序后：

1. 组合语句**重新喂给同一个 `coreRecordStmt` 钩子**（跳过寄存器声明、时钟赋值与仿真断言），所以组合部分与
   “现有 core 能 lower 的组合 module”是**同一套规则、同一份代码**；
2. 寄存器声明、时钟赋值（含 when 包裹的、含部分写 LHS）由独立扫描收集；
3. **仿真断言（`assertExpr` / `assertExprCd` / when 包裹形态）是 verification-only，直接 DROP**，不喂给
   `coreRecordStmt`（它不建模 assert 节点，会 `supported=false`）——见 §2.4。

组合部分随后用 `LowerValidatedCore` 的同一组谓词 + **放宽的引用规则**（引用 ⊆ sigs ∪ reg 名，设计 §2.7 V3）校验。
纯组合 module（无寄存器）**不进 SeqCore**（`lowerSeqCore = None`），保持现有 core-first 路径。

## 2. 覆盖与拒绝

### 2.1 覆盖（只做这些）

| 维度 | 接受 |
|---|---|
| 时钟域 | 只有 `md.cd` 一个域；`Async` + `RisingEdge` + `ActiveHigh`（入口先查 `seqDomainSupported`） |
| 寄存器声明 | `createRegWidthInit` / `createOutRegWidthInit`（hBits）与 **`createSIntRegWidthInit` / `createSIntOutRegWidthInit`（hSInt，Seq-2）**；**Seq-3 追加无初值形态 `createRegWidth` / `createOutRegWidth`（hBits w）与 `createSIntRegWidth` / `createSIntOutRegWidth`（hSInt w）**；一律 `w ≥ 1` |
| Bool 声明 | **Seq-3：`createReg`（内部 `reg name;`）与 `createOutReg`（`output reg name`）→ hBool 状态变量，无初值形式** |
| 初值 | `*Init` 形态：**必须是 `literal(v)`**；hBits 走 `toCore[hBits w]`（`eBitsLit`），hSInt 走 `toCore[hSInt w]`（`eSIntLit`）；reset 文本打成 sized literal（`4'd3` / `8'd5`）。**无初值形态：`init = None`，是否带复位选择子按域判定（§2.3）** |
| 复位存在性 | **Seq-3：域里只要有一个 `*Init` 寄存器 ⇒ 该域有复位端口，所有无初值寄存器写 `rst ? eVar q : body`；整域无初值 ⇒ 无复位端口、次态就是 body**（`seqAnyInit` / `seqVHasRst`） |
| 时钟赋值 | 每个寄存器**至少一条**时钟赋值；LHS 可为整寄存器，或 **hBits 寄存器的静态位选/片选（Seq-2）**；每条可无条件，或由 `when`/`elsewhen`/`otherwise` 包裹（可与部分写混用） |
| 部分写的下标 | `bitsel(regDecl, literal i)` / `partsel(regDecl, literal hi, literal lo)` 且 `literal` 的 Nat 经 `nat_is_ground` 判定为 ground；要求 `lo ≤ hi < w`（V12′） |
| 部分写的值 | bit 写：RHS 经 `toCoreBool` 再 `eWord1`（恰好 1 位）；slice 写：RHS 经 `toCore[hBits (hi-lo+1)]`（恰好跨度位宽） |
| 整寄存器写值 | RHS 经 `toCore[r.ty]`（hBits 或 hSInt 成套转换；SInt：literal / `sa + sb` / resize / cast 等 typed SInt 路径已建的形状） |
| 使能条件 | typed Bool 叶子（`toCoreBool` 已经收的 tcore/mux/create*/literal/subSignal）；**外加** when context 折出的 `! X` 与 `X && Y` 包装（`seqCondOf` 精确结构化转换，不下推否定、不再化简） |
| 组合部分 | 无 when 的 `assign`（到已声明、非输入的 comb sig）；重复驱动目标直接拒绝（设计风险 14） |
| 其它 | 无 `*Cd`、无 mem/blackbox/instance/inout/compat、无 `initial`、无组合 when。**仿真断言不是拒绝项**：它是 verification-only，被 DROP（§2.4） |

> **`switch` 的说明**：surface `switch` 由 hdl 宏直接脱糖成 when/elsewhen/otherwise 链（不产生 `switch` Expr 节点），
> 所以 switch 驱动的时钟赋值在 tree 里就是若干条带 flat 条件的 `when(cond, regAssign, None)`；Seq-1/2 按同一套折叠处理
> （条件由构造互斥，last-wins 与 Verilog 一致）。`seqStmtRejected` 仍保留 `switch(_, _)` 拒绝，用于兜底真正的节点形态。

### 2.2 拒绝（任一命中 ⇒ 整个 module `None`，逐字回退）

| 节点/形态 | 拒绝点 |
|---|---|
| `regAssignCd` / 任一 `*Reg*Cd` 声明 | `seqStmtRejected` / `seqScanRegDecl`（多域在切片外） |
| 非时钟 `when`（body 是 `assign`/`memWrite`/嵌套 when…，即组合 when） | `seqClockWhen` false ⇒ `seqStmtRejected`；设计风险 10。**例外：body 是 `assertExpr(Cd)` 的 when 是 when 包裹的断言，不是组合 when，被 DROP（§2.4）** |
| 带 `Some elseBody` 的 when | builder 从不生成；`seqClockWhen`/`seqUpdScanWhen` 保守拒绝 |
| **非 literal / 非 ground 下标的位选、片选写** | `seqLhsOfExpr` 的 `seqGroundLit` 返回 `None` ⇒ `seqUpdBad` ⇒ 回退（绝不当静态位段猜） |
| **SInt 寄存器上的部分写** | `seqLhsOfKind` 只在 `hBits` 上建 `seqUpdPart`，`hSInt` 返回 `None` ⇒ 回退 |
| **越界/反向的位段**（`hi ≥ w` 或 `lo > hi`） | `seqIdxOK` false ⇒ 回退 |
| 部分写 RHS 无法按跨度宽度转换（**宽度不匹配**，如位段 2 位而 RHS 3 位） | `toCoreBool`/`toCore[hBits span]` = `None` ⇒ 回退，绝不截位（示例 `seqLegacyPartWide` 钉住） |
| 寄存器一次都没被写 | `seqRegsHaveUpd` false ⇒ `None`（V8） |
| `when` 的 RHS 不能按寄存器 HType 转 typed core | `toCore[r.ty]` = `None` ⇒ 拒绝 |
| `when` 的条件不能转 typed Bool | `seqCondOf` = `None` ⇒ 拒绝 |
| `createMem` / `memWrite` / `bbMarkerExpr` / `instance(WithPorts)` | `seqStmtRejected` |
| ~~`assertExpr(Cd)`~~ | **不再是拒绝项（§2.4）**：`seqSimAssertion` 在三处（`seqScanRegs` / `seqCombStep` / `seqUpdScan`）先跳过它，断言被 DROP |
| `createInOut` / `createInOutWidth` / `createSIntInOutWidth` | `seqStmtRejected` |
| `tcore` 作为顶层语句 | `seqStmtRejected`（语句位置出现 tcore 不可分类） |
| ~~非 `*Init` 的寄存器一律拒绝~~ | **已支持（Seq-3）**：`createReg`/`createOutReg`（Bool）与 `createRegWidth`/`createOutRegWidth`/`createSIntRegWidth`/`createSIntOutRegWidth`（无初值）都建 `SeqReg(init=None)`；`*Cd` 声明仍按本表第 1 行拒绝 |
| 初值非 `literal`（如 `regInit(a+1)`）、宽度 0 | `seqRegInit`/`seqRegInitSInt`/`seqRegNoInit`/`seqRegNoInitSInt` → `seqRegBad` |
| **用户自己声明与 `clk`/`reset` 同名的非 `dIn` 端口**（如 `output clk`） | `seqSigNamesReserved`（V6）⇒ `seqCoreValid` false ⇒ 回退（示例 `seqLegacyOutClk` 钉住）；同名的真实 `dIn` 端口则按 legacy 发射器的 `clk_out`/`reset_out` 优先规则去重（示例 `seqUserClkPort` 钉住） |
| **Async 域里未识别的复位门控写**：非 literal 复位值 / 部分写 / 一寄存器两条复位分支 / 寄存器同时带初值；或与复位谓词互补却没有对应分支的写；或其它读复位名的 enable | `seqSplitResets` = `None` ⇒ 回退（示例 `seqAsyncRstNonLit` / `seqAsyncRstPartial` / `seqAsyncRstTwo` 钉住）；识别成功的复位分支走 `SeqReset`（§10.6） |
| `assign` 到寄存器名（compat `always @(*)` 形态） | `coreRecordStmt` 的 `coreAssignLhsName` 拒收 ⇒ `supported=false` ⇒ `None` |
| 组合 def 读未声明名字、多驱动、组合环 | coreRecordStmt/校验 ⇒ `None` |
| ~~when body / when 条件直接读寄存器~~ | **已支持（切片 3）**：寄存器读是组合叶子，typed 转换器接受 `create*Reg*`；见 `docs/hdl-reg-leaf-experiment-rejected.md` |

> **历史输入形态限制（已在切片 3 解除）：** 切片 3 之前 typed 工厂的 `toCoreBitsOp`/`toCoreSIntOp` 不接受寄存器声明节点，
> 所以 `r := r + 1`、`when (r === 3) { … }` 里的 `r` 会降级成 legacy 节点并整体回退 legacy 打印器。
> 现在六个 `toCore*` 转换器都接受 `create*Reg*` 叶子（转换只贡献 `eVar name`；寄存器的时钟语义只在
> `regAssign`/`memWrite` 上），SeqCore 的次态体/使能在 PRE-STATE 环境里读该 `eVar`，等价于当拍旧值。
> example 的自引用计数器/累加器因此改成自然写法（`r := r + 1` 等），不再需要 `seqStateUInt`/`seqStateSInt`。

> **部分写的 LHS 形态**：自然写法 `r[0] := x` / `r.slice[2,1] := y` 在寄存器声明叶子上现在走 typed 工厂，
> tree 里是 `tcore` 左值（`eVar` / `eBitSel(a, ground)` / `eSlice(a, ground, ground)`，基座名经 `tExprBaseName`）；
> `seqLhsOfExpr` 同时接受 tcore 与 legacy `bitsel`/`partsel` 形态。cast/eResize 视图故意不分类
> （其视图类型不必等于寄存器类型，交给 RHS 转换拒绝）。`s.slice[hi,lo] := y`（SInt 部分写）仍在 Seq-2 之外：
> LHS 可渲染为 `s[2:1] <= y`，但位手术只对 hBits 建模，所以整体回退。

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

### 2.4 仿真断言：verification-only，从 datapath DROP（不是回退）

`assert` / `assertInfo` / `assertWarning` / `assertFatal` / `assertCd` 在 tree 里是
`assertExpr` / `assertExprCd` 语句（`when <enable> { assert(...) }` 落成 when 包裹形态
`when(enable, assertExpr(Cd), None)`）。它们**只做验证**：从不驱动 wire/寄存器，legacy
打印器只把它们发射进 `// synthesis translate_off` 的 `always` 块（`$display` / `$finish`，
`assertCd` 还会合成自己的时钟端口）。

核心打印器的合同是 **SYNTHESIZABLE datapath**，因此 seq reader 用 `seqSimAssertion`
识别这三种形态并在三处跳过（`seqScanRegs` / `seqCombStep` / `seqUpdScan`）：
模块照常 lower 成 SeqCore，打印出的文本里**没有任何 assert 痕迹**
（无 `translate_off`、无 `$display`、无 `TYPORT_ASSERT_`、无断言专用时钟端口）；
`moduleTreeVL` 仍是**仿真完整**的参考打印器（上面的断言块与 `assertCd` 端口都保留），
所以仿真闭环/诊断没有丢：断言条件仍然参与 hdl-check 的读集检查（check 读
`ModuleDef.expr`，与核心 lowering 无关）。

这条边界由测试钉住：

- `tests/hdl_seq_core_tests.rs::seq_core_drops_a_clocked_assert_from_the_datapath`
  （core 文本无 assert 痕迹 + legacy 参考文本保留 `translate_off` / `$display`）；
- `tests/hdl_core_printer_tests.rs::core_printer_drops_assertions_from_the_seq_datapath`
  （datapath 与无断言 twin 逐字相同）；
- `tests/hdl_core_printer_tests.rs::core_printer_falls_back_for_an_assert_only_module`
  （**只有断言、没有 datapath** 的 module：seq 没有寄存器可 lower、comb builder 仍拒绝
  assert 节点 ⇒ 逐字回退 legacy，断言块保留；绝不打印空 module）。

实测判据（为什么是这条边界）：`examples/hdl/26-assert.typort` 的 `aCounter`（reg + when +
顶层 assert + when 内 assert）去掉断言后 seq 可 lower（probe：`pBase seq=1 comb=0`），
而带断言的三个形态 `assertExpr` / `when(assertExpr)` / `assertExprCd` 在改前 **seq 全 0**
（`seqStmtRejected` / `seqCombOf`），所以才回退。详见
`docs/hdl-core-printer-coverage.md` 的 “Update 2026-12-25 (assert statements: dropped from the
 datapath, not a fallback)” 一节。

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

**复位选择子按域生成（Seq-3，设计 §2.3）：**

```text
hasRst(domain) = 域里至少一个 r.init = Some _        // seqAnyInit
next(q)        = hasRst ? eMux (rstEff cd) (r.init ?? eVar q) body
                         : body                    // 整域无初值 ⇒ 没有复位端口
```

`seqNextOf` 只查 `hasRst`，复位值取 `init`（有）或 `eVar q`（无），
所以同一条方程同时覆盖“有初值选初值”“无初值保持”。“复位期间清零”在这个实现里**构造不出来**
（无初值分支的 box 只可能是 `eVar q`）。测试 `seq_core_holds_an_init_less_register_through_the_domain_reset` 钉住三目，
`seq_core_prints_a_reset_less_domain_without_any_reset_port` 钉住“无复位端口 + 无三目”。

### 3.1 实测打印（Seq-2 的两个代表 case；Seq-3 形态见 §3.2）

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

### 3.2 实测打印（Seq-3 的代表形态）

`seqNoInitHold`（域里 `r` 有 `init 3`、`q` 无初值）——**复位端口存在，`q` 复位期间保持**：

```verilog
  reg [3:0] q;
  assign qCopy = q;
  always @(posedge clk or posedge reset) begin
    r <= (reset ? 4'd3 : d);
    q <= (reset ? q : d);      // 无初值：复位期间保持，绝不清零
  end
```

`seqNoInitBare`（整域无初值）——**没有复位端口、没有复位边、没有三目**：

```verilog
module seqNoInitBare (
  input wire [3:0] d,
  output reg [3:0] q,
  input wire clk          // 没有 reset
);
  always @(posedge clk) begin
    q <= d;
  end
endmodule
```

`seqBoolHold`（`reg flag = Bool;` + `when en { flag := a }`，同域 `r` 有初值）——**Bool 寄存器无宽度 + hold-through-reset**：

```verilog
  reg flag;
  assign flagOut = flag;
  wire cv1;
  assign cv1 = (en ? a : flag);
  always @(posedge clk or posedge reset) begin
    flag <= (reset ? flag : cv1);
  end
```

`seqBoolOutBare`（`output reg flag = Bool;`，整域无初值）——**端口行即声明，无重复 wire/reg**：

```verilog
module seqBoolOutBare (
  input wire en,
  input wire a,
  output reg flag,         // 无宽度，端口行就是声明
  input wire clk
);
  wire cv0;
  assign cv0 = (en ? a : flag);
  always @(posedge clk) begin
    flag <= cv0;
  end
endmodule
```

## 4. 打印规则（canonical form，设计 §3.1）

每个寄存器**一条**非阻塞赋值，RHS 顶层是复位三目；组合 def 与所有次态 body（含 when 折叠出的 mux 链、
部分写的 concat 链）都用现有 `coreVAnf` 在 always **外**做 ANF（临时名 `cv<k>`，计数跨组合 defs 与所有 body 连续）；
always 体内只剩三目与原子名。

| 元素 | 文本 | 说明 |
|---|---|---|
| 组合端口/内部 wire | 沿用 `coreVPorts`/`coreVInners`/`coreVDefs` | 与 comb printer 同一套 helper（hSInt 自动 `wire signed`） |
| `output reg` 端口 | `  output reg [w-1:0] name`；SInt：`  output reg signed [w-1:0] name`；**Bool：`  output reg name`（无宽度）** | 端口行即声明，不再重复打 `reg`；**Seq-3：Bool out-reg 的端口行就是唯一声明** |
| 内部 reg | `  reg [w-1:0] name;`；SInt：`  reg signed [w-1:0] name;`；**Bool：`  reg name;`（无宽度）** | dInternal，与 legacy `collectRegLines` 同形；**Seq-3 的 `createReg` 就是这一行** |
| 时钟端口 | `  input wire <clockName>` | 每个顺序 module 一条（追加到端口表末尾） |
| 复位端口 | 该域至少一个初值寄存器时 `  input wire <resetName>` | **整域无初值 ⇒ 没有复位端口**（忠实 legacy；`seqVHasRst` 按 `SeqNext.reset` 判定） |
| always 头 | `  always @(<edge> <clk> or <rstEdge> <rst>) begin` | `Async` 才含复位边；`Sync` 只在时钟沿采样复位 |
| 有初值 | `    name <= (<rstCond> ? <sizedInit> : <bodyAtom>);` | 初值 sized（`8'd7`），不再是无宽 `7` |
| **无初值 + 同域有复位** | `    name <= (<rstCond> ? name : <bodyAtom>);` | 复位期间**保持**（三目 false 臂 = 寄存器自己）；Seq-3 |
| **整域无复位** | `    name <= <bodyAtom>;` | `always @(posedge clk)`，没有复位边、没有三目；Seq-3 |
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
| V9 | 单域 / Async / RisingEdge / ActiveHigh / **hBits+hSInt+hBool，`*Init` 与 Seq-3 无初值形态均可** / 无 `*Cd` | `seqDomainSupported` + `seqScanRegDecl`（Bool：`createReg`/`createOutReg`；无初值 hBits/SInt 四种；`*Cd` 仍 `seqRegBad`） |
| V10 | 无 mem/instance/inout/组合 when/未知节点 | `seqStmtRejected` + `seqClockWhen` 分流（**仿真断言先被 `seqSimAssertion` DROP，不参与 V10**） |
| V11 | `cv<k>` 临时名不与任何用户 sig/reg/clk/rst 名冲突 | `seqVTempCollision` ⇒ 冲突则 `None`（不做 ρ-renaming） |
| V12′ | **部分写**：`lo ≤ hi < w`，值宽恰 `hi-lo+1`（bit 写 = `eWord1 b`；slice 写 `toCore[hBits span]`）；整写：值按 `r.ty` | `seqIdxOK` + `seqUpdKindOf` + `seqBitsWrite` 再查（防手工 SeqUpd） |
| V14 | 同一 comb sig 不允许重复 `assign` | `seqNamesUnique(seqAssignLhsNames …)` |

## 6. 验证（命令与实测，最终树）

### 6.1 构建

```text
$ cargo build --features l13a --bin l13a
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 7.55s
```

### 6.2 example（L13a，full prelude）

```text
$ target/debug/l13a.exe check examples/hdl_seq_core.typort --full-prelude --json
{"file":"examples/hdl_seq_core.typort","parse_errors":0,"verdict":"Ok","error":""}
（stdout 27 段；35 条 rfl 合同全部通过：19 条 lowering/组合对照判定 + 8 对回退判定与逐字文本相等；`[hdl]` 警告 0 条）
```

### 6.3 回归探针（未被改坏）

```text
$ target/debug/l13a.exe check examples/hdl_seq_core_probe.typort --full-prelude --json
{"parse_errors":0,"verdict":"Ok","error":""}   （209 行输出，设计 §1.5 的 11 个 case 不变）
```

```text
$ target/debug/l13a.exe check examples/hdl/01-basics.typort --full-prelude --json
{"parse_errors":0,"verdict":"Ok","error":""}
```

### 6.4 新测试套件

```text
$ cargo test --test hdl_seq_core_tests
test result: ok. 30 passed; 0 failed; 0 ignored; … finished in 35.80s
```

### 6.5 L13a examples gate / core printer 套件

```text
$ cargo test --test hdl_l13a_examples_gate
test result: ok. 1 passed; 0 failed; 0 ignored; … finished in 50.05s

$ cargo test --test hdl_core_printer_tests
test result: ok. 10 passed; 0 failed; 0 ignored; … finished in 4.62s
```

### 6.6 Reference 兼容（同一 prelude，L13 Reference 引擎）

```text
$ $env:RUST_MIN_STACK='67108864'
$ cargo test --lib L13_namespace::legacy_tests::test_examples_hdl_dir
test L13_namespace::legacy_tests::test_examples_hdl_dir ... ok
test result: ok. 1 passed; 0 failed; 0 ignored; 1538 filtered out; finished in 75.16s
```

这一条是**决定性**的：Reference 引擎装载同一份 `PRELUDE_HDL`（含 Seq-2 新增的 `SeqUpdKind`/`SeqLhs`/`seqBitsWriteExpr`/
`nat_is_ground` 下标判定，以及 **Seq-3 新增的 `seqRegNoInit`/`seqRegNoInitSInt`/`seqRegBool`/`seqRegScanOf` 与六个新声明 arm**），随后逐个跑 `examples/hdl/*.typort`（28 个）。
**Seq-2 期间实测过一次 Reference 兼容回归并已修掉**：`def seqIdxOK(w,hi,lo) = nat_lt hi w && (...)` 在 Reference 里按
“infix 比 juxtaposition 结合更紧”解析成 `nat_lt hi (w && ...)`（报 `'w': Nat has no object '&&'`），
改为 `(nat_lt hi w) && (...)` 后 Reference 装载恢复；装齐后本测试通过。

### 6.7 FULL lib gate

```text
$ $env:RUST_MIN_STACK='67108864'
$ cargo test --lib L13_namespace::
test result: ok. 602 passed; 0 failed; 13 ignored; 0 measured; 924 filtered out; finished in 151.94s
```

602/0/13 与基线一致（Elapsed 偏大是并行 agent 在同一工作树编译/跑测试所致，不是 prelude 退化）。

### 6.8 结论汇总

以上 6.2–6.7 全部在**当前合并工作树**（含并行 agent 的 `hdl-core`/`hdl-verilog`/`hdl-check` 改动）上实跑，全绿；
FULL lib gate 最终跑分 **602 passed / 0 failed / 13 ignored**，与基线一致。

## 7. 已知限制（诚实清单）

1. **语义层未实现、保持性未证。** 本文只交付 lowering + 打印 + 回退；设计 §2.6 的 `SeqState`/`seqEnv`/`seqEval`/
   `seqStep`/`seqReset`/`seqOut`、§4 的 S1–S8 引理与 step/reset/trace 定理都**不在**本切片。example 的 rfl 是
   **结构性**合同（lowering 成功/拒绝、回退文本逐字相等），不是“打印保持语义”。
2. **工厂读寄存器的缺口（已解除，切片 3）。** `toCoreBitsOp`/`toCoreBool`/`toCoreSIntOp` 现在接受 reg 声明叶子，
   body 或使能条件里直接写寄存器（`r := r + 1`、`when (r === 3)`）能进 typed core / SeqCore；
   `seqStateUInt`/`seqStateSInt` 已从 example 删除，自然写法与手工 typed 版输出逐字相同。
3. **初值只接受 `literal`。** `sizedLiteral` 不被 `toCore` 接受；`regInit(expr)`（任意 Expr 初值）一律 `None` 回退。
   无初值形态（Seq-3）没有初值可转，因此不受这条影响；它们是否带复位只由域决定。
4. **部分写的下标必须 ground literal，RHS 宽度必须恰等于位段宽度。** `literal` 里夹带 dangling/computed Nat（模块/impl 参数残留、`~0` 这类表达式）一律回退；自然的 `r.slice[2,1] := y` 在 surface 上就过不了宽度转换，手工构造的宽度不匹配 `regAssign(partsel(...))` 也在 lowering 里回退（绝不截位）。
5. **SInt 部分写不支持。** `s.slice[hi,lo] := y` 是合法的 hdl 表面形态，但 Seq-2 只对 hBits 建模位手术；SInt 回退（不猜符号位处理）。
6. **`bitsWrite` 无 CSE，文本按部分写条数平方级膨胀（~2^N）。** 语义正确；性能/文本预算另切片（设计风险 19）。
7. **切片边界**：单域 / Async / RisingEdge / ActiveHigh；`*Cd` 声明与 `regAssignCd` 一律回退；
   无 mem/blackbox/instance/inout/组合 when/Verilog-compat/initial；out-reg 必须被写（V8）。
   **仿真断言不是切片外形态**：它是 verification-only，核心打印器 DROP，legacy 参考打印器仍在
   translate_off 里发射（§2.4）。
   **Seq-3 已覆盖**：无初值 hBits/SInt（内部/out-reg）与 Bool（`createReg`/`createOutReg`）。
   **仍未覆盖**：Bool 的 `init` 表面形态（`output reg b = Bool init v` → `createOutRegWidthInit(_,1,_)`，
   ty 是 hBits 1，只接受 hBits-1 的 RHS；Bool 类型的 RHS（`eVar hBool`）没有到 hBits 1 的隐式转换，所以这类 module 回退）。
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

task-23 只改 4 个路径：`src/prelude/hdl/hdl-seq-core.typort`、`examples/hdl_seq_core.typort`、
`tests/hdl_seq_core_tests.rs`、`docs/hdl-seq-core-impl.md`（本文件）。未提交、未 push。
工作树内并行 agent 改 `src/prelude/hdl/hdl-core.typort` / `hdl-check*.typort` / `hdl-verilog.typort` 与各自测试；
本任务未触碰、也未回退这些文件。验证期间曾因 Seq-2 的一行 Reference 不兼容写法（`nat_lt hi w && ...`）短暂让
full prelude 在 Reference 下装载失败，已当场修正并复跑 Reference sanity（§6.6）。

## 9. 复现命令

```powershell
cargo build --features l13a --bin l13a
target/debug/l13a.exe check examples/hdl_seq_core.typort --full-prelude --json
target/debug/l13a.exe check examples/hdl_seq_core_probe.typort --full-prelude --json
target/debug/l13a.exe check examples/hdl/01-basics.typort --full-prelude --json
cargo test --test hdl_seq_core_tests
cargo test --test hdl_l13a_examples_gate
cargo test --test hdl_core_printer_tests
$env:RUST_MIN_STACK='67108864'
cargo test --lib L13_namespace::
cargo test --lib L13_namespace::legacy_tests::test_examples_hdl_dir
```

## 10. task-25：07-registers / 16-counter 回退诊断（2026-12-23）

覆盖报告里 `07-registers`（`regBasic`）与 `16-counter`（`counterFree`）长期被记为
`FALLBACK`（`core == legacy`）。诊断把两个文件分开：一个是**覆盖探针误判**，另一个是
**真实的 typed-core 转换缺口**。

### 10.1 07-registers `regBasic`：没有任何谓词拒绝，探针误判

`regBasic`（`output reg r = UInt[8]`、`input a = UInt[8]`、`r := a`，域里无初值）逐层检查：

```text
seqDomainSupported md.cd          = true   (Async / RisingEdge / ActiveHigh)
seqScanRegs md es lnil            = Some [ r : hBits 8, dOut, init=None ]
seqCombOf md es                   = Some CombCore (sigs = [a], defs = [])
seqScanUpds es regs lnil          = Some [ unconditional full write r := a ]
seqBuildNexts regs upds false     = Some [ r <= a, reset=None ]
seqCoreValid S                    = true
lowerSeqCore md                   = Some S      // 打印器走 SeqCore
```

所以它是**已经 lowering 成功**的 SeqCore 模块：`moduleTreeVLFromSeqCore` 打印
`always @(posedge clk) r <= a;`，只是整段正文没有任何复合节点，ANF 临时名个数为 **0**。
旧覆盖测试把「0 个 `cvN`」当成回退，又把 comb printer 的 `core == legacy` 当作证据，
因而把这一行误判为 FALLBACK。修复落在覆盖探针（改为直接探 `lowerSeqCore`/`seqVL`），
不在 SeqCore lowering；example 新增 case 28（`seqOutRegBare`，无条件无初值 out-reg）与
case 29（`seqOutRegWhenBare`，`when` 门控的无初值 out-reg；无复位三目、hold mux 仍在），
`tests/hdl_seq_core_tests.rs` 加对应两条断言，并用 example 的 `rfl` 合同钉住 `Some`。

### 10.2 16-counter `counterFree`：真实缺口在 helper 构造的 legacy 表达式

`counterFree` 的 `counter(8)` 生成 `createRegWidth`（无初值内部寄存器，Seq-3 已支持）：
寄存器声明、无复位域的 `seqAnyInit` 规则、自引用读（reg-leaf widening）都**不是**拒绝点。
逐步探针给出：

```text
seqScanRegs md es lnil = Some [ cnt : hBits 8, dInternal, init=None ]   // 声明 OK
seqCombOf md es        = None   // seqCombFold 的 supported = false
seqScanUpds es regs    = None   // seqUpdScan 有一条 seqUpdBad
lowerSeqCore md        = None   => FALLBACK
```

两个拒绝点都在 `toCore*` 对 **raw legacy Expr** 的转换上（不是声明形态）：

- `counter` 用 `binary(unary("~", v.expr), "==", literal(0))` 构造 `willOverflow`：
  `wrap := cnt.willOverflow` 进 `coreRecordStmt` 时 `toCoreBool` 没有 `unary`/`binary`
  构造子，`supported=false`，于是 `seqCombOf` 返回 `None`；
- `counter` 用 `binary(v.expr, "+", literal(1))` 构造自增写入：`seqUpdKindOf` 的
  `toCore[hBits 8]` 同样读不懂 raw `binary`，`seqScanUpds` 返回 `None`。

这不是 `hdl-seq-core` 的谓词写错，也不是 Seq-3 的无初值规则，而是**prelude helper 没有走
typed 运算符层**：surface `+` / `.not` / `===` / `&&` 的 impl 会发出 `tcore` 节点，
而 `counter` 直接用了 legacy 构造子。尝试把 `counter` / `counterInc` 改成 typed surface
运算符后，`counterFree` 与 `counterGated` 都能 lowering（实测 `lowerSeqCore = Some`，
legacy 打印逐字不变），但**Reference 引擎（`L13_namespace`）在 `quote_inner` 的
`lvl2ix` 处 `DanglingLevel` panic**：helper 把含有 `tcore CoreBox` 的 `Counter` 结构值
返回给调用方，Reference 的 quote/lvl 路径无法抽象该层。该改动已按 lead 要求
**整体回退**（`git checkout HEAD -- src/prelude/hdl/hdl-signals.typort`），`16-counter`
因此**保持 FALLBACK**；这是当前切片外的已知限制，不是被悄悄修好的行。

诚实记录：要再修 16-counter，需要让 `counter` 在不破坏 Reference quote 的前提下构造
typed 表达式（例如让 `Counter` 值只携带裸名字/不携带 `CoreBox`，或给 Reference 的
quote 路径补齐 tcore 层），这超出 task-25 的 hdl-seq-core 范围，另开切片。

### 10.3 覆盖分类器（不在本任务修改范围）

旧 `tests/hdl_core_coverage_tests.rs` 以「有 ANF 临时名」判定 CORE，因此 0 temp 的
核心打印（07 `regBasic`）必须被误判。task-25 的诊断证明该判据不成立；分类器改由直接
探测 `lowerCombCore`/`lowerSeqCore` + 发射器成功与否，由 lead 指定的另一任务落地。
本任务不编辑 `tests/hdl_core_coverage_tests.rs` 与 `docs/hdl-core-printer-coverage.md`。

### 10.4 验证（最终树，2026-12-23）

```text
target/debug/l13a.exe check examples/hdl_seq_core.typort --full-prelude --json
  -> {"parse_errors":0,"verdict":"Ok","error":""}

cargo test --test hdl_seq_core_tests
  -> 32 passed; 0 failed; 0 ignored; finished in 19.44s

$env:RUST_MIN_STACK='67108864'; cargo test --lib L13_namespace::legacy_tests::test_examples_hdl_dir
  -> 1 passed; 0 failed; 0 ignored; 1538 filtered out; finished in 78.00s

$env:RUST_MIN_STACK='67108864'; cargo test --lib L13_namespace::
  -> 602 passed; 0 failed; 13 ignored; 924 filtered out; finished in 249.16s
```

`16-counter` 最终仍为 FALLBACK（真实缺口如实记录在 §10.2，修复尝试已回退）；
`07-registers` 的 SeqCore 文本由新增 example case 28/29 与两条测试钉住。
未提交、未 push。

当前 HEAD 分类器（temp 判据）在最终树上的实测：

```text
cargo test --test hdl_core_coverage_tests -- --nocapture
  -> TOTALS: 28 files -> CORE 13, FALLBACK 12, SKIP 3
```

其中 `03-bitwise` 因并行 task-26 的 typed reduction/Bits wrapper 已生效而 CORE；
`07-registers` 仍被 temp 判据记成 FALLBACK。若改用「直接探 lowering」判据，
`07-registers` 应记 CORE（即 14 CORE / 11 FALLBACK / 3 SKIP）；分类器重写与 floor
由 lead 指定的另一任务落地，本任务不再改那两个文件。

### 10.5 task-37：16-counter 已修（typed counter helper；Reference seal 解除旧阻塞，2026-12-25）

§10.2 的结论（`counterFree` 回退、尝试 typed 化后又因 Reference `DanglingLevel` 整体回退）**已反转**：

- **Reference 封印解除旧阻塞。** 旧回退理由不是 L13a（L13a 实测 `lowerSeqCore = Some`），而是 L13 参考引擎在
  `quote_inner` 的 `lvl2ix` 处对「携带 `tcore CoreBox` 的 `Counter` 结构值」panic。`l13-ref` 现在默认关闭、参考
  引擎封印（不是 gate），所以只剩 L13a 的约束——**该阻塞不再适用**。
- **producer-side 修复（与 18-utils / 22-widthadapter 同一规则）。** `src/prelude/hdl/hdl-signals.typort` 的
  `counter` / `counterInc` 不再用裸 legacy 构造子，改走 typed surface 运算符：

  | 原 legacy 构造 | 新 typed 构造 | typed 节点 | legacy 打印文本（必须逐字不变） |
  |---|---|---|---|
  | `binary(v, "+", literal(1))` | `v + 1` | `tcore(eUBin(ubAdd, ...))` | `(cnt + 1)` |
  | `binary(unary("~", v), "==", literal(0))` | `v.not === 0` | `tcore(eEq(eUNot(...), eBitsLit))` | `(~cnt == 0)` |
  | `binary(en, "&&", ...)` | `enable && (...)` | `tcore(eAnd(...))` | `(en && (~cnt == 0))` |

  fallback 仍然存在，只是挪进了运算符内部：操作数不在 `toCoreBitsOp` / `toCoreBool` 白名单时，
  `tcoreUBin` / `tcoreCmp` / `tboolBin` 返回**原来的 legacy 节点**（绝不猜节点/宽度）。
- **零文本churn（硬要求）。** typed 节点的 `cirVL` / `exprVL` 渲染与历史 legacy 文本逐字相同（`eUBin` ->
  `(cnt + 1)`、`eUNot` -> `~cnt`、`eEq` -> `(~cnt == 0)`、`eAnd` -> `(en && ...)`、 elaboration literal 仍是
  十进制 `1` / `0`），`moduleTreeVL(counter(...))` 对每个消费者逐字不变。由
  `tests/hdl_core_printer_tests.rs::hdl_counter_keeps_the_legacy_printer_text_byte_identical` 钉住：example 里的
  `cvCounterLegacyBody` 用**改前的原始 legacy 构造子**搭同一 datapath（同名寄存器/端口），typed 模块的参考文本与
  孪生模块逐字节相等（仅模块名归一）。
- **负向钉子。** 同一 module 的原始 legacy 构造仍 `lowerSeqCore = None` 并逐字回退（无 `cv` 临时名）：
  `core_printer_falls_back_for_the_raw_legacy_counter_body`；这证明修复在 producer 侧，而不是给 converter 加了
  `binary`/`unary` 臂。

实测（L13a，2026-12-25）：

```text
16-counter counterFree:  lowerCombCore = None / lowerSeqCore = Some  -> CORE（seq）
16-counter counterGated: lowerCombCore = None / lowerSeqCore = Some  -> CORE（seq）
16-counter counterChain: lowerCombCore = None / lowerSeqCore = Some  -> CORE（seq）
legacy 文本（16a/b/c 经 moduleTreeVL）：与改前逐字相同
  counterFree:  assign wrap = (~cnt == 0); / cnt <= (cnt + 1);
  counterGated: assign wrap = (en && (~cnt == 0)); / if (en) begin
  counterChain: assign count = {hi, lo}; / if (~lo == 0) begin
```

covering 证据（新的 example case 与测试）：

| 文件 | 新增内容 |
|---|---|
| `examples/hdl_core_printer.typort` | `cvCounter`（`counter(4)`）/ `cvCounterGated`（`counterInc(4, en)`）/ `cvCounterLegacyBody`（原始 legacy 构造 → 负向回退），三个模块打印整段文本 |
| `examples/hdl_seq_core.typort` | case 30 `seqCounterFree` / case 31 `seqCounterGated`：`counter(8)` / `counterInc(8, en)`，`lowerSeqCore` 由 rfl 合同钉住 |
| `tests/hdl_core_printer_tests.rs` | 2 条精确文本 + 1 条零 churn + 1 条负向回退（flags `010100`） |
| `tests/hdl_seq_core_tests.rs` | 2 条精确文本（width 8，init-less 域：无 reset 端口/无三目；gated 带 hold mux） |
| `tests/hdl_core_coverage_tests.rs` | `CORE_FLOOR` 21 -> 22（实测 23，留一个 file slack；只升不降） |

回退链不变：`16-counter` 现在整文件三个 module 都走 seq core；`25-verilog-reset` 是仅剩的“需要新切片”的回退（§10 末尾的分类器实测 28 -> CORE 23 / FALLBACK 2 / SKIP 3）。

验证命令与实测见 `docs/hdl-core-printer-coverage.md` 新增小节的 Verification 段（本任务未提交、未 push）。

### 10.6 task-39: async active-low reset branch -> SeqReset (2026-12-25)

`25-verilog-reset` (`vCntAsync`) is the last FALLBACK outside the memory example, and it is now
CORE. The compat fold turns the explicit asynchronous reset branch

```
always @(posedge clk or negedge rst_n) if (!rst_n) q <= 8'h00; else q <= d + 8'h01;
```

into two plain clocked whens: one gated EXACTLY by the domain's effective reset predicate
(`eNot(eVar rst_n)` for ActiveLow) and one gated EXACTLY by its complement (the flat
`!!rst_n` condition). Folding those into next-state muxes would print a silently
SYNCHRONOUS reset, so the slice grew an explicit recognition pass instead:

- `seqRstEff cd` already builds the effective predicate; `seqBoolIsRstEff` /
  `seqBoolIsRstCompl` match it STRUCTURALLY (no simplification and no wrappers accepted, so
  a reset-named enable can never be half-modelled);
- `seqSplitResets` lowers a reset-gated WHOLE-register write with a closed printed literal
  (and a register that has no declaration init) to `SeqReset { cond = seqRstEff cd, value }`,
  drops the reset write from the body fold, and EMPTIES the enable of the exact complement
  write (it is the reset ternary's false arm);
- every other reset-gated shape (non-literal RHS, partial write, two branches, register with
  an init), a complement write without a branch, and any other enable that reads the domain
  reset name rejects the module -> the legacy printer, verbatim;
- `seqNextOf`/`seqBuildNexts` thread the recognised values (and `hasRst = anyInit || rsts != []`)
  into `SeqReset`, so the existing printer machinery prints `always @(posedge clk or negedge rst_n)`
  with `q <= (!rst_n ? 8'd0 : ...)`;
- only then was `seqPolarityOK` opened for ActiveLow (the ordering is the semantic guarantee);
- the compat fold's real `clk`/`rst_n` `dIn` sigs are deduped against the implicit SeqCore ports,
  mirroring the legacy emitter's `clk_out`/`reset_out` rule, and V6 rejects a reserved name
  only when it is NOT a `dIn` port.

Pinned in `examples/hdl_seq_core.typort` cases 32-36 and `tests/hdl_seq_core_tests.rs`:
async active-low lowers with the reset edge in the sensitivity list; non-literal / partial /
two-branch reset shapes fall back verbatim; a plain synchronous reset still prints
`always @(posedge clk)` with muxes. Coverage totals 28 -> CORE 24 / FALLBACK 1 / SKIP 3 and
