# HDL SeqCore Seq-0：顺序核心的实体化（lowering + canonical printer）

> **task-15** · 2026-12-23 · 起点 HEAD `cb327126`（工作树内另有并行改动，见 §7）。
> 设计依据：`docs/hdl-seq-core-design.md` §2（SeqCore 类型）、§3（打印规则）、§5.1（Seq-0 切片）、
> §2.7（ValidSeqCore）。本文只记录**已落地**的部分与**实测**数据，未做的语义定理在 §6 明确列出。

## 0. 交付物与一句话结论

| 文件 | 行数 | 内容 |
|---|---|---|
| `src/prelude/hdl/hdl-seq-core.typort`（新） | 859 | `SeqReg`/`SeqReset`/`SeqNext`/`SeqCore` + `lowerSeqCore`/`seqVL`/`moduleTreeVLFromSeqCore` + 校验/扫描/打印 helper |
| `examples/hdl_seq_core.typort`（新） | 96 | 5 个 case：自引用计数器、数据寄存器 + 组合输出、纯组合对照、无初值回退、when 回退；4 条 rfl 合同 |
| `tests/hdl_seq_core_tests.rs`（新） | 176 | 7 个测试：打印形状、ANF/复位三目位置、组合对照、两类回退、L13a 无 ERROR |
| `src/L13_namespace/mod.rs` | +2 | `PRELUDE_HDL` 末尾追加 `hdl-seq-core`（单行 entry + 序注释） |
| `src/L13a_hybrid/prelude.rs` | +2 | 同上（两引擎同一顺序、同一份文件） |

**结论：** Seq-0 的 lowering、canonical 打印与逐字回退已落地并通过全部验证；
**语义保持性（`seqStep`/`seqReset`/trace、设计 §4 的 S1–S8）不在本切片，本文不做任何“已证”声称。**

设计 §5.1 的四条验收：

| # | 验收 | 状态 |
|---|---|---|
| 1 | 探针 `l13a check examples/hdl_seq_core_probe.typort --full-prelude --json` → Ok | **√ 复跑 Ok**（新 prelude 装载后） |
| 2 | 新 example 里 `SeqCore` 的 body/reset 与 legacy 文本的 **rfl 语义合同** | **未做**（需要 §4 的 `seqStep`/`seqEval` 语义层，见 §6）；本切片给的是**结构性** rfl：`lowerSeqCore` 成功判定 + 回退文本相等 |
| 3 | `str_eq (moduleTreeVLFromSeqCore m) <期望文本> = true` 的整段 golden rfl | **部分**：回退路径有整段 `str_eq` rfl；成功路径用测试的打印形状断言（`always` 头、`q <= (reset ? … : cv0)`、ANF 在 always 外），未把整段 golden 写成 rfl |
| 4 | when/mem 模块逐字回退的 rfl 证明 | **√**（`seqLegacyWhen`/`seqLegacyReg` 的 `str_eq … = true` 都是 rfl，且测试断言无 `cv*` 泄漏） |

## 1. 落点与 API

### 1.1 加载顺序

`hdl-seq-core` 用 `hdl-core-sem` 的 `CombCore`/校验/`coreVAnf`/`coreVDefs`/`coreVInners`/
`coreVChildMods` 等符号，因此**追加在两份 `PRELUDE_HDL` 的末尾**（设计 §5.3）：

- `src/L13_namespace/mod.rs`（Reference 引擎）
- `src/L13a_hybrid/prelude.rs`（L13a 引擎）

两处都是**单行 entry**，顺序一致；`hdl-seq-core` 之前的所有文件、之后只有 `show`，未改动任何既有顺序。

### 1.2 新增 API（全部 additive，旧 API 未改）

```typort
struct SeqReg   { name; ty: HType; dir: SigDir; cd: ClockDomain; init: Option[CoreBox] }
struct SeqReset { cond: TExpr hBool; value: CoreBox }
struct SeqNext  { target; ty: HType; body: TExpr ty; reset: Option[SeqReset] }
struct SeqCore  { name; cd: ClockDomain; comb: CombCore; regs: List[SeqReg]; next: List[SeqNext] }

def lowerSeqCore(md: ModuleDef): Option[SeqCore]
def seqVL(S: SeqCore): Option[String]
def moduleTreeVLFromSeqCore(t: ModuleTree): String
```

- `SeqReset.cond` 是该域的有效复位谓词（ActiveHigh → `eVar reset`，ActiveLow → `eNot (eVar reset)`），
  `value` 是寄存器初值按 `SeqNext.ty` 打包；`SeqNext.reset` 独立于 `body`，所以 printer 不需要“识别 TExpr 形状”。
- `SeqReg.dir` 区分内部 `reg`（dInternal）与 `output reg` 端口（dOut）；`SeqReg.init` 是初值，Seq-0 lowering 只产出 `Some`。
- `lowerSeqCore` 是**纯读取器**：`ModuleDef -> Option SeqCore`，不新增 builder 字段、不碰 `ModuleDef.mk` 调用点。
- `moduleTreeVL` 与 `moduleTreeVLFromCore` **逐字未改**；新入口是 `moduleTreeVLFromSeqCore`。

### 1.3 为什么从 `md.expr` 重读组合部分

含寄存器的 module 在 builder 里早已 `supported=false`（任一 `createReg*`/`regAssign` 落到 `coreRecordStmt` 的
`case _ => coreUnsupported`），`md.core.sigs/cur` 只保留**第一条寄存器语句之前**的部分，不可用。
`lowerSeqCore` 因此把 `md.expr` 逆成源序后：

1. 组合语句**重新喂给同一个 `coreRecordStmt` 钩子**（跳过寄存器声明与 `regAssign`），所以组合部分与
   “现有 core 能 lower 的组合 module”是**同一套规则、同一份代码**，没有第二套语义；
2. 寄存器声明、`regAssign` 由独立扫描收集。

组合部分随后用 `LowerValidatedCore` 的同一组谓词 + **放宽的引用规则**（引用 ⊆ sigs ∪ reg 名，设计 §2.7 V3）校验：
`coreSigsWellFormed` / `coreDefsWellFormed` / `coreDefsTyped` / `coreAcyclicC`（fuel = `succ #defs`，与 core-sem 一致）。

纯组合 module（无寄存器）**不进 SeqCore**：`lowerSeqCore` 返回 `None`，保持现有 core-first 路径（example case 3 用
`Eq (seqIsSome seqCombCtrlCore) false = rfl` 钉住）。

## 2. Seq-0 覆盖与拒绝表

### 2.1 覆盖（只做这些）

| 维度 | 接受 |
|---|---|
| 时钟域 | 只有 `md.cd` 一个域；`Async` + `RisingEdge` + `ActiveHigh`（`lowerSeqCore` 入口先用 `seqDomainSupported` 检查） |
| 寄存器声明 | `createRegWidthInit`（内部）与 `createOutRegWidthInit`（`output reg`），`hBits w`，`w ≥ 1` |
| 初值 | **必须是 `literal(v)`**；`toCore[hBits w]` 转成 `eBitsLit w`，reset 文本打成 sized literal（`4'd3`） |
| 时钟赋值 | 每寄存器**恰一条**无条件、全宽 `regAssign`（plain 形式 ⇒ 主域） |
| 组合部分 | 无 when 的 `assign`（到已声明、非输入的 comb sig）；重复驱动目标直接拒绝（设计风险 14） |
| 其它 | 无 `*Cd`、无 mem/assert/blackbox/instance/inout/switch/block/compat、无 `initial` |

### 2.2 拒绝（任一命中 ⇒ 整个 module `None`，逐字回退）

| 节点/形态 | 拒绝点 |
|---|---|
| `when` / `switch` / `block` | `seqStmtRejected`（flat when 链归属不可重建；§6 风险 10） |
| `regAssignCd` / 任一 `*Reg*Cd` 声明 | `seqStmtRejected` / `seqScanRegDecl`（多域在切片外） |
| `createMem` / `memWrite` / `assertExpr(Cd)` / `bbMarkerExpr` / `instance(WithPorts)` | `seqStmtRejected` |
| `createInOut` / `createInOutWidth` / `createSIntInOutWidth` | `seqStmtRejected` |
| `tcore` 作为顶层语句 | `seqStmtRejected`（保守：语句位置出现 tcore 不可分类） |
| 非 `*Init` 的寄存器（`createReg`/`createRegWidth`/`createOutReg*`/`createSIntReg*`） | `seqScanRegDecl` → `seqRegBad` |
| 初值非 `literal`（如 `regInit(a+1)`）、宽度 0 | `seqRegInit` → `seqRegBad` |
| `regAssign` 的 LHS 非整寄存器（`bitsel`/`partsel` 部分写） | `seqRegDeclName(lhs) = None` ⇒ `None` |
| `regAssign` 的 RHS 不能按寄存器 HType 转 typed core | `toCore[r.ty]` = `None` ⇒ `None` |
| `assign` 到寄存器名（compat `always @(*)` 形态） | coreRecordStmt 的 `coreAssignLhsName` 拒收 ⇒ `supported=false` ⇒ `None` |
| 组合 `when`、组合 def 读未声明名字、多驱动、组合环 | coreRecordStmt/校验 ⇒ `None` |

> **已知的输入形态限制（重要）：** 当前 typed 工厂的 `toCoreBitsOp` **不接受寄存器声明节点**，所以
> `r := r + 1` 在 elaboration 阶段会降级成 legacy `binary(r.expr, "+", literal(1))`，而 `toCore[hBits w]`
> 对 `binary` 返回 `None` ⇒ SeqCore 拒收。example 的计数器因此用 `seqStateUInt[4] "r"` 显式构造
> `tcore(corePack[hBits 4] (eVar "r"))` 再把状态读进 typed 表达式（见 example 头注释）。
> 这是**工厂侧**的覆盖缺口，不是 lowering 的语义问题；修复应让 `toCoreBitsOp` 接受 reg 声明（或 builder 记 typed 读），
> 属于后续切片。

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
- `seqVL` 自己还会因 `coreVAnf` 失败 / 临时名撞名 / 初值非 atom 返回 `None` → 同样回退（绝不发半截文本）。

## 3. 打印规则（canonical form，设计 §3.1）

每个寄存器**一条**非阻塞赋值，RHS 顶层是复位三目；组合 def 与次态 body 都用现有 `coreVAnf` 在 always **外**做 ANF
（临时名 `cv<k>`，计数跨组合 defs 与所有 body 连续）；always 体内只剩三目与原子名。

example case 1 实测文本（`moduleTreeVLFromSeqCore` 输出）：

```verilog
module seqCounter (
  output reg [3:0] r,
  input wire clk,
  input wire reset
);
  wire [3:0] cv0;
  assign cv0 = ($unsigned(r) + $unsigned(4'd1));
  always @(posedge clk or posedge reset) begin
    r <= (reset ? 4'd3 : cv0);
  end
endmodule
```

规则清单：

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

**为什么复位三目绝不能 ANF 到 always 外（设计 §3.4）：** 异步复位边与连续赋值在同一时间步被触发，
IEEE 1364 不保证先后；若 `assign t = reset ? init : cv0; always … q <= t;`，事件体可能读到复位边之前的旧 `t`，
复位值被吞掉。三目留在事件体内时 `reset` 已是新值，结果与 `cv0` 新旧无关。测试
`seq_core_anfs_the_body_outside_and_keeps_the_reset_ternary_inside` 断言 `assign` 行不含 `reset ?`、且 `reset ?` 只出现一次。

## 4. ValidSeqCore 检查（设计 §2.7）

`lowerSeqCore` 在返回前调用 `seqCoreValid`；`seqVL` 入口**再查一次**（不信任调用者手工构造的 SeqCore）。

| # | 条件 | 实现 |
|---|---|---|
| V1 | reg 名互不重复、与 comb sig 不相交 | `seqRegsDisjoint` |
| V2 | 每个 next 的 target 是 reg、类型相等；每个 reg 恰一条 next | `seqNextsTargetOK` + `seqRegsCovered`（`seqNextCount = succ zero`） |
| V3 | 组合部分 well-formed/typed/无实例/无环；引用 ⊆ sigs ∪ reg 名 | `seqCombOK`（复用 core-sem 谓词）+ `seqDefsRefsDeclared` |
| V4 | 每条 body 可被 `coreVAnf` 接受；宽度 ≥ 1 | `seqVL` 中 `coreVAnf` 返回 `None` ⇒ `None`；lowering 拒绝 `w=0` |
| V5 | update 的域 = 声明域 | 结构性：plain `regAssign` 属 `md.cd`、`*Cd` 全拒；`seqRegsSingleDomain` |
| V6 | clk/rst 不在值端口；comb defs/body 不读它们 | `seqSigNamesReserved`/`seqRegNamesReserved` + `seqDefReadsClean`/`seqNextReadsClean` |
| V7 | 域按 (clockName, resetName) 去重；不一致回退 | 单域构造；`seqDomainEq`（全 5 字段）拒收手工多域 |
| V8 | 每个 reg 至少一条 update；不允许额外 update | `seqAssemble` 先查 `#reg = #upd`（target 已被 `seqUpdOf` 限定为 reg），再 `seqBuildNexts` 每条 reg 找到 update；`seqRegsCovered` 复核 |
| V9 | 单域 / Async / RisingEdge / ActiveHigh / 全 `*Init` / 仅 hBits / 无 when / 无 `*Cd` | `seqDomainSupported` + `seqScanRegDecl` + `seqStmtRejected` |
| V10 | 无 mem/assert/instance/inout/未知节点 | `seqStmtRejected` |
| V11 | `cv<k>` 临时名不与任何用户 sig/reg/clk/rst 名冲突 | `seqVTempCollision(seqVUserNames S, finalK)` ⇒ 冲突则 `None`（不做 ρ-renaming） |
| V12 | update 值宽 = LHS 宽 | 整寄存器写 + `toCore[r.ty]`（宽度不匹配即 `None`） |
| V14 | 同一 comb sig 不允许重复 `assign` | `seqNamesUnique(seqAssignLhsNames …)`（CombCore map 是 last-wins，Verilog 多驱动是 x，不猜） |

## 5. 验证（命令与实测）

### 5.1 构建

```text
$ cargo build --features l13a --bin l13a
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 9.19s
```

### 5.2 新 example（L13a，full prelude）

```text
$ target/debug/l13a.exe check examples/hdl_seq_core.typort --full-prelude --json
{… "error":"", "file":"examples/hdl_seq_core.typort", "parse_errors":0, "verdict":"Ok"}
```

stdout 5 段：seqCounter / seqDataReg / seqCombCtrl / seqLegacyReg / seqLegacyWhen；前两个走新路径，
seqCombCtrl 走现有 core 路径，后两个**逐字**回退 legacy。example 内 4 条 rfl 合同（2 条 `lowerSeqCore` 成功判定、
2 条回退 `str_eq` 相等）全部通过——这些 rfl 在 elaboration 期真实归约整个 lowering/回退链。

### 5.3 回归探针（未被改坏）

```text
$ target/debug/l13a.exe check examples/hdl_seq_core_probe.typort --full-prelude --json
verdict = "Ok"   （设计 §1.5 的 11 个 case 输出不变）
```

### 5.4 新测试套件

```text
$ cargo test --test hdl_seq_core_tests
running 7 tests
test seq_core_lowers_a_counter_to_the_canonical_always_form ... ok
test seq_core_anfs_the_body_outside_and_keeps_the_reset_ternary_inside ... ok
test seq_core_prints_a_data_register_next_to_combinational_anf ... ok
test seq_core_keeps_a_comb_only_module_on_the_existing_core_path ... ok
test seq_core_falls_back_to_legacy_for_a_register_without_init ... ok
test seq_core_falls_back_to_legacy_for_a_when_driven_register ... ok
test seq_core_example_has_no_errors_on_l13a ... ok
test result: ok. 7 passed; 0 failed; … finished in 2.61s
```

### 5.5 L13a examples gate（48 个既有 example）

```text
$ cargo test --test hdl_l13a_examples_gate -- --nocapture
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 44.73s
```

48 = 20 条显式 typed-core/hdl 例子 + 28 个 `examples/hdl/*.typort`；新 example **不在**这份清单里
（清单归 lead 维护）；它由 `hdl_seq_core_tests` 覆盖。

### 5.6 Reference 兼容（同一 prelude，L13 Reference 引擎）

```text
$ $env:RUST_MIN_STACK='67108864'
$ cargo test --lib L13_namespace::legacy_tests::test_examples_hdl_dir
test L13_namespace::legacy_tests::test_examples_hdl_dir ... ok
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 1538 filtered out; finished in 72.77s
```

这一条是**决定性**的：Reference 引擎装载的是同一份 `PRELUDE_HDL`（含新文件），随后逐个跑 `examples/hdl/*.typort`
（28 个）。它同时证明了：(a) 新 prelude 在 Reference 下能完整装载/精化；(b) 既有 HDL 例子没有因追加 prelude 而回归。

### 5.7 Reference 引擎的两个加载期坑（这次踩到并规避，值得记录）

1. **前向引用不存在**：`lowerSeqCore` 直接调用后定义的 `seqLowerWith` 会让 prelude 装载失败
   （`name not in scope`）。修法是按依赖**倒序**定义：`seqAssemble → seqLowerParts → seqLowerWith → lowerSeqCore`；
   printer 段同理（always 头 helper 提前到端口 helper 之前）。
2. **中缀 `&&` 与 juxtaposition 的优先级**：L13a 接受 `a && f x`，Reference 把它读成 `(a && f) x`，于是
   `seqCoreValid` 的最后一个操作数 `&& seqCombOK S` 变成“期望 Boolean、找到 `SeqCore → Boolean`”：

   ```text
   examples/hdl/01-basics.typort: can't unify
     expected: Boolean
         find: (S': SeqCore) → Boolean @ 35: 21137
   ```

   （35 = `hdl-seq-core` 的 path_id，21137 = 该 def 的字节位置。）修法：中缀运算符后的 juxtaposition 应用一律加括号
   `&& (seqCombOK S)`。**这是本 prelude 唯一的 Reference 不兼容点**；其余写法（`let` 类型标注、类型参数投影
   `toCore[r.ty]`、GADT 匹配、List 递归）Reference 都接受。
3. 字符串拼接：新文件**没有用** `String + String`，全部走 `cvCat2/3/…/9`/`cvCatL`/`string_concat`（见 grep：文件里没有
   任何 ` + ` 代码）；这也避免了 `eSIntLit` 那类 Reference 加载失败（docs/ci-triage-2026-12-22.md）。

## 6. 已知限制（诚实清单）

1. **语义层未实现、保持性未证。** 本文只交付 lowering + 打印 + 回退；设计 §2.6 的 `SeqState`/`seqEnv`/`seqEval`/
   `seqStep`/`seqReset`/`seqOut`、§4 的 S1–S8 引理与 step/reset/trace 定理都**不在**本切片。example 的 rfl 是
   **结构性**合同（lowering 成功、回退文本逐字相等），不是“打印保持语义”。在 S1 证出来之前，SeqCore 与 comb printer
   同档：**更高置信度但未证**。
2. **工厂读寄存器的缺口。** `toCoreBitsOp` 不接受 reg 声明，所以 `r := r + 1`/`counter(8)` 这类自引用 body 会被
   elaboration 降级为 legacy `binary`，从而进不了 SeqCore。example 用 `seqStateUInt[4] "r"` 显式把状态读进 typed core；
   这是一个**输入形态**的绕法，不是通用覆盖。后续切片应让工厂接受 reg 读（或 builder 记 typed 读）。
3. **初值只接受 `literal`。** `sizedLiteral` 不被 `toCore` 接受；`regInit(expr)`（任意 Expr 初值）一律 `None` 回退。
4. **切片边界**：单域 / Async / RisingEdge / ActiveHigh；无 `when`（Seq-1）、无部分写（Seq-2）、无 SInt/Bool/无初值寄存器、
   无 mem/assert/blackbox/instance/inout/Verilog-compat/initial。
5. **无诊断原因枚举。** `lowerSeqCore` 只给 `Option`，回退原因是设计 §7.4-6 的 `SeqUnsupported` 枚举（未做）；
   用户看到的仍是“和以前一样”的 legacy 文本。
6. **`seqVL` 的复位条件只用 atom 文本。** `SeqReset.cond` 只接受 `eVar`/`eNot eVar`/`eBool`（`seqVBoolAtom`），
   从不 ANF；这是事件上下文纪律的一部分，但也意味着手工构造的奇异 cond 会被拒（回退）。
7. **单域打印。** `seqVL` 只按 `SeqCore.cd` 打一个 always 块；`seqRegsSingleDomain` 拒收域字段与 `SeqCore.cd` 不一致的
   手工 core。多域（S5-P4）未做。
8. **文字层未证（S8）。** `render` 生成的文本与真实 Verilog 的语义桥仍是信任基；Verilator 差分只能算经验证据。
9. **无 ρ-renaming。** V11 只做 `cv<k>` 撞名检测并回退，不改名；用户名字的合法性/关键字检查未做。
10. **性能未测。** 新 prelude 给全量装载增加 91 个声明（5 个类型 + 86 个定义，文件 859 行）；未做装载时间/文本量对比。
11. **example 不在 gate 清单、也不在 Reference lib test 的范围内**（后者只遍历 `examples/hdl/*.typort`）。
    它在 `tests/hdl_seq_core_tests.rs` 里有专门套件；是否加进 gate 由 lead 决定。

## 7. 工作树说明

本任务只改：`src/prelude/hdl/hdl-seq-core.typort`、`src/L13_namespace/mod.rs`、`src/L13a_hybrid/prelude.rs`、
`examples/hdl_seq_core.typort`、`tests/hdl_seq_core_tests.rs`、`docs/hdl-seq-core-impl.md`。
工作树内一度另有并行 agent 的改动（`examples/hdl_printer_subset_proof.typort`、`tests/hdl_printer_subset_tests.rs`），
本任务未触碰；gate 的最终一次运行（44.73s，1 passed）发生在这些改动也能通过的时刻。最终 `git status` 只含本任务的
6 个路径（2 个修改 + 4 个新增）+ 共享的 `.local/` 临时目录，未提交。

## 8. 复现命令

```powershell
cargo build --features l13a --bin l13a
target/debug/l13a.exe check examples/hdl_seq_core.typort --full-prelude --json
target/debug/l13a.exe check examples/hdl_seq_core_probe.typort --full-prelude --json
cargo test --test hdl_seq_core_tests
cargo test --test hdl_l13a_examples_gate
$env:RUST_MIN_STACK='67108864'
cargo test --lib L13_namespace::legacy_tests::test_examples_hdl_dir
```
