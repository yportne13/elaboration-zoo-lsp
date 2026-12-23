# 被否掉的实验：寄存器叶子进 typed 转换器（2026-12-23）

## 动机

Seq-0 的 `r := r + 1` 需要 typed 算子路径接受 `create*Reg*` 叶子；当时靠 `seqStateUInt` 手工喂
`eVar` 绕开。把六个转换器（`toCoreBool/Bits/UInt/SInt/BitsOp/SIntOp`）加上寄存器叶子，
就能让自指体自然降级。

## 实测收益

- `r := r + 1`、`acc := acc + a` 这类自然写法可以进 SeqCore（示例文本与手工版逐字相同）。
- 组合里的寄存器读（例如 `q := r`、`count < 100`）也进 typed core，打印变成显式 typed 形状
  （`($unsigned(count) < $unsigned(100))`、`8'sd2`），语义相同。

## 代价（实测，A/B 对照确认全部由该改动引起）

1. **hdl036_domain_mix**：typed box 的 `cirReads` 是 newest-first（`cirReads` 对 `eUBin` 先 a 后 b 但 cons 在前），
   typed 读集合进入图统计后 HDL036 的域集消息顺序翻转（`clkB/clkA` vs `clkA/clkB`）。
   当时的补丁方向是在两处消费点 `list_reverse` 修好；本切片改为从源头定序、消费点一律不再补偿（见文末「切片 2 落地」），这也说明这是**全局读序**语义面。
2. **verilog_compat m2_comb_reg_assign_routed_into_always_block**：`t[3:0] = a[7:4]` 的 LHS 经 `.slice` 变 tcore eSlice，
   `isRegExpr` 没有 tcore 臂 → 左侧被判成非 reg → 打印机发连续赋值（对 reg 非法）。
   可行的修法是让 hdl-ops 的 `.slice/.apply/.msb/.lsb` 在 **寄存器基座**时回退 legacy select；实测这又会牵动
   `m2_bitsel_read_write` / `test_hdl_lhs_bitsel` / `example_13_adder_tree` 等一批 golden 与路径。
3. **legacy_tests::test_hdl_mixed_reg_inits**：SInt reg 读进 typed 后打印 `8'sd2`（golden 更新即可）。

全量 lib gate 在修 (1)(2) 的过程中仍然是 591 passed / 11 failed（`m2_bitsel_read_write`、`test_hdl_lhs_bitsel`、
`example_13_adder_tree` 等），说明这条改动会穿透到打印/断言面，不是一个「几处小修」的切片。

## 结论

**回退**，保持 HEAD（`38176ee1` + `eb62f52f`）的绿色状态：Seq-0 继续用 `seqStateUInt` 这种显式前态 feed，
并在 `docs/hdl-seq-core-impl.md` 的「输入形状 gap」里如实记录。

要真正做这件事，正确顺序是先把这三件事作为**独立切片**推进：
1. 让 `isRegExpr`/打印侧能识别 tcore 左侧（例如引入 `CoreLhs` 或 `coreBoxLhsRegName`），而不是让 hdl-ops 回退；
   **（已完成，见文末「切片 1 落地」）**
2. typed 读集合的**源序**约定固定下来（`cirReads` 输出序 + 消费点约定），并加一条顺序钉住测试；**（已完成，见文末「切片 2 落地」）**
3. 再把寄存器叶子塞进转换器，最后同步 golden。

**三个切片现已全部落地**（切片 3 见文末「切片 3 落地」）：本改动正是按这个顺序做的，没有再回退。

## 切片 1 落地：tcore 寄存器左值识别（2026-12-23，本轮）

上面「正确顺序」第 1 条已作为**独立切片**实现，没有动六个 typed 转换器、没有改 hdl-ops 的
`.slice/.apply/.msb/.lsb`（回到 HEAD 的 legacy 回退），因此上面 (1)(3) 的读序/golden 面完全没被触碰。

### 机制

1. **名字恢复（hdl-core）**：`tExprBaseName`（+`coreBoxBaseName`）把 tcore 左值剥到基座信号名。
   `tExprViewName`（渲染用）扩展为「左值保持视图」：`eVar`、`eBitsToSInt`/`eSIntToBits`、`eWord1`、
   `eResize`；**故意不含** `eBitSel`/`eSlice`，所以 `t[3:0]` 的渲染仍保留方括号后缀。
   `tExprBaseName = tExprViewName + eBitSel/eSlice`，只供 reg-ness 判定，不参与渲染。
2. **声明表（elaboration 侧）**：`isRegExpr` 拆成两部分——`isRegDeclLeaf`（原十种声明构造子的
   语法判定，行为逐臂不变）+ tcore 臂：基座名在**当前正在构建的模块**（`ModuleTree` 头）的寄存器
   声明表里就判 reg。表由 `regDeclNames` 扫 `ModuleDef.expr` 得到（声明在 `createSignalExpr` 已记录），
   只读 `get_global_default`（与 pickAssign 的 HDV002 分支同款，避免声明期检查写入设计级全局）。
   纯 legacy 形状不扫表（先走 `isRegDeclLeaf`），只在 tcore 基座上付一次 O(声明数) 的查找。
3. **打印侧**：代码生成**不能**读 elaboration 的 `ModuleTree` 全局（打印时它已属于「当前无模块」或别的
   模块），所以在 `moduleDefVLPlain` 里从被打印 def 的 `md.expr` 自己算 `regSigs = regDeclNames md.expr`，
   用 `isRegExprIn(regSigs, lhs)` 决定 `assignLhsIsReg`，并把 `regSigs` 穿进 `assignsVL`/`alwaysVL` →
   `collectAssignLinesFiltered`/`collectAlwaysBodyLines`。
4. **左值渲染**：新增 `lvalueVL`（`tExprViewName` → 基座名，否则原样渲染），`assign`/`regAssign`/
   `regAssignCd` 三个渲染点统一使用。顺带修掉一个同源 bug：时钟块里 cast view 左值此前打印成
   `$signed(b) <= ...`（非法 Verilog 左值），现在是 `b <= $signed(...)`。

### 效果（钉住的样例）

| 写法 | 修复前 | 修复后 |
| --- | --- | --- |
| `b.asUInt[0] := x`（Bool reg） | `assign b[0] = x;`（连续赋值给 reg，非法） | `always @(posedge clk) begin b[0] <= x; end` |
| `b.asSInt := x.asSInt`（Bool reg） | `assign $signed(b) = $signed(x);` | `b <= $signed(x);`（时钟块内） |
| compat `always @(*)` 里的 `b.asUInt[0] := a` | `assign b[0] = a;` | `always @(*) begin b[0] = a; end` |
| `r.slice[3,0] := a.slice[7,4]`（UInt reg） | 已正确（legacy partsel） | 不变：`r[3:0] <= a[7:4];` |
| `y.slice[3,0] := a.slice[7:4]`（wire） | 已正确 | 不变：`assign y[3:0] = a[7:4];` |

### 测试与门禁

- 新套件 `tests/hdl_reg_lvalue_tests.rs`（7 条，L13a）：m2 compat 片选写不出现 `assign t`、wire 目标仍是
  `assign`、tcore 位选/片选/cast view 三种 reg 左值都是寄存器装载、compat `always @(*)` 内路由进合并块、
  legacy reg slice 不变。
- `cargo test --lib L13_namespace::verilog_compat_tests`：25 passed / 0 failed（`m2_*` 全绿）。
- 全量 `cargo test --lib L13_namespace::`：602 passed / 0 failed / 13 ignored（与基线一致）。

### 已知限制（本切片未覆盖）

- `isRegDeclLeaf` 仍保留历史的十臂，不包含 4 个显式时钟域 `*Cd` 寄存器构造子：Cd reg 的 `:=` 需要
  它自己的域，而 `regAssign` 只能落到模块默认域，所以没有顺手改（声明表 `regDeclName` 里包含 Cd 形态，
  供未来的 tcore 左值识别用）。
- 驱动事实层（hdl-check/hdl-check-graph）对 tcore 左值的识别仍未跟进：`b[0] <= x` 这类只驱动部分位的
  写法仍报 HDL003「output port never driven」（修复前发连续赋值时同样报，非本切片引入；属于驱动事实的
  另一个切片）。
- 剩余顺序不变：读集合源序约定（切片 2，**已完成**）之后再让转换器接受寄存器叶子（切片 3），golden 同步一并做。

## 切片 2 落地：typed 读集合的源序约定（2026-12-23，本轮）

上面「正确顺序」第 2 条已作为**独立切片**落地：没有动六个 typed 转换器，没有改任何打印文本，只把读序的
**唯一来源**固定在 `cirReads`，并禁止消费点再做补偿。

### 约定（单一来源）

`cirReads e acc`（hdl-core）返回 `e` 的读名字列表：**源码/从左到右顺序**，`acc` 接在整个前缀之后；返回列表
的头就是 `e` 的第一个读。例如 `eUBin(a,b)` -> a 在 b 前；`eMux(c,t,f)` -> c、t、f；`eConcat(a,b)` -> a、b；
`eInstOut(inst,port)` -> 单个 `inst_port`。

实现：`cirReadsRev` 保持原来的 cons 递归（newest-first 的收集 worker），`cirReads` 在边界 `list_reverse`
一次再 `list_append` 到 `acc`。Reverse 只出现在这一个 def 里；`cirReadsRev` 的文档明文禁止消费点补偿。

### 消费点（两处，均不补偿）

两个公开消费点本来就**逐名 PREPEND**（与 legacy `Expr` walker 完全同构），所以不需要也不允许再 `list_reverse`：

- `hdl-check` 的 `mfAddReads(coreBoxReads box, acc)`：`tcore` 臂把源序列表逐名 prepend 进 newest-first 的
  `reads`，HDL001 的迭代顺序与 legacy leaf 一致；
- `hdl-check-graph` 的 `addPendingNames(coreBoxReads box, ...)`：prepend 进 `pending` / `DriveSrc.srcs`；
  `domRoundSrcs` 按该顺序访读、`domUnionOne` 前插域，于是有效域集（和 HDL036 消息）恢复成源码顺序——
  **typed 路径现在与 legacy 路径输出同一顺序**（本切片前 typed 输出 `clkB/clkA`，legacy 是 `clkA/clkB`）。

HEAD（f8309309）的两处 `tcore` 臂本来就没有 `list_reverse`（被拒实验已回退）；本切片把「禁止消费点补偿」
写进两处代码注释，并保持调用形态不变。`cirReads` 的其余消费（hdl-core-sem 的 `coreConnReads` /
`coreReaches` / `coreAcyclic`、hdl-seq-core 的三条 predicate）只使用集合/布尔结果，源序同样安全。

### 钉住测试

新套件 `tests/hdl_read_order_tests.rs`（5 条，L13a `run_with_full_prelude`）：全部通过 check-graph 可见的
HDL036 域集消息断言**顺序**，并断言反向串不出现：

| # | 形状 | 读（源码序） | HDL036 消息 |
|---|---|---|---|
| 1 | `eUBin`：`q := wa + wb` | wa, wb | `clkA/clkB` |
| 2 | 嵌套 `eConcat`：`q := (wa ## wb) ## wc` | wa, wb, wc | `clkA/clkB/clkC` |
| 3 | `eMux`：`q := (sel.mux(wa, wb).into) + wc` | sel, wa, wb, wc | `clkA/clkB/clkC` |
| 4 | `eInstOut`：`q := (u.y + wb) >> 1` | u_y, wb | `clkA/clkB` |
| 5 | 混合：`q := (((sel.mux(wa, wb).into) + wc) ## wd) >> 1` | sel, wa, wb, wc, wd | `clkA/clkB/clkC` |

操作数是 `let w = UInt[8]`（`createWidth` 叶子，`toCoreBitsOp` 无条件转换），所以 typed 转换是构造性保证的；
带 `>> 1` 的两条用打印出的 `$unsigned(...)` 作为 typed-core 的独立取证。负控制：把 `cirReads` 临时换回
worker 的 newest-first 输出时 5 条全红（`clkB/clkA` / `clkC/clkB/clkA`），恢复后全绿——证明它们钉住的正是
这个唯一约定来源。

### 已知 caveat

- **eInstOut 的可观测性**：`eInstOut` 的读名是平坦名 `inst_port`（`cirReads`），而域表按名字索引、跨实例域
  不传播。测试用一个同名声明 wire（`u_y`，由 clkA 寄存器驱动）把该名字的**位置**暴露给 HDL036；它钉的是
  `cirReads` 的 eInstOut 叶子位置，不是跨模块域传播（后者本来就不存在）。未声明的平坦名仍会让 HDL001 报
  "read but never driven"（先前已知粗糙面，本切片未修）。
- **Cd 寄存器**：六个 typed 转换器仍不接受寄存器声明叶子（本切片没动；见切片 1 的 caveat），所以
  `ra + rb` 这类直接读 reg 的表达式仍走 legacy；`isRegDeclLeaf` 也仍不含四个 `*Cd` 构造子。测试因此用
  「reg -> wire -> typed 表达式」的形状。
- **HDL003**：tcore 左值的驱动事实仍未被 hdl-check(-graph) 识别（切片 1 的已知限制），本切片没有触碰。
- **打印面**：`cirReads` 只服务 selfcheck 的 read 集合，不参与 `cirVL`/`exprVL` 渲染；本切片不改任何打印
  文本（Reference golden `legacy_tests::test_examples_hdl_dir` 不受影响）。

### 测试与门禁（本轮实测）

- `target/debug/l13a.exe check examples/hdl/01-basics.typort --full-prelude --json`：`verdict: Ok`（基线 sanity）。
- `cargo test --test hdl_read_order_tests`：5 passed / 0 failed。
- 负控制（临时改坏 `cirReads` 后跑同一套件）：5 failed / 0 passed；恢复后 5 passed / 0 failed。
- `cargo test --lib L13_namespace::hdl_check_graph_tests`：30 passed / 0 failed / 1 ignored（31 条，1 条按基线 ignored）。
- `cargo test --lib L13_namespace::prelude_hdl_a_tests`：0 passed / 0 failed / 3 ignored（本套件 3 条在基线即 ignored：Reference Nat-param freeze）。
- 全量 `cargo test --lib L13_namespace::`：602 passed / 0 failed / 13 ignored（与基线一致）。
- `cargo test --test hdl_l13a_examples_gate`：1 passed / 0 failed（42.34s）。

全部命令都在 `RUST_MIN_STACK=67108864` 下运行，与门禁脚本口径一致。

最终复跑（冻结树）：共享 target 目录在一次并行 feature 构建后出现过 `link.exe` LNK2019（incremental 缓存混用，
与本切片源码无关）；`cargo clean -p elaboration-zoo-lsp` + `CARGO_INCREMENTAL=0` 干净重建后，
`cargo test --lib L13_namespace::` 仍为 **602 passed / 0 failed / 13 ignored**（编译 5m13s + 运行 151.86s），
同树上 `hdl_check_graph_tests` 30/0/1、`prelude_hdl_a_tests` 0/0/3 ignored、`hdl_l13a_examples_gate` 1/0、
`hdl_read_order_tests` 5/0、`l13a check examples/hdl/01-basics.typort` verdict=Ok 全部复跑通过。

时序说明：本轮验证与 task-20（Seq-2）在同一共享工作树上并行进行；该 agent 同时修改
`src/prelude/hdl/hdl-seq-core.typort` / `examples/hdl_seq_core.typort` / 其 docs+test（**本切片没有动这些文件**）。
上面的全量门禁是这些并行改动也绿的快照；随后单独复跑 `hdl_check_graph_tests`（会重编译最新源码）为
30 passed / 0 failed / 1 ignored，仍绿。两个切片的写集不相交（只有 .typort prelude 的 include_str 共享编译单元）。

## 切片 3 落地：寄存器叶子进六个 typed 转换器（2026-12-23，本轮）

上面「正确顺序」第 3 条已落地。前置条件 1（`f8309309`：`isRegExpr` 的 tcore 臂 + `lvalueVL` 认寄存器左值）与
前置条件 2（`55ee998d`：`cirReads` 单一源序边界，5 条顺序钉住测试）都在 master 上，读序与 LHS-reg 面不再翻转；
所以本切片只做转换器、示例与 golden，没有回退。

### 机制

六个转换器（`toCoreBool` / `toCoreBits[w]` / `toCoreUInt[w]` / `toCoreSInt[w]` / `toCoreBitsOp[w]` /
`toCoreSIntOp[w]`）接受寄存器声明叶子并转换成 `eVar name`：

| 转换器 | 接受的寄存器声明 | 宽度纪律 |
| --- | --- | --- |
| `toCoreBool` | `createReg` / `createOutReg`（构造上就是 1 bit）+ `createRegWidth*` / `createOutRegWidth*`（宽度必须为 1，`coreRegBoolLeaf`） | 非 1 bit 拒绝（不静默截断） |
| `toCoreBits` / `toCoreUInt` | `createRegWidth` / `createRegWidthInit` / `createRegWidthCd` / `createRegWidthInitCd` / `createOutRegWidth` / `createOutRegWidthInit` | `natDecEq` 宽度证明 |
| `toCoreSInt` | `createSIntRegWidth` / `createSIntRegWidthInit` / `createSIntRegWidthCd` / `createSIntRegWidthInitCd` / `createSIntOutRegWidth` / `createSIntOutRegWidthInit` | `natDecEq` 宽度证明 |
| `toCoreBitsOp` / `toCoreSIntOp` | 同上的宽度族 | 无 `natDecEq`（typed 工厂不变量已固定宽度；避免中性宽度匹配） |

注释写在 hdl-core 转换器标题处：**寄存器读是组合叶子**，转换只贡献存储名；`regAssign` / `memWrite`
才携带时钟语义。SeqCore 的次态体在 PRE-STATE 环境里读 `eVar r`（当拍旧值），legacy 打印机也渲染成裸名。

### 必要的小修：前置条件 1 的 SInt slice 缺口

SInt 的 `.slice[hi,lo]` 在 typed core 里是 `eBitsToSInt(eSlice(eSIntToBits eVar s, hi, lo))`（cast 包着 select）。
前置条件 1 的 `tExprBaseName` 只在顶层看 `eBitSel`/`eSlice`，`lvalueVL` 只剥 cast view，于是
`s.slice[2,1] := y` 的 LHS 会渲染成 `assign $signed(s[2:1]) = y;`（非法 Verilog，且不再是时钟装载）。
修法（**没有碰 hdl-ops 的 `.slice/.apply/.msb/.lsb`**）：

- `tExprBaseName` 递归穿过 `eBitsToSInt` / `eSIntToBits` / `eWord1` / `eResize`，cast 下的 select 仍能回到基座名；
- 新增 `cirLValueVL` / `coreBoxLValue`（hdl-core）：**去 cast、留 select** 的唯一 LHS 渲染器
  （`r[3:0]` / `s[2:1]` / `b[0]`），用 `string_concat`（Reference 无 `String + String`）；
- `hdl-verilog` 的 `lvalueVL` 改为调用 `coreBoxLValue`（2 行 + 注释），`assign` / `regAssign` 共用同一渲染器。

效果：`s.slice[2,1] := y`（Seq-2 不支持 SInt 部分写）仍逐字回退 legacy，并打印正确的 `s[2:1] <= y;`。

### 示例改造

`examples/hdl_seq_core.typort` 改用自然写法，删除 `seqStateUInt` / `seqStateSInt` 手工 feed：

- `r := r + 1`（seqCounter）、`acc := acc + inc`（seqSIntAcc / seqSIntInner）、`q := acc`；
- 输出文本与手工 typed 版**逐字相同**（既有 canonical 断言一条未动）；
- 原「body/条件读寄存器 ⇒ 回退」两个 case（`seqLegacyWhen` / `seqLegacyCond`）改为
  `seqWhenBodyRead` / `seqWhenCondRead`，pin 从「fallback 逐字相等」改为「`lowerSeqCore` 成功 +
  canonical SeqCore 形状」；新断言比旧断言更强（钉 hold mux / reset ternary / 每寄存器一条装载）。

### golden deltas（全部是表示层，语义不变）

| 测试 | 变化 | 语义 |
| --- | --- | --- |
| `hdl_assert_tests::assert_top_level_counter` | `if (!(count < 100)) begin` / `if (count >= 50) begin` → `if (!($unsigned(count) < $unsigned(100))) begin` / `if ($unsigned(count) >= $unsigned(50)) begin` | 操作数本来就是 UInt；`$unsigned` 只是把 Verilog 的自决定无符号性钉住，值不变 |
| `legacy_tests::test_examples_hdl_dir`（26-assert.typort） | 同上两行（+ 顶层断言取反那行） | 同上 |
| `legacy_tests::test_hdl_mixed_reg_inits` | `(reg_a + 1)` / `(reg_b + 2)` → `(reg_a + 8'sd1)` / `(reg_b + 8'sd2)` | sized signed literal 只钉宽度/符号，值不变 |
| `tests/hdl_seq_core_tests.rs` | 两条「读寄存器 ⇒ legacy fallback」测试改为 lowering 断言 | 行为按目标改变；新断言钉 canonical 形状，未删除/放宽断言 |

没有出现「非语义等价」的 golden 变化（SInt 部分写一度打印成非法 LHS，已由上面的小修消除并复验）。

### 门禁（本轮实测，`RUST_MIN_STACK=67108864`）

- `l13a check examples/hdl_seq_core.typort --full-prelude --json`：verdict=Ok
- `l13a check examples/hdl_seq_core_probe.typort --full-prelude --json`：verdict=Ok（probe 的
  `lowerTopTree=None` / `supported=false` / fallback 逐字相等的全部 rfl 通过——寄存器声明仍把 CombCore builder 翻成 unsupported，
  切片 3 没有把寄存器模块拉进 CombCore）
- `l13a check examples/hdl/01-basics.typort --full-prelude --json`：verdict=Ok
- `cargo test --test hdl_seq_core_tests`：19 passed / 0 failed
- `cargo test --lib L13_namespace::hdl_assert_tests::`：8 passed / 0 failed
- `cargo test --lib L13_namespace::legacy_tests::test_hdl_mixed_reg_inits`：1 passed / 0 failed
- `cargo test --lib L13_namespace::legacy_tests::test_examples_hdl_dir`：1 passed / 0 failed（Reference sanity）
- `cargo test --test hdl_reg_lvalue_tests`：7 passed / 0 failed
- `cargo test --test hdl_read_order_tests`：5 passed / 0 failed
- `cargo test --test hdl_core_printer_tests`：10 passed / 0 failed
- `cargo test --lib L13_namespace::verilog_compat_tests`：25 passed / 0 failed
- `cargo test --lib L13_namespace::hdl_check_graph_tests`：30 passed / 0 failed / 1 ignored
- 全量 `cargo test --lib L13_namespace::`：**602 passed / 0 failed / 13 ignored**（151.44s，与基线一致）
- `cargo test --test hdl_l13a_examples_gate`：1 passed / 0 failed（42.57s，49 个 examples）

所有命令都在 `RUST_MIN_STACK=67108864` 下运行。工作树上的改动：`hdl-core.typort`、`hdl-verilog.typort`（仅 LHS 渲染器接线）、
`hdl-seq-core.typort`（注释）、`examples/hdl_seq_core.typort`、`tests/hdl_seq_core_tests.rs`、
`src/L13_namespace/{legacy_tests,hdl_assert_tests}.rs`、本文与两份设计文档的过时「输入形状 gap」段落。**没有 git commit/push**。
