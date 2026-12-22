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
   可以在两处消费点 `list_reverse` 修好，但说明这是**全局读序**语义面。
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
2. typed 读集合的**源序**约定固定下来（`cirReads` 输出序 + 消费点约定），并加一条顺序钉住测试；
3. 再把寄存器叶子塞进转换器，最后同步 golden。

在那之前，SeqCore 的 natural-form 支持不划算。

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
- 剩余顺序不变：读集合源序约定（切片 2）之后再让转换器接受寄存器叶子（切片 3），golden 同步一并做。
