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
2. typed 读集合的**源序**约定固定下来（`cirReads` 输出序 + 消费点约定），并加一条顺序钉住测试；
3. 再把寄存器叶子塞进转换器，最后同步 golden。

在那之前，SeqCore 的 natural-form 支持不划算。
