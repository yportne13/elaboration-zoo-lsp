# typed-core 打印修复报告（task-5）

日期：2026-12-22。起点：`master` HEAD `7ba2b7a9`（工作树干净）。
范围：`src/prelude/hdl/hdl-core.typort` 的 `cirVL` / `cirCondVL`。

## 0. 结论

1. **`eSIntLit`** 现在打印带宽度 signed 常量 `W'sdN`：`eSIntLit 4 1001` → `4'sd9`（4-bit −7），
   不再是 32-bit 的 `+9`。
2. **`eUCmp`** 的两侧、**`eShr` / `eShrVar`** 的左操作数都包上 `$unsigned(...)`（与既有
   `eUDiv/eURem` 的写法一致）。`cirCondVL` 的 `eUCmp` 去括号 arm 同步保留 `$unsigned`，
   所以 `when (sa.asUInt < sb.asUInt)` 也正确：`if ($unsigned(sa) < $unsigned(sb)) begin`。
3. 审计了所有 hBits 打印 arm（§3）。其余 signedness 相关边界（核心是 `eResize` 的
   context-width 依赖）**只记录、未修**，见 §6。

## 1. 问题

### 1.1 `eSIntLit` 打印洞（`docs/hdl-divmod-design.md` §4.2 / §7.2）

`eSIntLit(w, bits)` 的 `bits` 是 LSB-first 的 w 位补码位形，`cirEval` 也按 `vSInt(w,bits)`
（two's complement）解释它；旧 `cirVL` 却把它打成 `nat_to_dec (bitsToNat bits)`：

```text
旧:  case eSIntLit(_, bits) => nat_to_dec (bitsToNat bits)
新:  case eSIntLit(w, bits) => nat_to_dec w + "'sd" + nat_to_dec (bitsToNat bits)
```

- `eSIntLit 4 1001`（−7）旧文本 `9`。`$signed(9)` 是 **32-bit +9**，宽度和符号都丢了。
- 影响 `eSIntCmp`（本来就包 `$signed(...)`）和 `eSIntDiv/eSIntRem` 的 SInt 字面量操作数：
  `SInt[4] s; s < 9` 旧文本 `($signed(s) < $signed(9))`，`s=1111`(−1) 得 true，而 4-bit 的 `9`
  是 −7，`−1 < −7` 应为 false。`s < 0` 因为 0 无符号问题而偶然正确。
- 修后：`4'sd9` 是 4-bit signed 字面量，位形 1001，Verilog 语义就是 −7。
  `4'sd0` 是 4-bit signed 0（保持 `$signed(4'sd0)`，不再依赖 32-bit 上下文）。
- `cirEval`/`cirKey`/`cirReads` 都没动：语义和去重 key 本来就是对的，只有文本错。

### 1.2 `eSIntToBits` 之后的 signedness 漏口

`sa.asUInt` / `sa.asBits` 降低为 `eSIntToBits(eVar sa)`，而 `eSIntToBits` 的打印只是 `cirVL a`
（即裸名字 `sa`）。typing 侧它是 hBits，但 Verilog 侧 `sa` 的声明仍是 `input wire signed`：

- **`eUCmp`** 旧打印 `(a < b)`。Verilog 的 relational 只有**任一操作数 unsigned 才整式 unsigned**；
  两个操作数都来自 signed 声明 wire 时按 signed 比较。`sa.asUInt < sb.asUInt` 在
  `sa=1000`（asUInt 8）、`sb=0000` 时旧文本 `(sa < sb)` 为 true（−8 < 0），而 TExpr 的
  `ucmpBits ucLt 1000 0000` 是 false。
- **`eShr` / `eShrVar`** 旧打印 `(a >> n)` / `(a >> amount)`。严格说 IEEE 1364 的 `>>` **总是**
  逻辑移位（填充 0），同宽情形不自决定地出错（仿真实测 `sa=1000 >> 1` = 4 是对的）；
  真正的漏口在 **context-determined width**：例如 `(sa.asUInt >> 1).resize[8]` 旧文本
  `(sa >> 1)` 在 8-bit 赋值上下文里先把 signed 的 `sa` 符号扩展成 `0xF8` 再 `>> 1` = `0x7C`(124)，
  而 TExpr 是 4-bit `shiftRightBits 1000 1 = 0100` 再零扩展 = 4。
  修后 `($unsigned(sa) >> 1)` → 4（Verilator 仿真实测，见 §5）。
- 所以 `eUCmp` 是直接的比较语义漏口；`eShr/eShrVar` 按 unsigned-semantics pin 一起修
  （对又宽上下文和 `n = 0` 的边界都需要它）。
- `eUCmp` 还出现在 `when` 条件的 `cirCondVL` 专门 arm 里（它只去掉最外层括号）。不一起改，
  `if (a < b)` 会绕过 `cirVL` 的新 `$unsigned`。本修复同步了该 arm。

## 2. 方案比较与选择

候选 (a)：让 `eSIntToBits` 打印 `$unsigned(cirVL a)`。
最对称（`eBitsToSInt` 就是 `$signed(...)`），能恢复「hBits 文本一律 unsigned」的归纳不变量。
没有选，理由：

1. **语法**：Verilator 4.024 拒绝 `$unsigned(s)[0]`（`%Error: ... syntax error, unexpected '['`，
   已实测）。而 SInt 的 `msb/lsb/apply/slice` 都走 `eBitSel/eSlice(eSIntToBits x, ...)`；
   直接加 `$unsigned` 会让这些既有合法文本变语法错，需要额外「select 穿透 cast」的特判，
   候选 (a) 的波及面比看上去大。
2. **golden 波及**：所有 asBits/asUInt 文本、SInt Cat / abs / 复合 cast 文本都要变。
3. **不够**：它不修既有 `eResize` 的 context-width 依赖（例如 `(a << 1).resize[8]` 在 8-bit
   上下文按位宽重算）；那是一个独立的、既有的打印边界。

候选 (b)（**采用**）：在 unsigned-semantics 算子的 operand 上包 `$unsigned`。
与上一切片 `eUDiv/eURem` 已经采用的约定一致，改动局部、golden 波及可枚举。
具体：`eUCmp` 两侧；`eShr`/`eShrVar` 左操作数（移位量在 Verilog 里本来就按 unsigned 解释，
不需要包）；`cirCondVL` 的同名 arm 同步。`eUDiv/eURem` 已有 `$unsigned` 不动。

候选 (c)：审计其它 unsigned 语义 arm（§3）。结论写在 §6。

## 3. 代码改动（`src/prelude/hdl/hdl-core.typort`）

| 行 | 旧 | 新 |
|---|---|---|
| 809 | `eSIntLit(_, bits) => nat_to_dec (bitsToNat bits)` | `eSIntLit(w, bits) => nat_to_dec w + "'sd" + nat_to_dec (bitsToNat bits)` |
| 819 | `eUCmp`：`(a < b)` | `($unsigned(a) < $unsigned(b))` |
| 832 | `eShr`：`(a >> n)` | `($unsigned(a) >> n)` |
| 834 | `eShrVar`：`(a >> amount)` | `($unsigned(a) >> amount)` |
| 863 | `cirCondVL` 的 `eUCmp`：`a < b` | `$unsigned(a) < $unsigned(b)`（仍去最外层括号） |
| 797-800 | 旧注释「same shapes … byte-identical」 | 说明 signedness pin + `W'sdN` 的新注释 |

`eSIntToBits` 仍打印 `cirVL a`（未做 (a)）；`cirKey` / `cirEval` / `cirReads` 未动。

### 3.1 hBits 打印 arm 审计（候选 c）

| arm | 文本 | 从 `eSIntToBits` 来的 signed 文本是否还能害到值 |
|---|---|---|
| `eBitsLit/eUIntLit` | 无宽度十进制 | 既有边界：32-bit signed 常量；w ≤ 31 时数值正确（见 §6） |
| `eUNot` / `eUBin` | `~a` / `(a op b)` | 同宽 bit 结果与 signedness 无关；经 `eResize` 的宽度扩展会漏（§6） |
| `eUCmp` | **本次修** | 已 pin 两侧 `$unsigned` |
| `eBitSel` / `eSlice` | `a[i]` / `a[hi:lo]` | Verilog 的 bit/part-select 结果本来就是 unsigned，无漏 |
| `eWord1` | 1-bit | 无漏 |
| `eConcat` | `{a, b}` | 结果恒 unsigned，无漏 |
| `eResize` | `cirVL a` | **未修，仍是漏口**：靠 assignment context 的宽度；signed 文本会被符号扩展（§6） |
| `eShl` / `eShlVar` | `(a << n)` | 同宽 bit 结果无关；context-width 扩展时漏（§6） |
| `eShr` / `eShrVar` | **本次修** | 已 pin 左操作数 |
| `eSInt*`（Cmp/Div/Rem/Shr/Resize） | `$signed(...)` pin | 已 pin；`eSIntToBits` 仍裸名是根假设 |
| `eUDiv` / `eURem` | 两侧 `$unsigned` | 上一片已修 |
| `eMux` | `(c ? a : b)` | 同宽 bit 结果无关；经 `eResize` 时漏（§6） |
| `eEq` / `eNeq` | `(a == b)` | 同 type（同宽）bitwise 相等，signedness 无关 |

## 4. golden 波及（本次已改）

都是既有 text-only 期望值；由本次打印变化引起，逐条同步：

| 文件:行 | 旧 | 新 |
|---|---|---|
| `tests/hdl_shift_proof_tests.rs:52` | `assign yr = (a >> 2);` | `assign yr = ($unsigned(a) >> 2);` |
| `tests/hdl_shift_proof_tests.rs:54` | `assign vr = (a >> sh);` | `assign vr = ($unsigned(a) >> sh);` |
| `tests/hdl_shift_proof_tests.rs:56` | `assign yr = (b >> 3);` | `assign yr = ($unsigned(b) >> 3);` |
| `tests/hdl_shift_proof_tests.rs:58` | `assign vr = (b >> sh);` | `assign vr = ($unsigned(b) >> sh);` |
| `tests/hdl_shift_proof_tests.rs:117` | `assign yr = (a >> 1);` | `assign yr = ($unsigned(a) >> 1);` |
| `tests/hdl_shift_proof_tests.rs:119` | `assign vr = (a >> sh);` | `assign vr = ($unsigned(a) >> sh);` |
| `tests/hdl_typed_core_tests.rs:124` | `assign lt = (a < x);` | `assign lt = ($unsigned(a) < $unsigned(x));` |
| `tests/hdl_typed_core_edge_tests.rs:116` | `assign lt = (a < x);` | `assign lt = ($unsigned(a) < $unsigned(x));` |
| `tests/l13a_nat_param_freeze_extra_tests.rs:270` | `assign z = ((s + 1) + 1);` | `assign z = ((s + 8'sd1) + 8'sd1);` |
| `tests/l13a_nat_param_freeze_extra_tests.rs:271` | `assign f = ((a < b) && (a == b));` | `assign f = (($unsigned(a) < $unsigned(b)) && (a == b));` |
| `tests/hdl_divmod_proof_tests.rs:39` | `assign sqNat = ($signed(sa) / $signed(2));` | `assign sqNat = ($signed(sa) / $signed(4'sd2));` |

最后一条属于 task-7（divmod-w-proof）正在改的文件：我没有直接改它，跑了该 suite 发现失败后把
精确失败行与新旧文本发给了 owner，owner 已同步。其余 suite 的 golden 未受影响：`hdl_sint_extras_tests`
（`sb/su = s`、`s[7]`）在 (b) 方案下不变；`hdl_sint_proof_tests` 等也不需改。

## 5. 测试与证据

### 5.1 18 个 L13a suite（最终一次全量）

命令：`cargo test --test hdl_typed_core_tests --test hdl_shift_proof_tests --test hdl_typed_core_edge_tests
 --test hdl_typed_core_cirkey_tests --test hdl_contract_proof_tests --test hdl_hierarchy_core_tests
 --test hdl_inline_hierarchy_tests --test hdl_hierarchy_builder_tests --test hdl_uint_more_tests
 --test hdl_sint_ops_tests --test hdl_sint_proof_tests --test hdl_sint_extras_tests --test hdl_compose_proof_tests
 --test hdl_param_adder_tests --test hdl_divmod_proof_tests --test hdl_l13a_examples_gate
 --test l13a_nat_param_freeze_tests --test l13a_nat_param_freeze_extra_tests`

结果：**EXIT=0；18/18 suite ok；39 passed / 0 failed**。

| suite | passed |
|---|---|
| hdl_typed_core_tests | 5 |
| hdl_shift_proof_tests | 3 |
| hdl_typed_core_edge_tests | 2 |
| hdl_typed_core_cirkey_tests | 1 |
| hdl_contract_proof_tests | 1 |
| hdl_hierarchy_core_tests | 1 |
| hdl_inline_hierarchy_tests | 1 |
| hdl_hierarchy_builder_tests | 1 |
| hdl_uint_more_tests | 1 |
| hdl_sint_ops_tests | 1 |
| hdl_sint_proof_tests | 1 |
| hdl_sint_extras_tests | 3 |
| hdl_compose_proof_tests | 1 |
| hdl_param_adder_tests | 2 |
| hdl_divmod_proof_tests | 3 |
| hdl_l13a_examples_gate | 1 |
| l13a_nat_param_freeze_tests | 5 |
| l13a_nat_param_freeze_extra_tests | 6 |

新 suite `tests/hdl_print_fix_tests.rs`（不属于上面 18 个列表）：`cargo test --test hdl_print_fix_tests`
→ **3 passed / 0 failed**（打印 golden + Backend 0 ERROR + 直接 `cirVL` probe）。

### 5.2 CLI sanity

- `cargo build --features l13a --bin l13a` → 成功（exit 0）。
- `target/debug/l13a.exe check examples/hdl_sint_ops.typort --full-prelude --json` → `verdict: Ok`, `error: ""`。
- `target/debug/l13a.exe check examples/hdl_print_fix.typort --full-prelude --json` → `verdict: Ok`。
- 新 example 的打印（节选）：

```text
assign lt0 = ($signed(s) < $signed(4'sd0));
assign lt9 = ($signed(s) < $signed(4'sd9));
assign lt = ($unsigned(sa) < $unsigned(sb));
assign ge = ($unsigned(sa) >= $unsigned(sb));
assign shr = ($unsigned(sa) >> 1);
assign shrv = ($unsigned(sa) >> sh);
if ($unsigned(sa) < $unsigned(sb)) begin
```

### 5.3 Verilator 4.024 仿真（信任基实证）

用 L13a 打印的模块生成 Verilog，配 C++ harness，Verilator 4.024 `--cc --exe` 编译运行；
同例把旧文本（`$signed(9)`、裸 `sa`）替换回去再仿真做 A/B。

| 用例 | 旧文本 | 新文本 | 期望（TExpr 语义） |
|---|---|---|---|
| `s=0`, `s<9` | 1（错） | 0 | 0 |
| `s=1111`(−1), `s<9` | 1（错） | 0 | 0（4-bit 9 是 −7） |
| `s=1001`(−7), `s<9` | 1（错） | 0 | 0 |
| `s=1000`(−8), `s<9` | 1 | 1 | 1 |
| `sa=1000,sb=0`: `asUInt <` | 1（错） | 0 | 0 |
| `(sa.asUInt >> 1).resize[8]` sa=1000 | 124（错） | 4 | 4 |

新文本的全部实测值（`sim_probe`）：`LIT s=0 lt0=0 lt9=0`；`s=15 lt0=1 lt9=0`；`s=9 lt0=1 lt9=0`；
`s=8 lt0=1 lt9=1`；`s=7 lt0=0 lt9=0`；`U sa=8 sb=0 sh=1 lt=0 shr=4 shrv=4`；
`sa=7 sb=8 sh=2 lt=1 shr=3 shrv=1`；`sa=15 sb=0 sh=3 lt=0 shr=7 shrv=1`（全对）。

Verilator lint 对 `4'sd9` / `$unsigned` 的文本 exit 0（只有 MULTITOP warning）。
本机 Icarus 不可用：`iverilog` 直接 `STATUS_ENTRYPOINT_NOT_FOUND`（exit −1073741511，文档已记）。

`$unsigned` 参数是 self-determined：Verilator 实测 `$unsigned(s << 1)` 在 8-bit 输出上下文
里按 4-bit 移位算（`s=8` → 0）。这也是 §6 里 eResize 修法的一个线索。

## 6. 剩余风险（未修，需要 lead 决定）

1. **`eResize` 的 signedness + context-width 漏**：`eResize(a, _)` 仍打印 `cirVL a`。
   - `sa.asUInt.resize[8]` → 文本 `sa`，赋给 8-bit UInt 时会符号扩展：`sa=1000` → 248（TExpr 应 8）。
   - `(sa.asUInt << 1).resize[8]`：`sa=1000` 实测 240，TExpr `resizeUBits(shiftLeftBits 1000 1)=0`；
     `(sa.asUInt + sb.asUInt).resize[8]`：`sa=8,sb=0` 实测 248，应为 8。
   - 这不是本次引入：eResize 本来就把宽度交给 assignment context（design doc §19，旧 shape
     `assign z = a;`）。修它会动全部 resize golden，且 `$unsigned(a)[i]` 这种选择语法在
     Verilog-2001 不合法；需要单独设计（例如带优先级的 `cirVL` 上下文，或显式零扩展拼接）。
2. **其它 hBits arm 在宽上下文里仍会 signed 扩展**：`eShl/eShlVar/eUBin/eUNot/eMux` 文本在
   `eSIntToBits` 后仍带 signed（如 `eShl` 的 `(a << n)`）。同宽值本身没问题（signedness-
   敏感的消费者都已 pin），只经 `eResize` 这类宽度扩展会错（同 1）。所以**不能声称
   “所有 unsigned 语义都已闭合”**。
3. **`eBitsLit/eUIntLit` 仍打印无宽度十进制**：Verilog 把它们当 signed 32-bit 常量；
   w ≤ 31 时数值（正）一致；w ≥ 32 且最高位为 1 时依赖工具行为。既有边界（design doc §19.4），
   未纳入本 slice。
4. **Reference golden / legacy_tests 未改（只记录）**：`l13a ref examples/hdl/01-basics.typort --json`
   在本机报 `{"verdict":"Err","error":"can't unify"}`（连 basics 都不过），prebuilt lib test
   exe 跑到 `L13_namespace::legacy_tests::test_hdl_rotate` 也 stack overflow —— Reference 现不可用，
   无法验证。若 Reference 恢复，以下是受本次 4 个 arm 影响的静态 golden：`legacy_tests.rs:1481`
   `(a < b)`；`:1575` `(a >> sh)`；`:1625-1626` min/max 里的 `(a < b)`；`:1627` `(x >> 1)`；
   `:3458/3460` `r4 <= (s + 1);`（s 为 SInt[4] → `4'sd1`）；`:3487` rotateLeft 的 `(a >> 5)`；
   `:3488` rotateRight 的 `(a >> sh)`。未改这些文件。
5. 极端 `w=0` 的 `eSIntLit` 会打 `0'sd0`（不是合法 Verilog）；实际 HDL 里没有 SInt[0] 的来源，
   但如需严格可在打印 helper 里另说。
6. `eSIntLit` 用 Verilog-2001 sized signed literal（`4'sd9`）；已用 Verilator 4.024 lint+仿真接受。

## 7. 新增文件

- `examples/hdl_print_fix.typort`：`sintLitCmp4`（`s<0`/`s<9`）与 `sintCastCmpShr4`
  （`asUInt` 的 `<`, `>=`, `>> 1`, `|>> sh`）的 module + rfl 合同；`ucmpWhen4` 覆盖 `cirCondVL` 的 `when`
  条件 print；`println(moduleTreeVL(...))` 供 golden 断言。
- `tests/hdl_print_fix_tests.rs`：3 个测试（打印 golden + Backend 0 ERROR + 直接 `cirVL` probe）。
- `docs/hdl-print-fix-report.md`：本报告。

未改 `tests/hdl_l13a_examples_gate.rs`（按纪律留给 lead 加新 example）。
