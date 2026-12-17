# HDL 预置库补齐（2026-12-17）

本轮把 HDL typort 预置库里三处「规范说已规划、实现是存根/缺 impl」的缺口补成真实实现，
并配示例、回归测试与语义仿真。改动只在 `src/prelude/hdl/*.typort`、`examples/hdl/`、
`tests/hdl_completion_tests.rs`。没有改 Rust 编译器，`bump_spine_iter` 孪生与 L07–L12
copy-forward 不适用（纯 prelude + 测试/文档）。

## 改前缺口（已 grep/read 确认）

| 缺口 | 位置（改前） | 状态 |
|---|---|---|
| `bcdAdd[d](a: Bcd[d], b: Bcd[d]) = a` 是 stub（忽略 `b`），注释称「刚性 Nat 下 `Bits[i*4]` 宽度依赖写不了」 | `hdl-misc-io.typort` | 本轮实现真正的 `d` 位波纹进位 BCD 加法 |
| `SInt * SInt` 无 `Mul` impl（只有 `SInt * Nat`） | `hdl-ops.typort` | 本轮实现，`w1 + w2` |
| Vec(HVec) 无 fill 工厂、无批量赋值 | `hdl-utils.typort` | 本轮实现 `vecFill*`、同规格 `:=`（`VecAssign`）、`Vec.foreach`（标量 fill 用 foreach） |

## 1. `SInt[w1] * SInt[w2] : SInt[w1 + w2]`

`hdl-ops.typort` 新增（与既有 `UInt` 的 `Mul` 完全镜像）：

```typort
impl[width1: Nat, width2: Nat] Mul[SInt[width1], SInt[width1 + width2]] for SInt[width2] {
    def *(that: SInt[width1]): SInt[width1 + width2] =
        SInt.mk(None, binary(this.expr, "*", that.expr))
}
```

- 语义依据：SpinalHDL 的 `SInt(w1) * SInt(w2) -> SInt(w1 + w2)`（与 `UInt` 同规则）。
  Verilog 两个操作数都是 signed（`wire signed` / `reg signed` / signed Expr），`*` 走有符号乘；
  结果声明宽 `w1+w2`，在足够宽的上下文（典型 `assign p = (a * b)`，p: SInt[w1+w2]）不截断。
- 测试：`sint_times_sint_has_sum_of_operand_widths`（4×4→8、3×5→8 的结构/位宽断言）；
  `sint_times_sint_rejects_a_result_width_other_than_w1_plus_w2`（SInt[4]*SInt[4] 不能赋给 SInt[4]）；
  Verilator 语义：`mulSim` 的 6 组有符号向量（-3*3=-9、-8*7=-56、-1*-1=1 …）。
- 与 `UInt` 一样，乘法是**上下文定宽**表达式：`assign p = (a*b)` 对；若把它当自决定表达式塞进
  concat 之类更窄上下文，Verilog 只会算 max(w1,w2) 位——这是既有 `UInt` 乘法的同一性质，本轮不改。

## 2. 多位 `bcdAdd`

`hdl-misc-io.typort` 新增 `BcdSum[d]` 与 `bcdAddDigits`，重写 `bcdAdd`：

```typort
struct BcdSum[d: Nat] { digits: Bits[d * 4]; carry: Bool }
def bcdAddDigits[total: Nat, d: Nat](a: Bits[total*4], b: Bits[total*4], i: Nat, carryIn: Bool, prefix: String): BcdSum[d]
def bcdAdd[d: Nat][bn: BindingName](a: Bcd[d], b: Bcd[d]): Bcd[d]
```

- **结构递归在 `d: Nat` 上**（`match d { zero …; succ(t) … }`，`succ` 分支里再 `match t` 区分
  「最后一位」与「还有高位」）：完全不需要类型级宽度算术。每一步用**绝对 digit 下标 `i`** 从
  **原始**操作数取 nibble（`partsel(a.zz_expr, literal(i*4+3), literal(i*4))`），所以生成的是
  `a[7:4]` 这种合法 part-select，绝不会出现 `a[7:4][3:0]` 嵌套选段（Verilog-2001 非法）。
- 进位：第 i 位 `r = bcdAddDigit(a_i, b_i, carryIn)`，把 `r.carry` 作为递归调用（i+1）的
  `carryIn`；`BcdSum.carry` 是最顶位的十进制进位（`bcdAdd` 丢弃它 = 模 `10^d` 截断，和
  `UInt + UInt` 一致；`bcdAddDigits` 可直接拿 carry）。
- **5-bit 原始和的截断**：`bcdAddDigit` 的 `sum` 类型是 `UInt[4]`，但它的 Expr 是 5-bit 的
  `+6` 修正算术（赋给 4-bit 信号时由 LHS 截断是对的）。放进拼接 `{hi, sum}` 时每个元素是
  自决定宽度，5-bit 会把高位数字挤错位。所以每一位先 `newUIntNamed(prefix + "_bcd" + i, 4)`
  再用 `:=` 赋值（4-bit LHS 截断），拼接用的是这根 4-bit wire。wire 名来自 `bcdAdd` 的
  `[bn: BindingName]`（let 绑定名，如 `let sum = bcdAdd(...)` → `sum_bcd0..`），所以每个调用
  用 `let` 绑定即有唯一名字（与 `readSync`/`bufferCCUInt` 同风格）。
- 语义依据：归纳地，第 k 位产生 `(a_k + b_k + carry_{k-1}) mod 10` 与进位；测试用 Verilator 对
  2 位（9 组向量）与 4 位（7 组）的十六进制 BCD 值逐一比对（含 0999+0001=1000 进位穿越、
  1999+0001=2000、9999+9999=9998、9999+0001=0000 溢出丢弃）。
- 测试：`bcd_add_two_digits_ripples_through_bcd_add_digit`（两个 4-bit wire + `{sum_bcd1, sum_bcd0}`
  + 高位表达式含低位 `> 9` 的进位 + 无嵌套 part-select）；`bcd_add_single_and_four_digits`
  （d=1 退化为单 wire，d=4 四位全序，`sum_bcd0` 在拼接 LSB 端）；
  `bcd_add_wire_names_come_from_distinct_let_bindings`（两次调用不撞名）。

## 3. Vec (HVec) fill 工厂、同规格向量赋值与 `foreach`

`hdl-utils.typort` 末尾新增；`vec.typort` 的 `Vec` 通用 impl 补 `foreach`：

- `vecFillUInt[w][bn](n): Vec[UInt[w]] n` / `vecFillBits[w][bn](n)` / `vecFillBool[bn](n)`：
  递归建 `n` 根新 wire（`<let>_0 .. <let>_{n-1}`，Vec 下标 k 即 `<let>_k`）。
- `def foreach(f: T -> Unit): Unit`（`vec.typort`）：按索引顺序在 elaboration 期展开 `f`
  于 Vec 的每个元素（`let _ = f x; xs.foreach f`）。对「把 `a: Vec` 的每个元素都赋值成
  同一个 `UInt` `b`」的写法是 `a.foreach(x => x := b)`。`foreach` 是通用 Vec 方法，
  不限于 HDL 元素类型。
- 同规格向量赋值：`trait VecAssign { def :=(that: Self): Unit }`，实例覆盖
  `Vec[UInt[w]] n` / `Vec[Bits[w]] n` / `Vec[SInt[w]] n` / `Vec[Bool] n`。它们都走
  `vecAssignWith`（沿共享长度结构递归，`dst[k] := src[k]`），所以 **`a := b` 两侧必须
  同长度、同元素种类、同宽度**；长度/宽度/种类不同是类型错误（不做 `Into` 转换或截断）。

**语义修正（上一版错了）**：上一版把 `impl[w, n] Vec[UInt[w]] n { def :=(that: UInt[w]) … }`
定义成「整向量 fill」——`a := b` 被写成标量填满 Vec，这不对。`:=` 是两侧同规格的 vec 赋值；
标量填满每个元素用 `foreach`。已删除上一版的 `vecAssignUInt/Bits/Bool`、
`vecSetUInt/Bits/Bool` 顶层函数与那个 `Vec[UInt[w]] n := UInt[w]` inherent impl。
（inherent 方法按 receiver 类型名注册、同名只能有一个；`VecAssign` 用的是 trait 实例，
由 typeclass 派发按元素类型分开，不再有 `redefine Vec.:=` 的障碍。）

测试 `vec_fill_same_spec_assignment_and_foreach` 断言 wire 名、`foreach` 的 `assign v_k = a`、
同规格 `w := v` → `assign w_k = v_k;`、以及 Bits/Bool 路径。`vec_scalar_fill_is_not_an_assignment`
钉住 `v := a`（UInt 标量）必须是类型错误；`vec_assign_requires_the_same_spec_on_both_sides`
钉住长度/宽度/元素种类不一致被拒；`vec_sint_assigns_elementwise` 覆盖 SInt 实例。

## 4. 示例与测试入口

- `examples/hdl/28-hdl-completion.typort`：28a SInt*SInt、28b 两位 bcdAdd、28c Vec fill + 同规格赋值 + foreach；
  它的源文本同时是 `hdl_completion_features_on_l13a_full_prelude` 的输入（`Engine::Reference`
  与 `Engine::L13a` 都 `load_prelude()` 全量 HDL prelude 后处理，0 error diagnostic）。
- `tests/hdl_completion_tests.rs`（11 个测试）：
  - 结构断言（`L13_namespace::run_with_prelude`，全量 HDL prelude）；
  - `hdl_completion_features_on_l13a_full_prelude`：**L13a 全量 prelude**（同时 Reference）；
  - `bcd_add_and_sint_mul_are_numerically_correct_in_simulation`：Verilator 真实仿真（找不到
    verilator 时按 `tests/sim_tests.rs` 的同一约定 skip）。

验证命令与结果：

```powershell
$env:CARGO_TARGET_DIR='C:\ezl-target'
cargo test --features l13a --test hdl_completion_tests
# test result: ok. 11 passed; 0 failed; 0 ignored
```

回归（既有示例/引擎门禁）：见文末「本轮实际运行的回归」。

## 5. 仍未做 / 遗留（诚实清单）

- `Stream.stage` / `Flow.stage`（`hdl-bus.typort`）仍是 identity 占位：payload 是任意 `T`，
  而本 prelude 的寄存器工厂按类型分派（`newUIntReg*`/`newBitsReg*`…），没有「任意 Data 的
  `RegNext` 型类」；真做成 `m2sPipe` 需要给 `Stream[T]` 一个类似 `LetNamed` 的 `Stage[T]`
  类型类并给 UInt/Bits/SInt/Bool/bundle 各写 impl，属于新机制，本轮未动。
  `hdl-stream` 已有 `streamM2sPipeUInt/Bits/Bool` 可用（按类型特化）。
- `Mem.readSyncCC(address, crossClock: Bool)`（`hdl-clock.typort`）仍是同域读：`Bool` 参数
  无法指定目标时钟域；真跨域用 `readSyncCCD(addr, outCd)` 或 `hdl-crossclock` 的
  `readSyncCCUInt`。
- `BlackBox` struct（`hdl-bus.typort`）仍是 vestigial 占位；可用路径是 `blackbox` 宏。
- `ClockArea` 未实现（模块级域 + 每寄存器域工厂已覆盖多时钟需求）。
- switch 对 enum 的自动穷尽性上报未接线（显式 `switchFinalEnum` 可用，是 Rust 侧 parser
  的 `$val:raw` matcher 问题，不在本轮写范围）。
- `docs/verilog-compat.md` 的未覆盖项（parameter 头/for/initial/generate/$display/延迟）未动。
- `bcdAdd` 的 wire 名依赖 `let` 绑定名（`bn: BindingName`）：空名（例如直接写在 `:=` RHS 而
  无 let）时名字退化为 `_bcd0…`，同模块多次调用会撞名；文档要求 `let sum = bcdAdd(...)` 使用。
- `bcdAdd` 不提供十进制溢出 carry 的公开 API（`bcdAddDigits` 可拿，但它的 `total/i/prefix`
  参数是对外的）；需要溢出请直接从 `bcdAddDigits(...).carry` 取。
- 没有 `vecFillSInt`（UInt/Bits/Bool 三种 fill 工厂已覆盖；SInt 可用 `vecFillUInt` 的 wire
  以 `asSInt` 复用，unchecked）。`VecAssign` 的 `:=` 已覆盖 SInt。
- 同规格 `:=` 目前只给 UInt/Bits/SInt/Bool 四种元素类型的 `Vec` 实例；`Vec[Bundle]` 等
  其它元素类型没有通用逐元素赋值实例（语言的泛型条件实例还不支持）——可写
  `v.foreach(x => x := value)` 或逐元素赋值。

## 6. 本轮实际运行的回归

```powershell
$env:CARGO_TARGET_DIR='C:\ezl-target'
cargo test --features l13a --test hdl_completion_tests
#   ok. 11 passed; 0 failed  （含 Engine::Reference + Engine::L13a 全量 prelude、Verilator 数值仿真）
cargo test --features l13a --lib test_examples_hdl_dir
#   ok. 1 passed; 0 failed  （全部既有 examples/hdl 的 L2 断言，证明 prelude 改动未破示例输出）
cargo test --features l13a --lib hdl
#   ok. 203 passed; 0 failed; 6 ignored
cargo test --features l13a --test l13_twin_examples_gate twin_and_reference_agree_on_hdl_example_verdicts
#   ok. 1 passed; 0 failed  （既有 24 个 examples/hdl 在 Reference 与 Twin 的 error 判定一致）
cargo test --features l13a --lib
#   ok. 1512 passed; 0 failed; 19 ignored  （Vec 语义修正后的全量 lib 回归）
```

说明：`--features l13a` 只为统一构建口径（`l13a` feature 本身仅打开 bench 入口；HDL LSP 引擎
`Engine::L13a` 默认编进 lib）。没有改 Rust 源码，因此没有 `bump_spine_iter` 孪生 / L07–L12
copy-forward 同步项；`legacy_tests::test_examples_hdl_dir` 与 203 个 hdl 过滤测试是既有输出
没有漂移的证据。新增示例 `examples/hdl/28-hdl-completion.typort` 不在 `legacy_tests` 的硬编码
examples 表里，由 `tests/hdl_completion_tests.rs` 直接回归（`twin_matches_reference_on_all_hdl_examples`
之类自动扫目录的套件也会扫到它；本轮未跑全量 twin 套件）。
