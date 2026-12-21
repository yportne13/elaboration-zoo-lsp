# SInt 乘法行为级契约（sbMul）：rfl 证明记录（task-6）

> 2026-12-22 · 仓库 `F:/projects/hermes/elaboration-zoo-lsp` · 基线 HEAD `7ba2b7a9`
> 负责人：`sintmul-proof`（task-6）· 引擎：L13a（`--full-prelude`）
> 本任务改的文件：`examples/hdl_sint_proof.typort`、`tests/hdl_sint_proof_tests.rs`、本文件。
> `src/prelude/**` 零改动；`tests/hdl_l13a_examples_gate.rs` 未动（按约定由 lead 统一更新）。

## 0. 结论

- 在 `examples/hdl_sint_proof.typort` 新增两块：
  - `sintMulNat8`：`a: SInt[8]`，`m := a * 2`，结果 `SInt[8]`（`SInt[w] * Nat` 同宽规则）；
  - `sintMul8x8`：`a,b: SInt[8]`，`prod := a * b`，结果 `SInt[16]`（跨宽规则 `w1+w2`）。
  各带一条 lowering rfl（`isSomeCoreP … = true`）和一条行为级 rfl（builder 输出等于 `sbinBits sbMul …`）。
- **直接 `rfl` 就通过**，不需要改 `sbMul` 的 `natToBits[w] (bitsToNat x * bitsToNat y)` 语义，
  也不需要改成结构式 shift-add；本任务没有碰 `src/prelude`。
- L13a CLI（最终工作树）：`verdict: Ok`，`error: ""`，`parse_errors: 0`；
  输出含 `Eq[Boolean]::refl(Boolean::true)` ×7、`…false` ×2、`Eq[Vec[Boolean]…]::refl` ×11
  （其中宽度 16 的跨宽乘法证明行 ×1）。
- 18 个 L13a suite 全量重跑：**39 passed; 0 failed; exit 0**（详见 §4）。

## 1. 改了什么

### 1.1 `examples/hdl_sint_proof.typort`（+69 行）

沿用该文件已有风格：模块 → `lowerTopTree` 的 lowering rfl → 环境函数 → `Spec` → `rfl` 证明 → `println`。

```typort
module sintMulNat8 {
    input a = SInt[8]
    output m = SInt[8]
    m := a * 2
}
def sintMulNat8Built: Option[CombCore] = lowerTopTree(sintMulNat8.create.tree)
def sintMulNat8_lowers: Eq (isSomeCoreP sintMulNat8Built) true = rfl

def SIntMulNat8Spec(a: Vec[Boolean] 8): Type 0 =
    Eq (builtOutSIntN[8] sintMulNat8Built (envSIntMulNat8 a) "m")
       (sbinBits sbMul a (natToBits[8] 2))
def sintMulNat8_mul_ok(a: Vec[Boolean] 8): SIntMulNat8Spec a = rfl
```

```typort
module sintMul8x8 {
    input a = SInt[8]
    input b = SInt[8]
    output prod = SInt[16]
    prod := a * b
}
def sintMul8x8Built: Option[CombCore] = lowerTopTree(sintMul8x8.create.tree)
def sintMul8x8_lowers: Eq (isSomeCoreP sintMul8x8Built) true = rfl

def SIntMul8x8Spec(a: Vec[Boolean] 8, b: Vec[Boolean] 8): Type 0 =
    Eq (builtOutSIntN[16] sintMul8x8Built (envSIntMul8x8 a b) "prod")
       (sbinBits sbMul (resizeSBits a 16) (resizeSBits b 16))
def sintMul8x8_mul_ok(a: Vec[Boolean] 8, b: Vec[Boolean] 8): SIntMul8x8Spec a b = rfl
```

（上面 `Spec` 在源文件里各写在一行。）环境函数 `envSIntMulNat8` / `envSIntMul8x8` 用已有的
`coreSInt8Val` 注入对应宽度的 `vSInt`；输出投影复用已有 `builtOutSIntN`。
文件末尾追加 4 行 `println`：两条 lowering 和两条行为 rfl 的证明项。

### 1.2 `tests/hdl_sint_proof_tests.rs`

原断言是 `out.matches("Eq[Boolean]").count() >= 5` 与 `vec_lines >= 9`。现改为：

- `Eq[Boolean]::refl(Boolean::true)` >= 7（5 条 lowering + 2 条 4-bit compare 的真输出），
  并单独断言 `Eq[Boolean]::refl(Boolean::false)` >= 2（gt/ge）；
- `Eq[Vec[Boolean]` 开头的行 >= 11（7 arith + 2 resize + 2 乘法）；
- 新增 width-16 检查：`Eq[Vec[Boolean]` 开头且含 `(16)]::refl` 的行 >= 1（跨宽乘法证明确实打印出来了）。

Backend 无 ERROR 的原断言保留不变。没有改 gate 文件。

### 1.3 本文件（新增）

`docs/hdl-sint-mul-contract.md`。

## 2. 语义依据与合同形状

当前 `hdl-ops.typort` 的乘法 lowering：

- `SInt[w] * Nat`（`hdl-ops.typort:54-57`）：
  `SInt.mk(None, tcoreSIntBin[width] this.expr (literal(that)) sbMul "*")`；
- `SInt[w1] * SInt[w2]`（`hdl-ops.typort:65-68`）：
  `tcoreSIntBin[width1 + width2] (tcoreSIntResize[width2, width1 + width2] this.expr)
  (tcoreSIntResize[width1, width1 + width2] that.expr) sbMul "*"`。

语义（`hdl-core.typort:512`）：

```typort
case sbMul => natToBits[w] ((bitsToNat x) * (bitsToNat y))
```

`toCoreSIntOp` 对 `literal(v)` 产生 `eSIntLit w (natToBits[w] v)`（`hdl-core.typort:1695`）；
`eSIntResize` 的 denotation 是 `sresizeVal … w2`，即 `vSInt(w2, resizeSBits bits w2)`（`hdl-core.typort:771`）。
所以两条合同正是把 builder 实际 lowering 后的输出归约到：

- `sbinBits sbMul a (natToBits[8] 2)`（同宽 `SInt[8]*Nat`）；
- `sbinBits sbMul (resizeSBits a 16) (resizeSBits b 16)`（`SInt[8]*SInt[8] → SInt[16]`）。

为什么这个 `sbMul` 公式确实是「补码乘法」：`bitsToNat` 是无符号 LSB-first 值；宽度 w 的
补码有符号值 `X = bitsToNat x − msb(x)·2^w`，故 `bitsToNat x ≡ X (mod 2^w)`。
`natToBits[w]` 取低 w 位（模 `2^w`），于是 `sbinBits sbMul x y` 是 `X·Y mod 2^w` 的补码位形。
对 `SInt[w]*Nat`：结果宽 w，`literal(v)` 是 `natToBits[w] v`，合同就是 `X·v mod 2^w`。
对 `SInt[w1]*SInt[w2] → SInt[w1+w2]`：符号扩展保持值模 `2^(w1+w2)`；且
`|X·Y| ≤ 2^(w1−1)·2^(w2−1) = 2^(w1+w2−2) < 2^(w1+w2−1)`，积总能放进 `SInt[w1+w2]`，无截断歧义。
（这是按 `sbMul` 现有定义写的**定义级合同**，与同文件 `+/-/&/|/^` 的 `sbinBits sbAdd …` Spec 同型；
不是另写一个乘法器再证等价。没有用 trusted / axiom / 特判。）

## 3. 为什么直接 rfl 能过（没有 stuck）

担心的点是 L13a 的 Nat 原语是 word-size，`natToBits` 在符号参数上会 stuck。实际上：

- 展开 lowering 的 denotation 后，等式左边（builder 输出）与右边（`sbinBits sbMul …`）是**同一个**
  `natToBits[16] (bitsToNat (resizeSBits a 16) * bitsToNat (resizeSBits b 16))` 符号项（Nat 情形同理）；
- `rfl` 要的是两边的 definitional equality，不需要把符号乘积算成具体 Nat。`natToBits` 在符号
  Nat 上停在同一个 neutral 项（两边一致），于是等价检查成功；
- 两条证明对任意 `a: Vec[Boolean] 8`（以及任意 `a,b`）参数化，是对全部 8-bit 输入值的符号证明，
  不是枚举几个具体向量。

先写了 `target/sintmul_scratch.typort` 的草稿验证（`verdict: Ok`），再落到正式 example。没有为通过
rfl 改任何语义或加特判。

## 4. 验证命令与结果

cwd = `F:/projects/hermes/elaboration-zoo-lsp`（工作树含本任务改动 + 并发 printfix 的未提交打印修复）。

| 命令 | 结果 |
|---|---|
| `cargo build --features l13a --bin l13a` | exit 0 |
| `target\debug\l13a.exe check examples\hdl_sint_proof.typort --full-prelude --json` | `verdict: Ok`, `error: ""`, `parse_errors: 0`；true=7 false=2 vec=11 vec16=1 |
| `cargo test --features l13a --test hdl_sint_proof_tests` | **1 passed; 0 failed**（4.52s） |
| 18 个 L13a suite（`--no-fail-fast`，见下） | **39 passed; 0 failed; exit 0** |

18-suite 逐项（`target/sintmul_full18_final.out`）：

| suite | passed | suite | passed |
|---|---:|---|---:|
| hdl_typed_core_tests | 5 | hdl_typed_core_edge_tests | 2 |
| hdl_shift_proof_tests | 3 | hdl_typed_core_cirkey_tests | 1 |
| hdl_contract_proof_tests | 1 | hdl_hierarchy_core_tests | 1 |
| hdl_inline_hierarchy_tests | 1 | hdl_hierarchy_builder_tests | 1 |
| hdl_uint_more_tests | 1 | hdl_sint_ops_tests | 1 |
| hdl_sint_proof_tests | 1 | hdl_sint_extras_tests | 3 |
| hdl_compose_proof_tests | 1 | hdl_param_adder_tests | 2 |
| hdl_divmod_proof_tests | 3 | hdl_l13a_examples_gate | 1 |
| l13a_nat_param_freeze_tests | 5 | l13a_nat_param_freeze_extra_tests | 6 |
| **合计** | **39** | **failed** | **0** |

18-suite 命令：

```text
cargo test --features l13a --no-fail-fast \
  --test hdl_typed_core_tests --test hdl_typed_core_edge_tests \
  --test hdl_shift_proof_tests --test hdl_typed_core_cirkey_tests \
  --test hdl_contract_proof_tests --test hdl_hierarchy_core_tests \
  --test hdl_inline_hierarchy_tests --test hdl_hierarchy_builder_tests \
  --test hdl_uint_more_tests --test hdl_sint_ops_tests \
  --test hdl_sint_proof_tests --test hdl_sint_extras_tests \
  --test hdl_compose_proof_tests --test hdl_param_adder_tests \
  --test hdl_divmod_proof_tests --test hdl_l13a_examples_gate \
  --test l13a_nat_param_freeze_tests --test l13a_nat_param_freeze_extra_tests
```

验证期间的一次性干扰（已解决，记录备查）：第一次跑相关 suite 时 `hdl_divmod_proof_tests` 与
`l13a_nat_param_freeze_extra_tests` 各有 1 条断言失败——那是并发 printfix 改 `cirVL` 后旧期望还没更新
（`$signed(2)` 变 `$signed(4'sd2)`，`(s + 1)` 变 `(s + 8'sd1)`），与乘法改动无关；printfix 更新完期望后
18 个 suite 全绿。`target/sintmul_final_check2.json` 是最终 CLI 输出。

## 5. 剩余风险 / 边界

- **只有两个固定宽实例**：`SInt[8]*Nat` 与 `SInt[8]*SInt[8]→SInt[16]`。没有 ∀w 的定理；
  等宽 8x8 覆盖了「两侧 resize 再 sbMul」的路径，但没有单独测不等宽（如 4×8→12）的实例。
- 合同是**定义级**的：右侧直接用 `sbinBits sbMul`。它证明的是「lowering 的 denotation 正好落在
  `sbMul` 的语义上」，而不是独立地证明一个数学乘法规范；第 2 节的补码模运算论证是数学说明，
  没有在 Typort 里另行 formalize。
- `SInt[w] * Nat` 只覆盖了字面量 `2`（`natToBits[8] 2`）；Nat 字面量走 `eSIntLit w (natToBits[w] v)`，
  若以后改这条 literal 路径（printfix 正在动 eSIntLit 的打印），需要重跑本契约。
- 若 `hdl-core.typort` 的 `sbMul` 语义以后被改成结构式 shift-add，本 Spec 的右侧也要同步更新；
  本次没有动它（`hdl-core.typort` 的未提交 diff 全属并发的 printfix，不属本任务）。
- 没有改 `tests/hdl_l13a_examples_gate.rs`（该 example 本来就在 gate 列表里，gate 已通过 42+ 示例）。

验证记录文件（均在 ignored 的 `target/` 下）：`sintmul_final_check2.json`、
`sintmul_full18_final.out`、`sintmul_sint_proof_tests5.out`。
