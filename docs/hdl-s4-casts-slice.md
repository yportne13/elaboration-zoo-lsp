# S4 显式 kind cast + SInt 剩余算子切片（casts-slice，2026-12-21）

> 范围：`eBitsToSInt` / `eSIntToBits`、`hdl-ops` 的显式转换族、SInt `msb/lsb/apply/slice`、
> SInt `Cat`、`SInt.abs`、Bits `rotateLeft/rotateRight`；**不含** `/ %`（另一 slice）。
> 本文档只由本 slice 新建；共享 design 文档与 gate 未改。

## 1. 核心节点与语义（`src/prelude/hdl/hdl-core.typort`）

- `TExpr` 新增（值层是逐位恒等，只换 HType index）：
  - `eBitsToSInt[w](a: TExpr (hBits w)) -> TExpr (hSInt w)`
  - `eSIntToBits[w](a: TExpr (hSInt w)) -> TExpr (hBits w)`
- HVal wrapper：`bitsToSIntVal`（`vBits(w,x) -> vSInt(w,x)`）、`sIntToBitsVal`（反向）。
- 全部 TExpr 消费者补 arm：
  - `cirEval` / `coreEvalQuery`：用上面的值层 wrapper（与其它节点同一语义）；
  - `cirVL`：`eBitsToSInt(a)` 打印 `$signed(a)`，`eSIntToBits(a)` 透传 `cirVL a`（不是裸重标）；
  - `cirKey`：`B2S(...)` / `S2B(...)`（distinct tag，避免 mux 去重误撞）；
  - `cirReads`：两者都读 `a`；
  - `coreExprFacts`：两者都递归 `a`（实例/变量事实不丢）。
- 语义是严格位恒等：不新增 HVal 构造子，不经过任何 Nat 运算。

## 2. hdl-core emitter（全部走 `toCoreBitsOp` / `toCoreSIntOp` / `toCoreBool`，不做 width natDecEq）

- kind cast：`tcoreBitsToSInt[w]`、`tcoreSIntToBits[w]`、`tcoreBoolToBits`（`eWord1`）、
  `tcoreBoolToSInt`（`eBitsToSInt(eWord1 x)`）；失败回退原 legacy Expr（module 留在 verified 子集外）。
- SInt 位视图：`tcoreSIntBitSel[w](e,idx)` = `eBitSel(eSIntToBits x, idx)`；
  `tcoreSIntSlice[w](e,hi,lo)` = `eBitsToSInt(eSlice(eSIntToBits x, hi, lo))`（结果 index `(hi-lo)+1`）。
- SInt.abs：`tcoreSIntAbs[w]` = `eSIntToBits(eMux(eBitSel(eSIntToBits x, pred w), eSIntNeg x, x))`；
  失败回退旧 `Expr.mux(...)`。
- SInt Cat（四个 SInt 结果 impl）：
  - SInt##SInt / SInt##Bits / SInt##Bool：`eBitsToSInt(eConcat(...))`；
  - Bool##SInt：`eConcat` 的 index 是 `1 + r` 而表层类型是 `SInt[r + 1]`；包一层
    `eSIntResize(..., r + 1)`（w2 是显式节点字段，参数化宽度也不需要 `1+r = r+1` 的 defeq）。
    具体宽度下两侧等长，`resizeSBits` 是恒等；rfl 合同按 evaluator 形状写
    `resizeSBits (concatBits (word1Bits s) a) 9`。
- Bits rotate：`tcoreRotateLeft[w,s]` = `eUBin(ubOr, eShlVar(x,y), eShr(x, w - s))`；
  `tcoreRotateRight[w,s]` = `eUBin(ubOr, eShrVar(x,y), eShl(x, w - s))`。
  保持旧 legacy 展开语义/文本 `(a << sh) | (a >> 5)` / `(a >> sh) | (a << 5)`；失败回退旧 binary 树。
  注意旧 rotate 的语义本来就是「按 `width - shift`（移位量的**宽度**）作常量补移位」；本 slice 不改变它。

## 3. hdl-ops 迁移（`src/prelude/hdl/hdl-ops.typort`）

- `UInt.asSInt` / `Bits.asSInt` → `tcoreBitsToSInt`；`SInt.asBits` / `SInt.asUInt` → `tcoreSIntToBits`；
  `UInt.asBits` / `Bits.asUInt` 是 hBits→hBits identity，保持原样；
- `Bool.asBits` / `Bool.asUInt` → `tcoreBoolToBits`；`Bool.asSInt` → `tcoreBoolToSInt`；
- SInt `msb/lsb/apply/slice` → `tcoreSIntBitSel` / `tcoreSIntSlice`；
- SInt Cat 的四条 impl → `tcoreSIntCatSInt/CatBits/CatBool`, `tcoreBoolCatSInt`；
- `SInt.abs` → `tcoreSIntAbs`；
- `Bits.rotateLeft/rotateRight` → `tcoreRotateLeft/Right`。

`asSInt` 的打印会按设计从裸 `b` 变为 `$signed(b)`（修复 signedness）；`SInt.asBits/asUInt` 打印透传原
表达式。`asSInt` 从 pure alias 变成 tcore，`let s = b.asSInt` 会按设计实际建 signed wire。

## 4. UInt `+^` / `-^`：尝试后**回退 legacy**（诚实记录）

尝试过按 `eConcat(eWord1(eBool false), x)` 再显式 `eResize(..., w+1)` 包一层、然后 `eUBin(ubAdd/ubSub)`
（`w2` 显式，类型上不需要 `1+w = w+1`）。`hdl_sint_ops` 的 SInt `+^/-^` 不受影响。但 UInt 版本让
`examples/hdl/13-adder-tree.typort` 在 L13a 的 `println(moduleTreeVL(...))` 阶段 panic：
`lvl2ix: Lvl(0) out of range at Lvl(0)`。

已定位为**既有**潜伏 bug（非本 slice 引入）：`adder_tree_step` 的奇数分支用 `widenOne`（`Bool ## UInt`）
产生的 tcore box 再被任何 typed 算子读回（`toCoreBitsOp` → `coreBoxAt` → `castTExpr`）时即 panic。
在 baseline HEAD `f3e7654b` 的独立 worktree 构建的 `l13a.exe` 上也复现了同样 panic：

```typort
def widenOne[width: Nat](x: UInt[width]): UInt[width + 1] =
    Bool.mk(None, literal(0)) ## x
module t {
    input a = UInt[8]
    input b = UInt[9]
    output y = UInt[9]
    y := (widenOne a) + b
}
println(moduleTreeVL(t.create.tree))   // baseline HEAD 也 lvl2ix panic
```

其它复现（同样 baseline HEAD）：`(widenOne a).msb`、`(x ## Bool)` 结果再 `+`。
而 `x.resize[width+1]` 产生的 box、以及 `+^` 结果再被外层 `+^` 读（adderTree8）都正常。
因此只修 `tcoreCatBoolBits` 的 index（试过包 eResize）**不够**——panic 仍在；这是更广的
「concat 产生的 box 被 typed 算子重读」的既有问题（既有 UInt Cat 切片已经存在）。

结论：UInt `+^`/`-^` 回退为原 legacy 实现（`{1'b0,a} ± b`），`tcoreUIntCarryBin` helper 删除。
13-adder-tree 恢复通过。等后续修好 concat box 重读问题后再迁 UInt carry。

## 5. 既有 shift proof 的连带更新（必要，已做）

`SInt.asUInt` 现在是显式 typed kind cast，因此 `examples/hdl_shift_proof.typort` 原来的 legacy fallback
`sa.asUInt << 1` 变成合法 typed shift，旧的 `shiftLegacy8_not_lowered : Eq (builtIsSome ...) false = rfl`
失败（`Eq[Boolean](true;false) == Eq(true;true)`）。已把该示例的 fallback operand 换成一个真正没有
typed-core 节点的 legacy `Expr.mux`：

```typort
def legacyMuxUInt[width: Nat](sel: Bool, a: UInt[width], b: UInt[width]): UInt[width] =
    UInt.mk(None, Expr.mux(sel.expr, a.expr, b.expr))
module shiftLegacy8 { input sel = Bool; input a = UInt[8]; input b = UInt[8]; output y = UInt[8]
    y := legacyMuxUInt sel a b << 1 }
```

`tests/hdl_shift_proof_tests.rs` 对应断言改为 `assign y = ((sel ? a : b) << 1);`。验证仍非 lowering、打印仍是旧
legacy binary 形装。除这个 fallback 例子外，shift proof 的其它断言/证明都没改。

## 6. 新例子与测试

- 新 `examples/hdl_sint_extras.typort`（L13a full-prelude 实际跑通：verdict Ok，output 含 `sint extras ok`）：
  - `sintCast8`：UInt/Bits→SInt、SInt→Bits/UInt、Bool→Bits/UInt/SInt（7 输出）全部 lowering + 7 条
    `Eq[Vec[Boolean] ...] = rfl` 位恒等合同；
  - `sintView8`：`msb/lsb/apply[0]/apply[5]/slice[3,0]/slice[7,4]`（4 条 Bool rfl + 2 条 Vec rfl）；
  - `sintCat8`：`SInt##SInt`、`SInt##Bits`、`SInt##Bool`、`Bool##SInt` 4 条 rfl（最后一条 RHS 用
    `resizeSBits (concatBits (word1Bits s) a) 9`）；
  - `sintAbs8`：concrete 4 条（正 5、`bitsNot(natToBits 5)` 的负值、`bitsNot(natToBits 0)`=-1、0）；
    neutral-msb 的一般形式是 HVal 上的 stuck match，不是 plain Boolean match，所以做具体真值表；
  - `rotate8`：rotateLeft/rotateRight 各一条 rfl 对 `bitsOr(shiftLeftBitsVar ... , shiftRightBits ... 5)` / 对称。
  - 5 条 lowering `rfl`（`Eq[Boolean]::refl(true)`），打印全部证明输出（7 条 true、19 条 `Eq[Vec[Boolean]`）。
- 新 `tests/hdl_sint_extras_tests.rs`（3 测，全部 L13a）：
  - full-prelude marker + 证明计数；
  - Backend `process_file` 零 ERROR；
  - 参数化宽度 `paramCast[w]`：`asSInt/asBits/asUInt/msb/lsb` 不 dangling，`create[8]` 后文本
    `assign sa = $signed(a); ... assign m = s[7]; assign l = s[0];`，Backend 零 ERROR。

## 7. 实际跑的测试（L13a）

```text
cargo test --test hdl_typed_core_tests --test hdl_shift_proof_tests --test hdl_typed_core_edge_tests \
  --test hdl_typed_core_cirkey_tests --test hdl_contract_proof_tests --test hdl_hierarchy_core_tests \
  --test hdl_inline_hierarchy_tests --test hdl_hierarchy_builder_tests --test hdl_uint_more_tests \
  --test hdl_sint_ops_tests --test hdl_sint_proof_tests --test hdl_l13a_examples_gate \
  --test hdl_sint_extras_tests
```

结果：全部通过。12 个既有 suite: 5+3+2+1+1+1+1+1+1+1+1+1 = **19 passed, 0 failed**；新 extras suite **3 passed**（合计 22 passed）。
`hdl_l13a_examples_gate`: 1 passed（38 示例；gate 未改，新 example 不进 gate 列表，由 extras suite 覆盖）。
单独 CLI：`target/debug/l13a.exe check examples/hdl_sint_extras.typort --full-prelude --json` → verdict Ok。

## 8. 残余 / 限制

- UInt `+^`/`-^` 仍 legacy（见 §4），本 slice 未宣称已 typed。`tcoreUIntCarryBin` 已删。
- 既有 lvl2ix：任何由 `eConcat` 生成的 tcore box 被 typed 算子重读会 panic（baseline 已有）；本 slice 的
  SInt Cat 迁移同样可能暴露这个既有问题（直接赋值输出没问题，链式再运算未测/仍属既有范围外）。
- `Bool ## SInt` 为对齐 `r+1` 加了 `eSIntResize`，打印为 `$signed($signed({...}))`（语义正确但双重 $signed）；
  其 rfl 合同按 evaluator 形状 `resizeSBits (concatBits ...) 9` 写。
- `SInt.abs` 没做任意宽度的一般 rfl（neutral msb 的 stuck match 形状不同），只有具体真值表。
- `SInt.andR/orR/xorR`、`UInt.asBool`、`SInt / %` 未迁（`/ %` 不在本 slice）。
- 额外探到的非 L13a-suite 回归（**未纳入本轮 gate**）：`cargo test --test emit_tests` /
  `hdl_completion_tests` 在当前分支出现 STATUS_STACK_OVERFLOW（default Backend / Reference 路径）；本 slice
  未改这些测试，L13a 12 suites 全绿。此点留给 lead 决断。
