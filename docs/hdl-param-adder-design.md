# S4: parametric ∀w adder over a pure CombCore generator

新文件：

- `examples/hdl_param_adder.typort` — 纯 `CombCore` 生成器 + `∀w` 行为证明。
- `tests/hdl_param_adder_tests.rs` — L13a full-prelude 回归（2 测）。
- `docs/hdl-param-adder-design.md` — 本文件。

没有修改 `src/prelude/**`、gate 或共享设计文档。

## 1. 生成器

两个 `CombCore` 值都是普通 Typort 函数的结果，不经过 module 宏、不读写 builder
全局状态（没有 `ModuleTree` / `CoreCtl` / `ModuleRegistry`）：

1. **`adderCore[w: Nat]: CombCore`** — 字级 w 位加法器。
   sigs：`a : hBits w (dIn)`、`b : hBits w (dIn)`、`s : hBits w (dOut)`；
   defs：`s := eUBin[w](ubAdd, eVar[hBits w] "a", eVar[hBits w] "b")`；
   insts：空。
2. **`adderLitCore[w: Nat](a b : Vec[Boolean] w): CombCore`** — 把操作数作为
   `eBitsLit(w, a)` / `eBitsLit(w, b)` 字面量 payload 烘焙进核心的字级版本；
   sigs 只有 `s : hBits w (dOut)`，因此可以量化「任意 `a b : Vec[Boolean] w`」。

`adderCore` 的算子是字级 `eUBin(ubAdd)`（设计文档 §9 风险 5「数值原子 vs
bit-blast」允许），`ubinBits ubAdd = bitsAdd` 是定义相等，所以证明只需处理
`coreOutBits` 的宽度判定，不需要再展开到门级。

## 2. 宽度中性陷阱与证明路线

`coreOutBits[w]` -> `coreOut[hBits w]` 的最后一步用
`hTypeDecEq d.ty (hBits w)` 做类型索引比较；对生成的核心 `d.ty` 正是 `hBits w`，
于是这个 `Dec` 归约成 `natDecEq w w`。`natDecEq` 在第一个参数上做 `match`，
对变量 `w` 卡住（engine issue B / 问题 B）。所以直接写
`... = rfl` 时两边都停在 neutral match，不能通过。

本轮没有改 prelude，改为在 example 里补上宽度判定自反性并用它唤醒卡住的
match：

1. `natDecEq_same(n) : Eq (natDecEq n n) (yes rfl)`，对 `n` 归纳。
   `succ(k)` 分支是 `trans (cong natDecSucc (natDecEq_same k)) rfl`：
   先 `cong`，其后第二个 `rfl` 是定义相等（`natDecSucc (yes rfl)` 归约成
   `yes (cong succ rfl)` = `yes rfl`）。这一步不需要对卡住的相等性做
   dependent match（`match ... { case refl(e) => ... }` 在 L13a 会报
   「索引方程无法判定」）。
2. `hBitsDecStep` 把 `Dec (Eq w w)` 映到 `Dec (Eq (hBits w) (hBits w))`
   （`yes` 用 `cong hBits`，`no` 用 `htypeRefuteBitsWidth`），
   `hTypeDecEqBitsSame(w)` 由 `cong hBitsDecStep (natDecEq_same w)` + `trans` 得到：
   `Eq (hTypeDecEq (hBits w) (hBits w)) (yes rfl)`。
3. **wake**：`coreWakeOpt[w] core env e d` 与 `coreWakeBits[w] core env e d`
   逐字照抄 `coreOutBits`/`coreOut` 对 `d = Dec (Eq (hBits w) (hBits w))` 的
   Option/Dec 两层 match 形状（yes 分支同样用 `castHVal ... h (coreEvalQuery ... )`，
   no 分支 `None`；外层 `None => zeros[w]` / `Some(v) => bitsOfVal ...`）。
   因为形状一致，`adderWakeEq (env)` 可以用 `rfl` 断言
   `coreOutBits[w] (adderCore[w]) env "s"` 等于 `coreWakeBits ... (hTypeDecEq (hBits w) (hBits w))`。
4. `adderWakeStep` 用 `cong (d => coreWakeBits ... d) (hTypeDecEqBitsSame w)` 把
   `hTypeDecEq (hBits w) (hBits w)` 换成 `yesBits[w]`（= `yes rfl`）。
   换成 `yes rfl` 后 `h` 是 `refl`，`castHVal` 的 `subst` 归约掉，求值走到
   `ubinVal ubAdd` -> `bitsAdd`：`adderWakeYes` 用 `rfl` 证明它等于
   `bitsOfVal (ubinVal ... (env (hBits w) "a") (env (hBits w) "b"))`。
5. 串联 `trans` 得到定理。

最终的 env 量化合同：

```typort
def AdderSpec[w: Nat](core: CombCore, env: CoreEnv): Type 0 =
    Eq (coreOutBits[w] core env "s") (bitsOfVal[w] (adderValue[w] env))

def adderSatisfies[w: Nat](env: CoreEnv): AdderSpec[w] (adderCore[w]) env
```

以及显式向量形式（与任务示例同形态）：

```typort
def adderLit_correct[w: Nat](a: Vec[Boolean] w, b: Vec[Boolean] w):
    Eq (coreOutBits[w] (adderLitCore[w] a b) envEmpty "s") (bitsAdd a b)
```

两条定理都对任意 `w : Nat` 成立（polymorphic `w` 没有用 `natDecEq` 算任何
具体宽度，也没有 cast 引入不匹配的索引）。

### 2.1 bonus: `mux2Core(w)`

同一套 wake 也给出参数化 mux2：`mux2Core[w]` 的 sigs 是 `sel : hBool`、
`a b : hBits w`、输出 `y : hBits w`，def 是 `eMux(eVar sel, eVar a, eVar b)`。
`Mux2Spec[w]` 的右侧 `mux2Val` 写成「先 match env 的 sel（vBool c），再按 c
选 env 的 a/b 并用 bitsOfVal 取位」—— 形状与求值器卡在 neutral env 值上的
match 完全一致，所以 `mux2WakeYes` 是 rfl。`mux2Satisfies[w](env) : Mux2Spec[w]
(mux2Core[w]) env` 对任意 `w` 与任意 `CoreEnv` 成立。

## 3. 验证证据

`target/debug/l13a.exe check examples/hdl_param_adder.typort --full-prelude --json`：

- `verdict: Ok`，`error: ""`，`parse_errors: 0`；
- output 含 `param adder ok`；
- `adderSatisfies[4] envEmpty`、`adderLit_correct[4] a b` 与 `mux2Satisfies[4]
  envEmpty` 都打印 `Eq[Vec[Boolean]​(4)]::refl(...)`（proof term 归一化到 refl）；
- `adderCore8_valid`（`lowerValidatedCore "adder" (adderCore[8]).sigs (adderCore[8]).defs lnil`
  的 `isSome`）与 `adderLit8_valid` 都打印 `Eq[Boolean]::refl(Boolean::true)`；
- 具体 4 位数据 `13 + 11` 的 `bitsAdd` 打印 `bitsToNat = 8`（24 mod 16）。

`cargo test --test hdl_param_adder_tests`：2 passed / 0 failed（L13a full-prelude
的 proof-output 断言 + L13a `Backend::new_with_engine(..., Engine::L13a)` 无 ERROR
诊断）。

## 4. 边界（诚实清单）

- **字级，不是 bit-level 行波链**：生成器是一个 `eUBin(ubAdd)` 节点，且
  `adderCore[w]` 的定义本身没有按 w 结构递归（`bitsAdd` 的递归语义由
  `ubinBits ubAdd = bitsAdd` 的定义相等直接使用）。设计里的「按 w 结构递归的
  纯构造子」如果要求生成器逐位展开，则本轮未做；bit-level 行波版本留作后续（`mux2Core(w)` 小证明已附带，见 §2.1）。
  本轮用 `natDecEq_same`/wake 机制拿到了 `∀w` 行为定理和 concrete `w=8` 的
  `lowerValidatedCore` 证据。
- **中性 w 的 `lowerValidatedCore` 不能 rfl**：验证器里的 `coreDefsTyped` 同样
  调用 `hTypeDecEq (hBits w) (hBits w)`（卡住），所以只证明了具体宽度（8）的
  `isSome ... = true`；对 neutral w 要证明它需要对验证器内部做同样的 wake/重写。
- **通用 env 仍不能从固定宽度的 `a : Vec[Boolean] w` 造出来**：`CoreEnv` 的
  `hBits k` 分支需要 `k = w`，而 `natDecEq w k` 对 neutral w 卡住（问题 B 的
  直接残余）。因此主定理是「对任意 `CoreEnv` 的 AdderSpec」或「字面量烘焙核心
  的显式 `a b` 定理」，而不是「对固定 a、b 构造 env 再 rfl」的形式。
- 没有使用 `//#[trusted]`、axiom 或跳过校验的新机制；证明只用归纳、`cong`、
  `trans` 与 `subst`/`castHVal`（wake 分支复用的是 `coreOutBits` 里的同一个
  `castHVal`）。

## 5. 测试命令

```powershell
target/debug/l13a.exe check examples/hdl_param_adder.typort --full-prelude --json
cargo test --test hdl_param_adder_tests
```