# S5: bit-level ripple-carry adder (∀w)

新文件：

- `examples/hdl_ripple_adder.typort` — 按宽度 `w` 结构递归的 full-adder 列
  TExpr 生成器、纯 `CombCore`、`∀w` 正确性证明与 concrete 验证样例。
- `tests/hdl_ripple_adder_tests.rs` — L13a full-prelude 回归（2 测）。
- `docs/hdl-ripple-adder-design.md` — 本文件。

没有修改 `src/prelude/**`，没有改 `tests/hdl_l13a_examples_gate.rs` 或
其它 agent 的文件；没有 commit。

## 1. 生成器

### 1.1 逐列 full-adder 表达式

`struct RipplePair[w: Nat] { sum: TExpr (hBits w); cout: TExpr hBool }`。

`def rippleExpr[w: Nat](a: Vec[Boolean] w, b: Vec[Boolean] w, cin: TExpr hBool): RipplePair[w]`
对 `w` 做结构递归（Vec 的长度是 `Vec[A](l+1)`，与 `succ` 按定义相等）：

```
match w {
  case zero => RipplePair.mk(eBitsLit(0, nil), cin)
  case succ(k) => match (a, b) {
    case (cons(ah, at), cons(bh, bt)) =>
      p = eXor(eBool(ah), eBool(bh));
      s = eXor(p, cin);
      c = eOr(eAnd(eBool(ah), eBool(bh)), eAnd(cin, p));
      inner = rippleExpr[k](at, bt, c);
      RipplePair.mk(eConcat(inner.sum, eWord1(s)), inner.cout)
  }
}
```

每列是门级 full adder：sum = a xor b xor cin，carry = (a∧b)∨(cin∧(a xor b))。
进位表达式 `c` 作为下一列的 `cin` 递归传下去（进位链）。`eConcat(inner.sum,
`eWord1(s))` 的右操作数是最低 bit（LSB-first），左操作数是高位，结果宽度
`k + 1` 与 `succ k` 定义相等。**整个生成器不使用 `eUBin` 或任何字级算子**：
只用 `eXor/eAnd/eOr/eWord1/eConcat/eBool/eBitsLit` 与 `eVar` 无关的纯构造子。
操作数 bit 用 `eBool` 字面量烘焙（`eBitsLit(0,nil)` 是空 sum），因此生成的核心
没有输入端口、不求值 `CoreEnv`。

### 1.2 CombCore

`def rippleCore[w: Nat](a: Vec[Boolean] w, b: Vec[Boolean] w, cin: Boolean): CombCore`：

- sigs：`sum : hBits w (dOut)`，`cout : hBool (dOut)`（无输入端口）；
- defs：`sum := (rippleExpr[w] a b (eBool cin)).sum`，`cout := ... .cout`；
- insts：空。

是纯函数值，不经 module 宏、没有 builder 全局状态。

## 2. 语义模型

`rippleGo[w: Nat](cin: Boolean, a b : Vec[Boolean] w) : Tuple2[Vec[Boolean] w, Boolean]`
是与生成器同形状的 Boolean 递推（LSB-first）：

```
match w {
  case zero => (nil, cin)
  case succ(k) => match (a,b) { case (cons(ah,at), cons(bh,bt)) =>
    p = ah ^ bh; s = p ^ cin; c = (ah && bh) || (cin && p);
    inner = rippleGo[k](c, at, bt);
    (cons(s, inner._1), inner._2) }
}
```

最终定理（全部 `∀w`，不依赖具体宽度）：

```typort
def rippleSum_correct[w: Nat](a b : Vec[Boolean] w, cin: Boolean):
    Eq (coreOutBits[w] (rippleCore[w] a b cin) envEmpty "sum") ((rippleGo[w] cin a b)._1)
def rippleCarry_correct[w: Nat](a b : Vec[Boolean] w, cin: Boolean):
    Eq (coreOutBool (rippleCore[w] a b cin) envEmpty "cout") ((rippleGo[w] cin a b)._2)
def rippleGo_bitsAddWithCarry[w: Nat](cin: Boolean, a b : Vec[Boolean] w):
    Eq ((rippleGo[w] cin a b)._1) (bitsAddWithCarry a b cin)
def rippleSum_eq_bitsAdd[w: Nat](a b : Vec[Boolean] w):
    Eq (coreOutBits[w] (rippleCore[w] a b false) envEmpty "sum") (bitsAdd a b)
```

所以对任意宽度，生成核心的 sum 输出就是 prelude 的结构加法 `bitsAdd a b`，
carry 输出就是该递推模型的 carry out。§3.6 还给出了数值合同：

```typort
def rippleArith[w: Nat](ci: Boolean, a b : Vec[Boolean] w):
    Eq (bitsToNat (coreOutBits[w] ... "sum") + pow2(w) * bool_to_nat (coreOutBool ... "cout"))
       (bitsToNat a + bitsToNat b + bool_to_nat ci)
def rippleArith_noCin[w: Nat](a b : Vec[Boolean] w):
    Eq (bitsToNat (bitsAdd a b) + pow2(w) * bool_to_nat (coreOutBool (rippleCore[w] a b false) ... "cout"))
       (bitsToNat a + bitsToNat b)
```

## 3. 证明结构

### 3.1 evaluator 的 neutral-match 归一形

直接对 `coreEvalQuery` 做 `rfl` 归约会卡在 `eConcat`/`eWord1` 的 eager match：
`eXor(p, cin)` 求值得到 `match coreEvalQuery ... cin { vBool(y) => vBool(p^y) }`
（`cin` 是 neutral 的 TExpr 变量），而 `evalBoolExpr ... cin` 是同一个 match，
但把 `^` 拿到 match 外面就**不是**定义相等。为此 §4 先证一组“eval 交换”引理，
并让它们精确镜像求值器的 match 正规形：

- `xorMatchVal/andMatchVal/orMatchVal/word1MatchVal/concatMatchVal` 与求值器
  `eXor/eAnd/eOr/eWord1/eConcat` arm 的最内层 match 同形；
- `xorEvalGen(t,u)` 等对 **HVal 变量** `t,u` 做 match（变量上的 dependent
  match 能改写 goal），得到 `unvalH (xorMatchVal t u) = unvalH t ^ unvalH u`；
- 在 `evalBoolXor(...)` 里把 `t,u` 实例化为 `coreEvalQuery ... a` 等，得到
  `evalBoolExpr core env (eXor(a,b)) = evalBoolExpr core env a ^ evalBoolExpr core env b`
  （`evalBoolAnd/evalBoolOr/evalWord1/evalBitsConcat` 同理）。

这组引理避免了对非变量 scrutinee 做 dependent match（L13a 下不会改写 goal），
是把 evaluator 归纳证通的关键。

### 3.2 Vec/List 小引理

- `listToBits_bitsToList[w](v)`：`listToBits[w] (bitsToList v) = v`，对 `w`/v 结构归纳；
- `concatBits_word1[k](xs,b)`：`concatBits xs (word1Bits b) = cons(b, xs)`
  （用上面的 roundtrip）。

### 3.3 宽度归纳

`rippleExprEval` 对 `w` 归纳并一般化 **任意** `cin : TExpr hBool`：

```
Eq (hvalBits (coreEvalQuery core env (qExpr ((rippleExpr[w] a b cin).sum))))
   ((rippleGo[w] (evalBoolExpr core env cin) a b)._1)
```

succ 分支（`a=cons(ah,at), b=cons(bh,bt)`）：

1. `evalBitsConcat`：LHS = `concatBits xa (hvalBits (eval (eWord1 sExpr)))`，
   `xa := hvalBits (eval (rippleExpr[k] at bt ce).sum)`；
2. `evalWord1`：= `concatBits xa (word1Bits (evalBoolExpr sExpr))`；
3. `evalBoolXor` 两次：`evalBoolExpr sExpr = (ah^bh) ^ cinval`（`cinval = evalBoolExpr cin`）；
4. `evalCarryEq` 把 carry 表达式的求值算成 `(ah∧bh) || (cinval ∧ (ah^bh))`，
   于是归纳假设可改写；
5. `concatBits_word1` + `cong` 把 `concatBits` 换成 `cons(sval, xa)`，再搬 IH，
   右端正是 `rippleGo` 的 succ 展开。

`rippleExprEvalCout` 是同一个归纳（carry 列），零宽时两边都是 `cin`，succ 时
用 `rippleExprEvalCout[k]` 与 `evalCarryEq`。

### 3.4 宽度中性 wake（照抄 hdl_param_adder 的技术）

`coreOutBits` 内部用 `hTypeDecEq (hBits w) (hBits w)` 比较输出类型，对 neutral
`w` 归约成卡住的 `natDecEq w w`。example 里不改 prelude，而用：
`natDecEq_same` → `hBitsDecStep` → `hTypeDecEqBitsSame`；再以 `coreWakeBits`
（`coreWakeOpt` 的 Option/Dec 形状与 `coreOutBits` 逐字相同）做
`rippleSumWakeEq : rfl`、`rippleSumWakeStep : cong ... hTypeDecEqBitsSame w`、
`rippleSumWakeYes`（此时 `yes rfl` 使 `castHVal` 归约，落到 `rippleExprEval`），
最后 `trans` 得 `rippleSum_correct`。`coreOutBool` 不需要 wake：
`hTypeDecEq hBool hBool` 定义相等为 `yes rfl`，直接由 `rippleExprEvalCout` 得到
`rippleCarry_correct`。

### 3.5 和 prelude 的 bitsAdd 对上

`rippleGo_bitsAddWithCarry` 对 `w` 归纳：两边在 succ 都展开为
`cons(s, tail)` 且 carry 递推完全一致（`p=ah^bh, s=p^cin, c=(ah∧bh)∨(cin∧p)`），
一步 `cong (x => cons(s,x)) ih` 即得。`rippleSum_eq_bitsAdd` 由
`rippleSum_correct[w] a b false` 和这个引理 `trans`，并用 `bitsAdd` 的定义
=`bitsAddWithCarry ... false`。

### 3.6 数值合同（bitsToNat）

`rippleGo_arith[w](ci,a,b)`：

```
Eq (bitsToNat ((rippleGo[w] ci a b)._1) + pow2(w) * bool_to_nat ((rippleGo[w] ci a b)._2))
   (bitsToNat a + bitsToNat b + bool_to_nat ci)
```

由 `rippleGo_bitsAddWithCarry` 可知这也就是 `bitsAddWithCarry` 的位置值合同。
证明把 `examples/adder_proof.typort` 的算术引理（`add_swap`/`double_distrib`/
`vec_step`…）原样搬来：`to_nat` 是对 prelude `bitsToNat` 的另一个（结构相同）
定义，`to_nat_eq_bitsToNat` 证明二者逐点相等；`ripple_full_adder_ok` 对新的
carry 公式做 8 种 Boolean 输入 `rfl`；`rippleGo_arith` 对 `w` 归纳，每列用
`vec_step` + IH（与 `vec_adder_correct` 同样的 `match (ci, abit, bbit)` 8 分支）。
`rippleArith` 把 `rippleSum_correct`/`rippleCarry_correct` 代回去；
`rippleArith_noCin` 再用 `rippleSum_eq_bitsAdd` 把 sum 换成 `bitsAdd a b`。

## 4. 验证证据

`target/debug/l13a.exe check examples/hdl_ripple_adder.typort --full-prelude --json`：

- `verdict: Ok`, `error: ""`, `parse_errors: 0`；output 含 `ripple adder ok`；
- 三个 `Eq[Vec[Boolean]]::refl(...)`：`rippleSum_eq_bitsAdd[4] a4 b4`（两次）、
  `rippleSum_eq_bitsAdd[0] nil nil`；
- 三个 `Eq[Boolean]::refl(Boolean::true)`：`rippleCarry_correct[4] a4 b4 false`、
  `ripple4_valid`、`ripple8_valid`（`lowerValidatedCore ...` 返回 `Some`）；
- 数值：13+11 → `bitsToNat sum = 8`，cout true；15+1 → 0，cout true（整个进位链）；
  200+100 (w=8) → 44，cout true；w=0 → refl nil；
- 数值合同证明：`rippleArithNat[4] false a4 b4`、`rippleArith[4] false a4 b4`、
  `rippleArith_noCin[4] a4 b4` 都归约到 `Eq[Nat]::refl(24)`，
  `rippleArith_noCin[4] a15 b1` 归约到 `Eq[Nat]::refl(16)`；
  output 含 marker `ripple arithmetic ok` 和 `ripple arith bitsToNat ok`。

具体验证的 core 都过了 `lowerValidatedCore`：
`ripple4_valid : Eq (isSomeCore (lowerValidatedCore "ripple" ripple4Core.sigs ripple4Core.defs lnil)) true = rfl`，
w=8 同；里面检查了签名的良构、target 唯一、类型、无环、引用已声明等。

`cargo test --test hdl_ripple_adder_tests`：**2 passed / 0 failed**
（full-prelude proof-output 断言 + L13a `Backend::new_with_engine(CapturingClient, Engine::L13a)` 无 ERROR 诊断）。

## 5. 边界（诚实清单）

- **literal-baked，不是端口级 core**：`rippleCore[w] a b cin` 把 `a,b` 的 bit
  当成 `eBool` 字面量编译进 TExpr，sigs 只有 `sum`/`cout` 两个输出，不起 module、
  不接 `CoreEnv`。没有声称「带输入端口 a/b/cin 的 builder 级生成器」或 Verilog
  回写（这属于其它任务）。
- **carry 的语义合同**：`rippleCarry_correct` 证 carry 等于同一递推模型
  `rippleGo ... ._2` 的 carry out；§3.6 的 `rippleArith` / `rippleArith_noCin`
  又把 (sum, carry) 的 `bitsToNat` 位置值恒等式证出（用移植的 `adder_proof`
  算术引理）。`to_nat` 与 prelude 的 `bitsToNat` 是两个结构相同的递归定义，
  显式用 `to_nat_eq_bitsToNat` 桥接，不是 definitional 相等。
- **`lowerValidatedCore` 只在具体 w（4、8）用 `rfl` 证明返回 Some**：验证器自身
  也调用 `hTypeDecEq (hBits w) (hBits w)`，对 neutral w 同样卡住（与
  `hdl_param_adder` 的设计文档 §4 相同）；∀w 的是行为定理而不是 validator 定理。
- **依赖 evaluator 的 match 正规形**：§3.1 的交换引理是逐节点镜像
  `coreEvalQuery` 的 arm 写的；若将来 `coreEvalQuery` 的 eXor/eAnd/eOr/eWord1/
  eConcat arm 改写，需要同步改这些引理（不会静默：会 rfl 失败）。
- **没有 trusted/axiom/特判**；只用 `match` 归纳、`cong`、`trans`、`subst`/
  `castHVal`（wake 的 `castHVal` 与 `coreOutBits` 本身同形）和 rewrite 引理。
- 没有改 `src/prelude/**`；没有 `git commit`。

## 6. 测试命令

```powershell
cargo build --features l13a --bin l13a
target/debug/l13a.exe check examples/hdl_ripple_adder.typort --full-prelude --json
cargo test --test hdl_ripple_adder_tests
```