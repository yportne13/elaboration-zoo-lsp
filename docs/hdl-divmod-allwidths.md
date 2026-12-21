# UInt / SInt 除余的 ∀w 正确性定理（task-7）

日期：2026-12-22。范围：为 `docs/hdl-divmod-design.md` 的除余指称语义补上**任意宽度**（∀w）的证明；
代码全部在新文件 `examples/hdl_divmod_allwidths.typort`，测试在新文件
`tests/hdl_divmod_allwidths_tests.rs`。**没有改 `src/prelude`**，没有 `trusted` / `axiom`。

## 0. 结论摘要

1. 证出了**主定理**（∀w，无任何具体宽度假设）：

   ```typort
   def dmwUDivLt(w: Nat, a: Vec[Boolean] w, b: Vec[Boolean] w, h: Eq (bitsCmp a b) cLt):
       Eq (udivmodBits a b) (Tuple2.mk (zeros[w]) a)
   ```

   即 `a < b`（无符号）⇒ 商为 0、余数为 a。它的两个投影推论是
   `dmwUDivLtQ : Eq (udivBits a b) (zeros[w])` 和 `dmwURemLtR : Eq (uremBits a b) a`。
   这是把 4-bit 全值表推广到任意 w 的实质一步。
2. 证出了支撑链（全部 ∀w）：
   - `dmwPow2Succ : Eq (pow2Nat[w]) (succ (dmwPow2Pred w))` —— fuel 一定是后继；
   - `dmwZeroMin : Eq (bitsCmp x (zeros[w])) cLt -> Void` —— 0 是最小值；
   - `dmwLtNonzero : Eq (bitsCmp a b) cLt -> Eq (bitsIsZero b) false`；
   - 除零的 total 语义：`dmwUDivZero`、`dmwSDivZero`、`dmwSRemZero`（任意 w：`x / 0 = 0`、`x % 0 = 0`）；
   - 有符号的非负一致：`dmwSdivNonneg` / `dmwSremNonneg`（`bitsMsb x = false`、`bitsMsb y = false`、`bitsIsZero y = false` ⇒ `sdivBits x y = udivBits x y`、`sremBits x y = uremBits x y`），以及 a<b 的 SInt 推论 `dmwSDivLtNonneg`（sdiv = 0）/ `dmwSRemLtNonneg`（srem = x）。
3. 与 `docs/hdl-divmod-design.md` §7.1 的旧限制相反，现在**有**任意 w 的证明；旧文档那一段需要 lead 更新（本轮不在我的写范围，没动它）。
4. 仍未证一般商余恒等式 / 负数符号处理（见 §5）。

## 1. 文件与行号

| 文件 | 内容 |
|---|---|
| `examples/hdl_divmod_allwidths.typort`（新增，346 行） | 全部定义和定理；末尾 `println` 打印 2-bit demo 结果与 marker `hdl_divmod_allwidths ok` |
| `tests/hdl_divmod_allwidths_tests.rs`（新增，3 个测） | L13a `run_with_full_prelude` 过、`Backend` 零 ERROR、张开宽度应用定理 |
| `docs/hdl-divmod-allwidths.md`（本文，新增） | 设计/证明结构/限制 |
| `tests/hdl_divmod_proof_tests.rs`（改 1 处） | 配合 printfix task-5 的 `eSIntLit` 带宽度打印：`sqNat` golden 从 `$signed(2)` → `$signed(4'sd2)` |

## 2. 定理清单（均为 ∀w；`w: Nat` 是参数，不是具体数）

```typort
def dmwPow2Succ(w: Nat): Eq (pow2Nat[w]) (succ (dmwPow2Pred w))
def dmwZeroMin(w: Nat, x: Vec[Boolean] w, h: Eq (bitsCmp x (zeros[w])) cLt): Void
def dmwLtNonzero(w: Nat, a: Vec[Boolean] w, b: Vec[Boolean] w, h: Eq (bitsCmp a b) cLt): Eq (bitsIsZero b) false
def dmwUDivLt(w: Nat, a: Vec[Boolean] w, b: Vec[Boolean] w, h: Eq (bitsCmp a b) cLt): Eq (udivmodBits a b) (Tuple2.mk (zeros[w]) a)
def dmwUDivLtQ(...): Eq (udivBits a b) (zeros[w])
def dmwURemLtR(...): Eq (uremBits a b) a
def dmwUDivZero(w: Nat, a: Vec[Boolean] w): Eq (udivmodBits a (zeros[w])) (Tuple2.mk (zeros[w]) (zeros[w]))
def dmwSDivZero(w: Nat, x: Vec[Boolean] w): Eq (sdivBits x (zeros[w])) (zeros[w])
def dmwSRemZero(w: Nat, x: Vec[Boolean] w): Eq (sremBits x (zeros[w])) (zeros[w])
def dmwAbsNonneg(w: Nat, x: Vec[Boolean] w, h: Eq (bitsMsb x) false): Eq (sabsBits x) x
def dmwSdivNonneg(w: Nat, x: Vec[Boolean] w, y: Vec[Boolean] w,
                  hx: Eq (bitsMsb x) false, hy: Eq (bitsMsb y) false, hz: Eq (bitsIsZero y) false):
    Eq (sdivBits x y) (udivBits x y)
def dmwSremNonneg(...): Eq (sremBits x y) (uremBits x y)
def dmwSDivLtNonneg(w: Nat, x: Vec[Boolean] w, y: Vec[Boolean] w,
                    hx: Eq (bitsMsb x) false, hy: Eq (bitsMsb y) false, h: Eq (bitsCmp x y) cLt):
    Eq (sdivBits x y) (zeros[w])
def dmwSRemLtNonneg(...): Eq (sremBits x y) x
```

注意：`Eq` 的**类型位置**里写元组字面量 `(zeros[w], a)` 在 L13a 上会报
`can't unify Tuple2[...] == Vec[...]`（见 §4），所以这里的对用 `Tuple2.mk ...` 写；
表达式的元组字面量在已知期望类型时没有问题。

## 3. 证明结构（依赖自底向上）

### 3.1 比较器工具（§ `comparison helpers`）

- `dmwCmpCons(a0,b0,c) = match c { cEq => bitCmp1 a0 b0; cLt => cLt; cGt => cGt }`
  —— 正好是 `bitsCmp (cons a0 as) (cons b0 bs)` 展开后对 `bitsCmp as bs` 的延续；
- `dmwIsZeroBool(c) = match c { cLt => false; cEq => true; cGt => false }` —— 与 prelude 的
  `bitsIsZero` 同分支**顺序**（顺序重要，见 §4）；`dmwIsZeroCons b0 c := dmwIsZeroBool (dmwCmpCons b0 false c)` 是
  `bitsIsZero (cons b0 bs)` 对 `bitsCmp bs (zeros k)` 的延续；
- `dmwIsLt(c) : Type 0`：`cLt ↦ Unit`，`cEq/cGt ↦ Void`；`dmwLtAbsurd c (h : Eq c cLt) : dmwIsLt c`
  用 `subst[Cmp, dmwIsLt] (symm h) unit` 把 cLt 一侧的 Unit 搬过来；在 c 化简成 cEq/cGt 的分支里它正好是 `Void`。

### 3.2 `dmwZeroMin`（`bitsCmp x (zeros w) ≠ cLt`）

对 w 归纳。w=0 时 `x = nil`，`bitsCmp nil nil = cEq`，`dmwLtAbsurd cEq h : Void`。
w=succ k 时 `x = cons b xs`，目标中的 `bitsCmp (cons b xs) (zeros (succ k))` 展开为
`dmwCmpCons b false (bitsCmp xs (zeros k))`。对中间结果做**带等式的抽象**：
`dmwZeroMinStep(k, xs, b, e, ih, hce, hl)` 其中 `hce : Eq e (bitsCmp xs (zeros k))`、
`hl : Eq (dmwCmpCons b false e) cLt`；对变量 `e` 匹配三分支：
`cLt` 用 `ih (symm hce)`（归纳假设以函数参数传入），`cEq` 再对 b 分支（`dmwLtAbsurd cEq/cGt hl`），`cGt` 直接 `dmwLtAbsurd`。
调用时 `e := bitsCmp xs (zeros k)`、`hce := rfl`、`ih := hh => dmwZeroMin(k, xs, hh)`、`hl := h`。

### 3.3 `dmwLtNonzero`（`a < b ⇒ b ≠ 0`）

对 w 归纳后在 `a = cons a0 as`、`b = cons b0 bs` 上做双射分支：设
`e := bitsCmp as bs`、`cc := bitsCmp bs (zeros k)`；`dmwLtNZStep` 是带 `ih` 的 step 引理，对 `e` 匹配：
- `cLt`：用 `dmwNZsucc` 把 `ih rfl : Eq (bitsIsZero bs) false`（经 `hcc` 用 `subst[Cmp, dmwNZProp]` 搬到 cc）
  变成 `Eq (dmwIsZeroCons b0 cc) false`；
- `cEq`：对 a0、b0 各 4 分支，只有 `(false,true)` 成立（其余 `dmwLtAbsurd`），该支用 `dmwNZeqTrue`：
  `cc=cLt` 与 `dmwZeroMin` 矛盾、`cc=cEq/cGt` 直接 rfl；
- `cGt`：`dmwLtAbsurd cGt hl`。

### 3.4 fuel：`pow2Nat w` 是后继

`dmwPow2Pred` 定义为 `0 ↦ 0`、`succ k ↦ nat_add (dmwPow2Pred k) (pow2Nat[k])`，
`dmwPow2Succ` 对 w 归纳：succ 支 `double (pow2Nat k) = pow2Nat k + pow2Nat k`，
用 `cong (nat_add (pow2Nat[k])) (dmwPow2Succ k)` 把第二个加数换成 `succ (dmwPow2Pred k)`，
再用 `cong_succ (add_comm ...)`。

### 3.5 主定理 `dmwUDivLt`

``` typort
def dmwUDivLt(w, a, b, h) =
    let hz = dmwLtNonzero(w, a, b, h);                          -- bitsIsZero b = false
    let p_succ = subst[Cmp, dmwFuelCmpProp w a b (dmwPow2Pred w)] (symm h) rfl;
    let p_false = subst[Nat, dmwFuelNatProp w a b] (symm (dmwPow2Succ w)) p_succ;
    subst[Boolean, dmwBitsZeroProp w a b] (symm hz) p_false
```

三步 transport：
- `p_succ`：fuel 写成 `succ (dmwPow2Pred w)` 后 `udivmodFuel` 展开到 `match bitsCmp a b`，
  用 `h` 换成 `cLt` 支，`rfl : Eq (zeros[w], a) (zeros[w], a)`；`dmwFuelCont`/`dmwFuelCmpProp` 是
  `match c { cLt => (zeros[w], a); cEq/cGt => udivmodFuel … }` 的包装；
- `p_false`：用 `dmwPow2Succ` 把 `pow2Nat[w]` 改成后继；
- 最后用 `hz` 把 `bitsIsZero b` 的 match 换到 false 支（`dmwBitsZeroProp` 的布尔族）。

### 3.6 除零 total（`dmwUDivZero` / `dmwSDivZero` / `dmwSRemZero`）

先证 `dmwCmpZeros : Eq (bitsCmp (zeros[w]) (zeros[w])) cEq`（对 w 归纳；succ 是
`cong (dmwCmpCons false false) (dmwCmpZeros k)`），于是
`dmwIsZeroZeros : Eq (bitsIsZero (zeros[w])) true` 是 `cong dmwIsZeroBool (dmwCmpZeros w)`。
之后用 `subst` 在 Boolean 上把 `bitsIsZero (zeros[w])` 换 true 即可（`dmwSdivZeroBody` /
`dmwSremZeroBody` 把 `sdivBits` / `sremBits` 的 false 支里的 `y` 换成 `zeros[w]` 后照抄，
保证 definitional unfold 与之一致）。这一组是 trivial-ish 但确实是 ∀w。

### 3.7 有符号非负一致（`dmwSdivNonneg` / `dmwSremNonneg`）

`dmwAbsNonneg`：`bitsMsb x = false ⇒ sabsBits x = x`。
把 `sdivBits` / `sremBits` 的关键分支参数化：`dmwSdivGenBody w x y bx byy cz` 与
`dmwSdivGenProp … = Eq (dmwSdivGenBody …) (udivBits x y)`；对 `bx=false, byy=false, cz=false` 时
`dmwSabsGen` 换成 x/y、异或为 false，rfl。再依次用 `subst[Boolean, ...]` 沿
`symm hx`、`symm hy`、`symm hz` 把这个“全 false”的实例搬回 `bitsMsb x`、`bitsMsb y`、`bitsIsZero y`。
`dmwSDivLtNonneg` / `dmwSRemLtNonneg` 是 `dmwSdivNonneg`/`dmwSremNonneg` 与 `dmwUDivLt`
（`dmwLtNonzero` 提供非零前提）的 `trans`。

## 4. L13a 上碰到的坑（写证明时的实际约束；都绕过了，没改编译器）

1. **符号 w 下 `pow2Nat w` 是中性，`match fuel` 卡住。** 不能 `rfl`；必须显式证
   `dmwPow2Succ` 再用 `subst`。这是 `docs/hdl-divmod-design.md` §7.1 里说的那个坑的解法。
2. **`match` 只在被匹配者是 rigid 变量时才做索引精化。** 直接 `match bitsCmp xs (zeros[k]) { … }`
   的每个分支**不会**得到“该表达式 = 该构造子”的等式（分支体里它不化简）。绕法：把 cmp 值作为
   一个函数参数/ lambda 变量（带显式 `hce : Eq e expr` 假设）再匹配，或者用 step 引理以 `e` 为参数。
   本文件的 `dmwZeroMinStep`、`dmwLtNZStep` 就是这个模式。
3. **lambda binder 不能写类型注解**（parser 的 `p_lam_binder` 只有无类型 binder），因此在
   infer 模式里 lambda body 的 `match` 会报 `match cannot be inferred; give it an expected type`；
   顶层 step 函数（有显式返回类型，match 在 check 模式）才能用。
4. **隐式参数推理**：省略隐式实参的 `pow2Nat k`（在匹配分支里）报
   `can't unify (x: ?21179 …) → ?21180 … x == Nat`；写成 `pow2Nat[k]` 就通。普通 `def dmwG[k: Nat]: Nat = k`
   在 match 分支里用 `dmwG k` 调也同样失败（`dmwG[k]` 成功）。这是 L13a 的隐式实参求解问题，
   没有修，只在 example 里处处写显式 `[...]`。
5. **match 分支顺序参与 conversion**：最初的 `dmwIsZeroBool` 写成 `cEq,cLt,cGt` 的顺序，和 prelude 的
   `bitsIsZero`（`cLt,cEq,cGt`）**不是** definitional 相等（`can't unify Eq[Boolean] …`）。照抄 prelude
   的分支顺序后通。
6. **`Eq` 类型注解里的元组字面量**：`Eq (dmwFuelCont … c) (zeros[w], a)` 报
   `can't unify Tuple2[Vec[Boolean] w; Vec[Boolean] w] == Vec[Boolean] w`；`Tuple2.mk (zeros[w]) a` 可以，
   `let p : Tuple2[…] = (zeros[w], a)` 也可以（term 位置、期望类型已知时元组字面量没问题）。
   → example 里定理类型都写 `Tuple2.mk`。
7. **`cong (p => p._1) e`** 的 lambda domain 是未解 meta，报 `cannot project field _1 on ?…`；
   用有类型的投影 `dmwFst` / `dmwSnd`（`Tuple2[…] -> Vec[Boolean] w` 的 def）。
8. `by` 是 parser 关键字，不能当变量名（本文件的 `byy`）。

这些问题都不是靠特判绕的：没有改 prelude，没有 trusted；只是在 example 里用显式参数/等式假设/
`subst` 把证明写出来。

## 5. 仍未证 / 剩余风险（诚实清单）

- **一般商余关系 `a = q*b + r` 且 `r < b`（对任意 a,b）没有证。** 需要的引理至少：
  (a) `bitsToNat` 与 `bitsCmp` 的关系（`bitsCmp x y = cLt ↔ nat_lt (bitsToNat x) (bitsToNat y)`）；
  (b) `bitsSub/bitsAdd` 的 Nat 语义（模 2^w 的代数）；
  (c) `udivmodFuel` 循环不变量（在 fuel 足够时 `bitsToNat af + bitsToNat q * bitsToNat b ≡ bitsToNat a0` 与余数 < b）；
  (d) `q ≤ 2^w − 1` ⇒ `fuel = 2^w` 够（`pow2Nat` 与 Nat 乘法的算术）。
  这一层在本轮没有尝试：没有现成 Nat 算术库（`nat_div/nat_rem` 在 L13a 还有 off-by-one 已知 bug），
  且 `pow2Nat w` 的 fuel 归约已经由 §3.4 的单步引理解决，但“够不够”的算术是另一座山。
- **负数输入的 SInt 语义没有证**：`sdivBits/sremBits` 的取绝对值/按符号取负（`bitsSub (zeros[w]) q`）、
  `−2^(w−1) / −1` 的 w 位回绕、余数随被除数等，均未证明（4-bit 有 rfl 的 concrete 值）。
- **没有证 `udivmodFuel` 对任意 fuel 的稳定性**（如 fuel 足够大时结果不随 fuel 变化），也没证
  cGt/cEq 分支的商余行为（只证了 a<b 时的 cLt 分支）。
- `dmwSdivNonneg` 的“非负”用 `bitsMsb x = false` 表述；w=0 时退化情形也按定理全称覆盖（前提空/lift）。
- 旧文档 `docs/hdl-divmod-design.md` §7.1 的「没有任意 w 的证明」现在过时，需 lead 改；我没改（不在写范围）。
- 新 example 还没有进 `tests/hdl_l13a_examples_gate.rs` 的清单（按纪律不动 gate，lead 统一加）。

## 6. 验证记录（2026-12-22，L13a）

- `target/debug/l13a.exe check examples/hdl_divmod_allwidths.typort --full-prelude --json`
  → `verdict: Ok`，`error: ""`，`parse_errors: 0`，退出 0，~4.65 s（含 prelude load）。
  output 末尾两行：`Eq[Vec[Boolean]​(2)]::refl(…01…)`、`hdl_divmod_allwidths ok`。
- `cargo test --test hdl_divmod_allwidths_tests` → **3 passed; 0 failed**（~1.74 s）。
  测：① `run_with_full_prelude` 出 marker + 定理名/无 trusted；② `Backend::new_with_engine(_, Engine::L13a)` 零 ERROR；
  ③ 追加张开宽度 `w` 的应用 wrapper（`dmwOpenUW` 等）仍 Ok。
- `cargo test --test hdl_divmod_proof_tests` → **3 passed; 0 failed**（~2.70 s；配合 printfix 的 golden 同步后）。
- 没有跑全库 `cargo test`（按指示）。没跑 Reference 引擎（按要求统一 L13a）。

## 7. 复现命令

```powershell
target\debug\l13a.exe check examples\hdl_divmod_allwidths.typort --full-prelude --json
cargo test --test hdl_divmod_allwidths_tests
cargo test --test hdl_divmod_proof_tests
```

（`--json` 的 error 字段只截 160 字符，定位用非 json 的 `--full`。）