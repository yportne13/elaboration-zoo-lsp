# UInt / SInt 除法与余数（typed-core）设计 + Phase-1 probe

日期：2026-12-21。范围：`docs/hdl-typed-core-sint-design.md` §4.2 第二梯队（`Div[SInt,SInt]`、`Div[Nat,SInt]`、`SInt.%` 及对称的 UInt 侧）。

本轮遵守 lead 的 Phase-1 约束：**只新增** `target/agent-divmod-probe.typort`、`target/agent-divmod-table.typort` 和本文件；不改 `src/**`、不改 gate、不改旧文档。下面语义函数使用拟合并后的短名（无 `dm` 前缀）；probe 里都带 `dm` 前缀，因为它是 `--full-prelude` 下装载的普通程序，不能和已存在的 `Cmp`/`bitsCmp`/`bitsMsb` 重名。

## 0. 结论摘要（给 lead）

1. 新增 4 个 TExpr 节点：`eUDiv`、`eURem`（`hBits w`，UInt/Bits 的现行载体）；`eSIntDiv`、`eSIntRem`（`hSInt w`）。不新增 HType / HVal 构造子。
2. 位级语义：UInt 用「逐次减除数」的 `udivmodFuel`（燃料 `pow2Nat w = 2^w`）；SInt 用「绝对值 → 无符号商余 → 按符号取负」。商向零截断；余数随被除数；**除数 = 0 时商、余数都定义为 0**（total）。
3. 全仓 exhaustive TExpr match 共 6 个（`eInstOut` 出现处）：`cirEval`、`cirVL`、`cirKey`、`cirReads`、`coreExprFacts`、`coreEvalQuery`，每个补 4 条 arm（共 24 条）。`cirCondVL`、`leavesOfT` 有 wildcard，不用补。
4. `hdl-ops.typort:116-144` 的 6 个 legacy `/` `%` impl 都改成 typed emitter（`tcoreUDiv/tcoreURem/tcoreSIntDiv/tcoreSIntRem`，见 §5）；转换失败时**原样**回退到 `binary(a, op, b)`，与 S3 规则一致。
5. 打印：SInt 两侧 `$signed(...)`；UInt 两侧 **`$unsigned(...)`**（防止 `asBits/asUInt` 的 signed wire 漏进 unsigned 运算）。golden 的旧形状会变（§4.2）。
6. 验证：`target/agent-divmod-probe.typort`（84 条 rfl，含 4-bit 边界、HVal 层、mirror GADT lowering）与 `target/agent-divmod-table.typort`（4-bit **全值表**：UInt/SInt × 16×16，共 512 条 rfl）在 L13a full-prelude 下均 `verdict: Ok`（§6）。

## 1. 现状与目标语义

- `hdl-ops.typort:116-144` 目前 6 个 op 全是 legacy `Expr`：`Div[UInt,UInt]`、`Div[Nat,UInt]`、`Div[SInt,SInt]`、`Div[Nat,SInt]`、`UInt.%`、`SInt.%`（`binary(this.expr, "/", that.expr)` 等；没有 Nat 版 `%`）。
- UInt 在 typed core 中仍是 raw `hBits w`（`hUInt` 休眠）；SInt 是 `hSInt w`。因此 UInt 新节点以 `hBits w` 索引、SInt 以 `hSInt w` 索引，与现有 `eUBin/eSIntBin` 一致，不需要 kind cast。
- 旧探针 `target/agent-sint-divmod-probe.typort` 的局部 `enum Cmp` 已与并入的 `hdl-core.typort` 的 `Cmp` 重名（`redefine Cmp`），现在不能再单独 `--full-prelude` 通过；本轮的 probe 直接复用 prelude 的 `Cmp`/`bitsCmp`/`bitsMsb`。
- 本文的 `udivmodFuel` 是**指称语义**（给 `cirEval`/`coreEvalQuery`/合同用的定义），不是新的 codegen 算法。Verilog 输出仍是 native `( / )` / `( % )`；设计没有承诺面积/时序。

### 1.1 与 Verilog 语义对齐（必须保留的约定）

| 情形 | 本设计 denotation | 打印出的 Verilog（新节点） |
|---|---|---|
| 两操作数同宽、除数 ≠ 0，UInt | `q=floor(a/b)`，`r=a-q*b` | 两边 `$unsigned(...)`，unsigned `/` `%`，一致 |
| 两操作数同宽、除数 ≠ 0，SInt | `q` 向零截断；`r = a - q*b`（符号随被除数，`|r|<|b|`） | 两边 `$signed(...)`，signed `/` `%`，一致 |
| 除数 = 0 | q = 0 **且** r = 0（total fallback） | 文本不设 guard，Verilog 4-state 仿真 `/0` 得 x；**不一致（已知）** |
| SInt 最小负数 / −1（如 4-bit −8 / −1） | 结果按 w 位补码回绕：−2^(w−1) / −1 = −2^(w−1)，r=0 | w 位结果截断，4-bit rfl 已验证；仿真需对拍 |
| w = 0（`nil`） | 任何 a,b 都按「b=0」→ (nil,nil) | 不提供语义承诺（零宽边界） |

- 「商向零截断、余数随被除数」是 C / IEEE 1364 有符号 `/ %` 的约定：`-7/2=-3`（不是 floor 的 −4），`-7%2=-1`，`7%-2=1`。探针把四种符号组合、以及 `-7/-3`（q=2,r=−1，r 随**被除数**）都钉成了 rfl。
- **除零是我们选择的 total 语义**。HVal 没有「未定义/未知」值，所以必须给值。破坏一致性的地方只在 4-state 仿真边界：合同对「所有输入环境」断言 `/0 = 0` 时，文本生成的 Verilog 在同一环境会得 x。若要文本一致，可在 `cirVL` 打印 `b == 0 ? 0 : a / b` 之类的 guard；本轮**不做**（会再引一个 Bool/比较的打印义务，且增加面积）。建议合同先把除数非零写作前提，或明确这只是 Boolean-domain 的模型。
- **Nat 字面量操作数**：`Div[Nat,UInt]` / `Div[Nat,SInt]` 走 `literal(that)` → `toCoreBitsOp/toCoreSIntOp` → `eBitsLit/eSIntLit w (natToBits w that)`。也就是说 Nat 被**截断成 w 位位形**（SInt 侧按 two's-complement 解释：`SInt[4] / 9` 的除数是 −7，不是 +9）。这与 P0 已迁移的 `Add/Sub/Compare[SInt,Nat]` 等使用同一 literal 约定；但 legacy 的 Verilog 未定宽字面量是 32-bit（`a / 9` 是除以 +9），**超出 w 位可表示范围的 Nat 字面量会语义改变**。详见 §7.3。

## 2. 建议的 TExpr 节点签名

在 `hdl-core.typort` 的 `TExpr` enum 里、`eSIntToBits` 之后 / `eInstOut` 之前插入：

~~~typort
    eUDiv[w: Nat](a: TExpr (hBits w), b: TExpr (hBits w)) -> TExpr (hBits w)
    eURem[w: Nat](a: TExpr (hBits w), b: TExpr (hBits w)) -> TExpr (hBits w)
    eSIntDiv[w: Nat](a: TExpr (hSInt w), b: TExpr (hSInt w)) -> TExpr (hSInt w)
    eSIntRem[w: Nat](a: TExpr (hSInt w), b: TExpr (hSInt w)) -> TExpr (hSInt w)
~~~

- 名字：UInt 侧建议 `eUDiv`/`eURem`（与 `eUCmp`/`eUBin` 的 U 前缀、`hBits` 索引对齐；若 lead 偏好 `eUIntDiv` 亦可，probe 的 mirror 用 `dmeUDiv` 已验签名）。SInt 侧用 `docs/hdl-typed-core-sint-design.md` §2.2 已写的 `eSIntDiv`/`eSIntRem`，不另起短名。**不要**与已有 `eSIntShl/eSIntShr/eSIntBin/...` 冲突。
- 不新增 op 枚举：4 个构造子本身就编码了「无符号/有符号 × 商/余」的 op。每个构造子语义独立，打印/键也用互不相同的标签（§4）。
- 备选（未采纳）：把 `ubDiv/ubRem` 加进 `UBinOp`、`sbDiv/sbRem` 加进 `SBinOp`，复用 `eUBin/eSIntBin`。改动更小（6 处 arm 不需新增），但现在 `sbinBits/ubinBits` 的纯结构语义、`cirVL` 的 `eSIntBin` 统一形状都要按 op 特判（`$signed` 只对 div/rem 必要）；而独立构造子符合本轮「补 6 处 consumer arm」的预期并把 SInt/UInt 的符号打印关系统统显式化。若 lead 想省 arm，此备选的 helper 语义（§3）可原样复用。

## 3. 语义函数（位级 + HVal 层）

以下代码除名字前缀外与 `target/agent-divmod-probe.typort` 逐字一致，已在 L13a full-prelude 通过。放在 `hdl-core.typort` 中 `sresizeVal` 之后、`sbinOpStr` 之前即可；`bitsCmp`/`bitsMsb`/`bitsSub`/`bitsAdd`/`pow2Nat`/`zeros` 都已在该文件里。

~~~typort
def oneBits[w: Nat]: Vec[Boolean] w = match w {
    case zero => nil
    case succ(k) => cons(true, zeros[k])
}

def bitsIsZero[w: Nat](x: Vec[Boolean] w): Boolean = match bitsCmp x (zeros[w]) {
    case cLt => false
    case cEq => true
    case cGt => false
}

// Repeated subtraction. fuel = pow2Nat w = 2^w is enough: for b > 0 the
// quotient floor(a/b) <= 2^w - 1; one extra iteration sees a < b and stops.
def udivmodFuel[w: Nat](fuel: Nat, a: Vec[Boolean] w, b: Vec[Boolean] w, q: Vec[Boolean] w): Tuple2[Vec[Boolean] w, Vec[Boolean] w] =
    match fuel {
        case zero => (q, a)
        case succ(f) => match bitsCmp a b {
            case cLt => (q, a)
            case cEq => udivmodFuel f (bitsSub a b) b (bitsAdd q (oneBits[w]))
            case cGt => udivmodFuel f (bitsSub a b) b (bitsAdd q (oneBits[w]))
        }
    }

// Total semantics: divisor 0 -> (0, 0).
def udivmodBits[w: Nat](a: Vec[Boolean] w, b: Vec[Boolean] w): Tuple2[Vec[Boolean] w, Vec[Boolean] w] =
    match bitsIsZero b {
        case true => (zeros[w], zeros[w])
        case false => udivmodFuel[w] (pow2Nat[w]) a b (zeros[w])
    }

def udivBits[w: Nat](a: Vec[Boolean] w, b: Vec[Boolean] w): Vec[Boolean] w = (udivmodBits a b)._1
def uremBits[w: Nat](a: Vec[Boolean] w, b: Vec[Boolean] w): Vec[Boolean] w = (udivmodBits a b)._2

def sabsBits[w: Nat](x: Vec[Boolean] w): Vec[Boolean] w =
    match bitsMsb x {
        case true => bitsSub (zeros[w]) x
        case false => x
    }

// Truncate-toward-zero signed quotient; 0 for divisor 0.
def sdivBits[w: Nat](x: Vec[Boolean] w, y: Vec[Boolean] w): Vec[Boolean] w =
    match bitsIsZero y {
        case true => zeros[w]
        case false =>
            let p = udivmodBits (sabsBits x) (sabsBits y);
            let q = p._1;
            let sx = bitsMsb x;
            let sy = bitsMsb y;
            match sx ^ sy {
                case true => bitsSub (zeros[w]) q
                case false => q
            }
    }

// Remainder has the sign of the dividend (C/Verilog %); 0 for divisor 0.
def sremBits[w: Nat](x: Vec[Boolean] w, y: Vec[Boolean] w): Vec[Boolean] w =
    match bitsIsZero y {
        case true => zeros[w]
        case false =>
            let p = udivmodBits (sabsBits x) (sabsBits y);
            let r = p._2;
            match bitsMsb x {
                case true => bitsSub (zeros[w]) r
                case false => r
            }
    }
~~~

HVal 层 wrapper（`cirEval` / `coreEvalQuery` 的 arm 直接调用它们；与既有 `ubinVal`/`sbinVal` 同型）：

~~~typort
def udivVal[w: Nat](a: HVal (hBits w), b: HVal (hBits w)): HVal (hBits w) = match a {
    case vBits(_, xa) => match b { case vBits(_, xb) => vBits(w, udivBits xa xb) }
}
def uremVal[w: Nat](a: HVal (hBits w), b: HVal (hBits w)): HVal (hBits w) = match a {
    case vBits(_, xa) => match b { case vBits(_, xb) => vBits(w, uremBits xa xb) }
}
def sdivVal[w: Nat](a: HVal (hSInt w), b: HVal (hSInt w)): HVal (hSInt w) = match a {
    case vSInt(_, xa) => match b { case vSInt(_, xb) => vSInt(w, sdivBits xa xb) }
}
def sremVal[w: Nat](a: HVal (hSInt w), b: HVal (hSInt w)): HVal (hSInt w) = match a {
    case vSInt(_, xa) => match b { case vSInt(_, xb) => vSInt(w, sremBits xa xb) }
}
~~~

### 3.1 为什么成立（说明 + 已验范围）

- `bitsCmp` 是「从 MSB 尾巴向 LSB 递归」的纯结构三值比较（`cEq` 当且仅当逐位相等）；不经过 `nat_lt`，因此两引擎归约路径一致。
- `udivmodFuel(fuel,a,b,q)` 的不变式：每次走非 `cLt` 分支时 `q` 加一、`a` 减 `b`；停在 `a<b` 时 `q = (a0-a)/b`（b>0）。取 fuel=2^w 足够：q 最多 2^w−1，一次成功减法对应一次 fuel 消耗，停止检查的那次也消耗一个（q+1≤2^w）。`b=0` 在 `udivmodBits` 入口先挡成 (0,0)，所以循环里不会做 `-0` 的 2^w−1 次空转。
- `sabsBits` 对 −2^(w−1) 给 1000…0 = 2^(w−1)（无符号可表示），所以 `−8/−1` 的商按 w 位补码回绕到 −8（rfl 验证）；这就是硬件 w 位 `/` 的结果，不是数学上的 +8。
- 固定 w 下全部值是结构常量，rfl 由计算判定；**没有给出任意 w 的归纳证明**（见 §7.1）。`pow2Nat w` 的 fuel 仅对具体 w 能算出来。
- 4-bit 已验证样例（主 probe）：UInt 7/2=3 r1、15/1=15 r0、15/15=1 r0、1/15=0 r1、14/3=4 r2、9/4=2 r1、0/7=0 r0、7/0=0 r0；SInt 7/2=3 r1、−7/2=−3 r−1、7/−2=−3 r1、−7/−2=3 r−1、−8/−1=−8 r0、−8/3=−2 r−2、−7/3=−2 r−1、−7/−3=2 r−1、1/−2=0 r1、−1/2=0 r−1、−7/0=0 r0。全 4-bit 表在 `agent-divmod-table.typort` 中逐对过 rfl。

## 4. TExpr 消费者必须补的 arm（6 个函数 × 4 条）

判据：全仓 `TExpr` 的 exhaustive `match` 都包含 `case eInstOut`，当前 grep 恰为 6 处（`hdl-core.typort` 4 个：`cirEval`、`cirVL`、`cirKey`、`cirReads`；`hdl-core-sem.typort` 2 个：`coreExprFacts`、`coreEvalQuery`）。其余（`cirCondVL`、`leavesOfT` 等）有 wildcard，新增构造子不会报穷尽性，也不用补。

### 4.1 `cirEval`（`hdl-core.typort`，`match e` 内，`eSIntResize` / cast arms 附近）

~~~typort
        case eUDiv(a, b) => udivVal (cirEval a env) (cirEval b env)
        case eURem(a, b) => uremVal (cirEval a env) (cirEval b env)
        case eSIntDiv(a, b) => sdivVal (cirEval a env) (cirEval b env)
        case eSIntRem(a, b) => sremVal (cirEval a env) (cirEval b env)
~~~

### 4.2 `cirVL`（必须把 signedness 钉在文本里）

~~~typort
        case eUDiv(a, b) => "($unsigned(" + (cirVL a) + ") / $unsigned(" + (cirVL b) + "))"
        case eURem(a, b) => "($unsigned(" + (cirVL a) + ") % $unsigned(" + (cirVL b) + "))"
        case eSIntDiv(a, b) => "($signed(" + (cirVL a) + ") / $signed(" + (cirVL b) + "))"
        case eSIntRem(a, b) => "($signed(" + (cirVL a) + ") % $signed(" + (cirVL b) + "))"
~~~

- **SInt 必须两边都 `$signed(...)`**（只包左或只包右会退化成 mixed-sign → unsigned；见 `docs/archive/review-l13/a5-r1.md` P1-4）。legacy 的 `(sa / sb)` 是错的，新文本会改 golden。
- **UInt 必须两边都 `$unsigned(...)`**（本轮新增的观察）：SInt 迁移引入 `eSIntToBits` 后，`asBits`/`asUInt` 的结果 `cirVL` 只是 `cirVL a`（不强加符号）；若 `a` 是 `signed wire`，`eSIntToBits(a)` 打印出来还是 `s` 这个名字，于是 `(a / b)` 在 Verilog 里会按有符号解释。两个 operand 都来自 `asUInt` 时最明显：`s.asUInt / t.asUInt` 的文本若是 `(s / t)` 就按 signed 除。`$unsigned(...)` 是无符号的 `$signed(...)` 对偶，用来把 hBits 运算固定在 unsigned 语义。现有 `eUCmp`/`eShr` 也有同类漏口（它们目前打印裸 `(a < b)` / `(a >> n)`），不在本 slice 修，但同类需要 lead 知道。
- `$unsigned`/`$signed` 都是 Verilog-2001 system function：用 Verilator 4.024 对含这两者的最小模块跑 `--lint-only -Wno-fatal` 为 exit 0（没有做仿真）。
- `cirCondVL` 不用改：除法结果不是 Bool，没有条件外层括号可去。
- **golden 变化**（`src/L13_namespace/legacy_tests.rs:1568-1574`，`14-arithmetic-extra.typort`，待改）：

  | 旧 | 新（迁移后） |
  |---|---|
  | `(a / b)` | `($unsigned(a) / $unsigned(b))` |
  | `(a % b)` | `($unsigned(a) % $unsigned(b))` |
  | `(a / 3)` | `($unsigned(a) / $unsigned(3))` |
  | `(sa / sb)` | `($signed(sa) / $signed(sb))` |
  | `(sa % sb)` | `($signed(sa) % $signed(sb))` |

  这几条旧子串在新文本里都不再出现；只影响会走 typed lowering 的模块（该例所有操作数都是直接声明/字面量，会走）。本文件不改 gate。

**`eSIntLit` 的打印前置缺陷（重要，另见 §7.2）**：`cirVL` 的 `eSIntLit(_, bits)` 现在打印 `nat_to_dec (bitsToNat bits)`，没有宽度/符号。`eSIntLit 4 (1001)` 应表示 −7，却打印 `9`；`$signed(9)` 是 32-bit 的 +9，不是 4-bit 的 −7。所以新的 `$signed(cirVL b)` 对「高位为 1 的 SInt 字面量」仍然会打错；对 `a / 2` 这种小正字面量才对。`eSIntCmp` 现在也踩这个。修法建议（二选一，需要同 SInt slice 合并）：

  1. `eSIntLit(w, bits)` 打印带宽度的 signed 常量，如 `4'sd9`（`nat_to_dec w + "'sd" + nat_to_dec (bitsToNat bits)`；Verilator lint 接受），或 `$signed(4'd9)`。这会让所有 SInt 字面量 golden 变化。
  2. 只在 div/rem/cmp 的 arm 内对字面量特判；但 `cirVL` 的 arm 拿不到隐式 `w`（GADT 索引不在普通 pattern 的显式字段里），不好做；且 eSIntCmp 同样需要。

  本轮不改 `src`；请 lead 决定把它并入本次 SInt 迁移还是单独修。不修就不能对「含高位为 1 的 SInt 字面量的 `/ %`」声称打印语义对齐。

### 4.3 `cirKey`（必须互异，别抄旧缺 op/bits 的坏例）

~~~typort
        case eUDiv(a, b) => "UDiv(" + (cirKey a) + "," + (cirKey b) + ")"
        case eURem(a, b) => "URem(" + (cirKey a) + "," + (cirKey b) + ")"
        case eSIntDiv(a, b) => "SIntDiv(" + (cirKey a) + "," + (cirKey b) + ")"
        case eSIntRem(a, b) => "SIntRem(" + (cirKey a) + "," + (cirKey b) + ")"
~~~

- 新增的 4 个 key 前缀在 `src/**` 中 grep 无碰撞；`cirKey` 的既有 `SR(`（`eSIntResize`）、`S(`（`eSlice`）、`SB[`/`SC[` 都不与我们这 4 个重复。
- 构造子本身区分 op（没有丢 op 的问题）；两 operand 的完整 `cirKey` 都进 key（字面量 bits 已由 `eSIntLit/eBitsLit` 的 `cirKey` 带 `bitsKeyStr`），所以 `7/2` 与 `7/3` 不会同 key。
- 既有 `eBitsLit/eUIntLit/eSIntLit` 的 key 已含 bits（当前代码 `"BL:"+w+":"+bitsKeyStr` 等），eUBin/eSIntBin 也已用 op 字符串（`UB[...]` / `SB[...]`）；`docs/hdl-typed-core-sint-design.md` §6 说「cirKey 缺 op/bits」可能是旧状态，我读到的当前文件已不是那样。

### 4.4 `cirReads`（read set 必须包含两 operand；顺序沿用既有 `cirReads` 约定，先 a 后 b）

~~~typort
        case eUDiv(a, b) => cirReads b (cirReads a acc)
        case eURem(a, b) => cirReads b (cirReads a acc)
        case eSIntDiv(a, b) => cirReads b (cirReads a acc)
        case eSIntRem(a, b) => cirReads b (cirReads a acc)
~~~

### 4.5 `coreExprFacts`（`hdl-core-sem.typort`；instOK/varNames 合并两 operand）

~~~typort
    case eUDiv(a, b) => coreFactsMerge (coreExprFacts core a) (coreExprFacts core b)
    case eURem(a, b) => coreFactsMerge (coreExprFacts core a) (coreExprFacts core b)
    case eSIntDiv(a, b) => coreFactsMerge (coreExprFacts core a) (coreExprFacts core b)
    case eSIntRem(a, b) => coreFactsMerge (coreExprFacts core a) (coreExprFacts core b)
~~~

### 4.6 `coreEvalQuery`（`hdl-core-sem.typort`；qExpr arm 内与 `cirEval` 同语义）

~~~typort
        case eUDiv(a, b) => udivVal (coreEvalQuery core env (qExpr a)) (coreEvalQuery core env (qExpr b))
        case eURem(a, b) => uremVal (coreEvalQuery core env (qExpr a)) (coreEvalQuery core env (qExpr b))
        case eSIntDiv(a, b) => sdivVal (coreEvalQuery core env (qExpr a)) (coreEvalQuery core env (qExpr b))
        case eSIntRem(a, b) => sremVal (coreEvalQuery core env (qExpr a)) (coreEvalQuery core env (qExpr b))
~~~

### 4.7 无需改的其它地方

- `coreRecordStmt`、`toCore`/`toCoreOp`、`coreBoxAt`、`coreDefsTyped`、`hvalEq`、`hTypeDecEq`、`castHVal`、`coreOut*`：这些只按 `t: HType` 分发，不看 TExpr 构造；新增节点在 `tcore(box)` 里会被 `coreBoxAt[hBits w]`/`coreBoxAt[hSInt w]` 解出，无需 whitelist 修改。
- `hvalEq` 对 hSInt 已是 bitsEq（−7 的位形相等）；不用改。
- `toCoreBitsOp`/`toCoreSIntOp`：现有 whitelist 已包含 `tcore box`、`literal(v)`、`create*Width`、`subSignal`，足够接这两个 emitter；失败返回 None → legacy fallback。
- `cirCondVL`/`leavesOfT`：wildcard，见 §4 开头。

## 5. `hdl-ops.typort` 迁移与 fallback

统一规则（同 P0 的 SInt emitters）：**先试 `toCoreBitsOp[width]` / `toCoreSIntOp[width]`；两个 operand 都成功才发 `tcore(corePack[...] (新节点 ...))`，任一失败就原样返回 legacy `binary(a, op, b)`**。不做 `natDecEq width width2`（参数化 module 的 neutral width 会卡住→dangling）；失败 ⇒ 该 module 的 core 落 legacy ⇒ `supported=false` ⇒ `lowerTopTree=None`，不猜不错证。

### 5.1 新的 tcore helpers（放 `hdl-core.typort`；`tcoreUBin` / `tcoreUCmp` 与 `tcoreSIntBin` / `tcoreSIntCmp` 附近）

~~~typort
def tcoreUDiv[w: Nat](a: Expr, b: Expr): Expr =
    match toCoreBitsOp[w] a {
        case Some(x) => match toCoreBitsOp[w] b {
            case Some(y) => tcore(corePack[hBits w] (eUDiv(x, y)))
            case None => binary(a, "/", b)
        }
        case None => binary(a, "/", b)
    }

def tcoreURem[w: Nat](a: Expr, b: Expr): Expr =
    match toCoreBitsOp[w] a {
        case Some(x) => match toCoreBitsOp[w] b {
            case Some(y) => tcore(corePack[hBits w] (eURem(x, y)))
            case None => binary(a, "%", b)
        }
        case None => binary(a, "%", b)
    }

def tcoreSIntDiv[w: Nat](a: Expr, b: Expr): Expr =
    match toCoreSIntOp[w] a {
        case Some(x) => match toCoreSIntOp[w] b {
            case Some(y) => tcore(corePack[hSInt w] (eSIntDiv(x, y)))
            case None => binary(a, "/", b)
        }
        case None => binary(a, "/", b)
    }

def tcoreSIntRem[w: Nat](a: Expr, b: Expr): Expr =
    match toCoreSIntOp[w] a {
        case Some(x) => match toCoreSIntOp[w] b {
            case Some(y) => tcore(corePack[hSInt w] (eSIntRem(x, y)))
            case None => binary(a, "%", b)
        }
        case None => binary(a, "%", b)
    }
~~~

### 5.2 六个 impl 的改法（`hdl-ops.typort:116-144`）

| 现 impl | 新 body |
|---|---|
| `Div[UInt[width], UInt[width]]` `/` | `UInt.mk(None, tcoreUDiv[width] this.expr that.expr)` |
| `Div[Nat, UInt[width]]` `/` | `UInt.mk(None, tcoreUDiv[width] this.expr (literal(that)))` |
| `Div[SInt[width], SInt[width]]` `/` | `SInt.mk(None, tcoreSIntDiv[width] this.expr that.expr)` |
| `Div[Nat, SInt[width]]` `/` | `SInt.mk(None, tcoreSIntDiv[width] this.expr (literal(that)))` |
| `UInt[width].%(that: UInt[width])` | `UInt.mk(None, tcoreURem[width] this.expr that.expr)` |
| `SInt[width].%(that: SInt[width])` | `SInt.mk(None, tcoreSIntRem[width] this.expr that.expr)` |

完整落到 `hdl-ops.typort` 的形态：

~~~typort
impl[width: Nat] Div[UInt[width], UInt[width]] for UInt[width] {
    def /(that: UInt[width]): UInt[width] =
        UInt.mk(None, tcoreUDiv[width] this.expr that.expr)
}
impl[width: Nat] Div[Nat, UInt[width]] for UInt[width] {
    def /(that: Nat): UInt[width] =
        UInt.mk(None, tcoreUDiv[width] this.expr (literal(that)))
}
impl[width: Nat] Div[SInt[width], SInt[width]] for SInt[width] {
    def /(that: SInt[width]): SInt[width] =
        SInt.mk(None, tcoreSIntDiv[width] this.expr that.expr)
}
impl[width: Nat] Div[Nat, SInt[width]] for SInt[width] {
    def /(that: Nat): SInt[width] =
        SInt.mk(None, tcoreSIntDiv[width] this.expr (literal(that)))
}
impl[width: Nat] UInt[width] {
    def %(that: UInt[width]): UInt[width] =
        UInt.mk(None, tcoreURem[width] this.expr that.expr)
}
impl[width: Nat] SInt[width] {
    def %(that: SInt[width]): SInt[width] =
        SInt.mk(None, tcoreSIntRem[width] this.expr that.expr)
}
~~~

- fallback 的 legacy 形状就是现在 hdl-ops 那三行的 `binary(...)`，所以不支持模块的产码字节不变。新增的 `eUDiv/eURem/eSIntDiv/eSIntRem` 只可能在两个 operand 都转换成功时出现。
- 为什么 UInt 侧不用 `toCoreUInt[w]`：`UInt` 的声明叶是 `createWidth`（`hBits`），`toCoreUInt` 不认它；当前 typed core 的 `UInt` 就是 `hBits`（见 S4 设计）。这里的 `toCoreBitsOp` 会接受 `create*Width`/`tcore box`/`literal`/`subSignal`，与 `tcoreUBin` 完全一样。
- Nat 形式仅 `toCore*Op` 的 `literal(v)` 转 `natToBits[w] v` 路径，无其他新 magic；见 §7.3 的范围警告。
- 任何转换失败都会停在 legacy，所以优先保持「可转换才发 tcore」的合同口径。

## 6. 验证记录（2026-12-21，L13a / full-prelude）

使用 `target/debug/l13a.exe`（已有构建；`--full-prelude`）。每个进程外加 PowerShell `Start-Process ... WaitForExit(180000)` 的硬超时，避免挂死 runner。核心命令：

```powershell
$p = Start-Process -FilePath target\debug\l13a.exe -ArgumentList @('check','target\agent-divmod-probe.typort','--full-prelude','--json') -PassThru -NoNewWindow -RedirectStandardOutput out.txt
if (-not $p.WaitForExit(180000)) { $p.Kill() }
Get-Content out.txt
```

（`--json` 的 `error` 截 160 字符；失败定位用非 json 的 `--full`。）结果：

| 文件 | 内容 | l13a full-prelude | 用时（含 prelude load） |
|---|---|---|---|
| `target/agent-divmod-probe.typort` | 位级语义 + HVal wrappers + mirror GADT 签名/eval + 84 条 `= rfl` 证明（4-bit 具体、HVal 层、lowering eval） | `verdict: Ok`，`error: ""`，`parse_errors: 0`，退出 0 | ~5.3 s |
| `target/agent-divmod-table.typort` | 同语义定义 + 生成的 `16×16×2` 全值表（UInt/SInt 各 256 对，每对断言 `Eq (divmodBits a b) (pair q r)`，512 条 rfl） | `verdict: Ok`，`error: ""`，`parse_errors: 0`，退出 0 | ~8.6 s |

- main probe 的 84 条 rfl：4-bit unsigned 的典型/边界对（含 15/15、1/15、14/3、9/4、7/7），signed 四象限 + `−8/−1` + 除零，HVal 层的 `vBits/vSInt` 断言，以及 `dmEval (dmeUDiv ...)` 等 4 条 lowering eval 断言。
- **mirror GADT**（probe 的 `enum DmExpr(t: HType)`）：与建议的 4 个构造子签名同形、`dmeBits/dmeSInt` 两个 base；并写了按 HType 索引的 `dmEval`（形如 `case dmeUDiv(a,b) => dmUdivVal (dmEval a) (dmEval b)`）。它在 L13a 过，说明这些构造子的 index refinement 足够写 `cirEval/coreEvalQuery` 的 arm 形状；**不是**实际 TExpr 已存在的意思。
- table probe 的期望值由独立 JS 参考（`b=0→(0,0)`；unsigned floor；signed `Math.trunc(a/b)` 然后 `r=a−q*b`，再 `&15` 成 4-bit 位形）生成后逐条 rfl 验证；改了期望后再跑会报 `can't unify`（调试时遇过一次并确认是期望写错）。
- 另：把 probe 的 `dm` 前缀删掉得到 `target/agent-divmod-doccheck.typort`（文档 §3 语义块用的短名），同一个 full-prelude 命令也 `verdict: Ok`（~5 s）——确认文档代码块无重名、逐字可编译。
- 无 `--full-prelude` 的 Reference 引擎本轮没跑；没有改 src，所以也没有 cargo test 结果可报。
- 小提醒：本轮曾撞上并发编辑中的 prelude 临时 parse error（`leftover token + @ ...`），等 mtime 稳定后重跑通过；若 lead 合并时测试在 4–10 s 内 random Err，先看 prelude 是否又正在被写。

## 7. 风险 / 限制 / 未决（诚实清单）

1. **没有任意 w 的证明。** 只有具体 4-bit：主 probe 的样例 + 全值表；`pow2Nat w` 在符号 w 下是中性 `match`，`rfl` 不会归约出 fuel（这是 L13a 的归约机制，不是引擎分歧）。没有写 induction、没有给「∀w. udivmodBits = 除法」的定理；`udivmodFuel` 的 2^w 上界只是上述文字论证。若要做「任意 w 合同」，需要单独的结构归纳/引理工作。
2. **`eSIntLit` 的打印（前置缺陷，§4.2）**：`eSIntLit(w,bits)` 的 `cirVL` 只打 bitsToNat 的十进制（无 w、无 signed）。对高位为 1 的字面量，`$signed(cirVL b)` 即使有 `$signed` 也仍不是 w-bit 的负值（`4-bit 1001` → 文本 `9` → `$signed(9)`=32-bit +9）。这条影响 eSIntCmp **和**本例 div/rem 与 Nat 形式的 `Div[Nat,SInt]`；新 design 不能声称「打印已对齐」。修复建议见 §4.2（例如把 eSIntLit 打成 `4'sd9`/`$signed(4'd9)`，或带宽度）；需要 lead 决定是否随本次 SInt 迁移一起做并接受 golden 变化。
3. **Nat 字面量截断**：`toCore*Op literal` 把 `that` 压成 `natToBits w that`。`UInt[4] / 17` 的 divisor 变 1（legacy 32-bit Verilog 是除以 17 → 0）、`SInt[4] / 9` 的 divisor 变 −7（legacy 是 +9）。这继承了 P0 的 `Compare[SInt,Nat]` 等已经采用的约定（见 SInt design §9 item 11）。可选处置：(a) 接受「typed core 中 Nat literal 就是 w-bit 位形」（与既有 P0 一致；本稿默认）；(b) 为 `Div[Nat,*]` 加「literal 落在范围内才转换，否则 legacy fallback」的 guard（要用 `nat_lt`/`natDec`，对参数化 neutral width 可能停在 fallback，且和既有 P0 的 Nat 比较约定不一致）；(c) 改更大范围的 Nat literal 语义。请 lead 拍板。
4. **除零**：denotation=0（q 和 r 都是）是 **total 化选择**；打印的 Verilog 无条件 `/0` 在 4-state 仿真给 x。要仿真/合同一致，需要加 guard 或把合同的前提写成 b≠0。合同若全称量化所有 input 并声称 `/0 = 0`，与 Verilog 文本在 4-state 下不一致。本文档明确记此差异。
5. **溢出边界**：`−2^(w−1) / −1` 按 w-bit 回绕为 `−2^(w−1)`（4-bit rfl 过）；需和 Verilog 仿真/旧 golden 对拍确认。`sabsBits` 对最小负数自身仍返回同一位形，所以无符号阶段可表示 2^(w−1)；这点是正确的补码处理。
6. **打印/仿真未全对齐**：`$signed/$unsigned` 只做了 Verilator 4.024 `--lint-only` 过，未跑仿真；Icarus 在本机直接崩（STATUS_ENTRYPOINT_NOT_FOUND），没拿到它的语义输出，不把它当证据。旧 gate golden 的 5 条文本会变（§4.2），lead 要同步。
7. **`$unsigned` 是新文本义务**：若 lead 不想改 UInt 侧的 5 条 golden 的 `$unsigned` 包装，可退而只对 SInt 用 `$signed` 并依靠 hBits 的「unsigned invariant」；但 `eSIntToBits/asBits` 的打印已经打破该 invariant（两个 signed wire 做 UInt `/` 会按 signed 算），我不建议省。`eUCmp`/`eShr` 也有同类漏口，是既有问题（本稿没改）；`docs/hdl-typed-core-sint-design.md` §3.1 的「eSIntToBits 只打 cirVL a → 回到 unsigned 语境」在 Verilog 的表达式 signedness 规则下不成立，建议后续一起加 `$unsigned`。
8. **hUInt 仍是休眠 kind**：UInt 节点以 `hBits` 索引。若以后把 UInt 改成 hUInt（完整 kind 通道），这 4 个节点要跟着重新索引（和 eUBin/eUCmp 一起）。现在这样与现有 P0/P1 一致。
9. **`cirKey` 的新 tag 已验证无碰撞**（4 个新前缀在 `src/**` grep 0 命中）；但这是字符串约定，不是机器证明。any when 的 key 合并走 `cirKey`，所以两 operand 不同/op 不同的字面量不会撞。
10. **性能**：4-bit 全表 + prelude load 只 ~8.6 s；未测 8-bit 全表/符号 w。fuel=2^w 的逐次减法在 w 大时只适合当 denotation（e.g. 32-bit 真正调用会爆），不适合当 rfl 证明策略；实际硬件是 native `/ %`，不跑这个循环。若后续要证 8/16-bit 合同建议做 restoring-division 语义并证与 `udivmodBits` 等价，不在本轮量级。
11. **参数化 width**：本次的 emitter 设计只用 `toCore*Op[width]`（GADT wrapper 的 width），不在 operator body 里做 `natDecEq`；预期与 P0 的 `paramSIntOps` 回归同型，但本轮没跑 `cargo test` 也没跑 param regression。新 TExpr 的 `w` 是隐式索引（pattern 不显式绑定），没有像 `eSIntResize` 那样的额外显式宽度字段。
12. **没有动 gates/tests/examples**（遵守 Phase-1）。§6 的 Ok 只证明「probe 的定义在 L13a 可 elaboration + rfl 成立」，**不等于**集成后的 core lowering/合同过：那是 Phase-2 的 cargo test 工作。

## 8. 文件修改清单（Phase-2 适用；现在都没改）

| 文件 | 要改什么 |
|---|---|
| `src/prelude/hdl/hdl-core.typort` | `TExpr` 加 4 个构造子；加 §3 的位级/HVal helper；`cirEval`、`cirVL`、`cirKey`、`cirReads` 各 4 arm；加 §5.1 的 4 个 `tcore*` helper |
| `src/prelude/hdl/hdl-core-sem.typort` | `coreExprFacts` 4 arm；`coreEvalQuery` 的 `qExpr` 4 arm |
| `src/prelude/hdl/hdl-ops.typort` | 6 个 impl 改 typed emitter（§5.2） |
| `src/prelude/hdl/hdl-core.typort`（SInt slice，可选但强烈建议） | `cirVL` 的 `eSIntLit(w,bits)` 带宽度的 signed 打印（§7.2）；否则 literal 操作数的 `/ %`（及既有 cmp）仍错 |
| `src/L13_namespace/legacy_tests.rs:1568-1574`（golden；lead 或整合者） | 5 条旧 `/ %` 子串按 §4.2 表改成新文本（不要漏 `(sa / sb)`、`(sa % sb)`） |
| 新 `tests/hdl_divmod_tests.rs`（或 lead 指定名；Phase-2） | 建议至少：模块 lowering 到 `CombCore`、`coreEvalQuery`/`cirEval` 对 4-bit 常量断言、打印含 `$unsigned`/`$signed` 的形状、除零 total、参数化 width 不 dangling（仿 SInt 的 `paramSIntOps`） |
| 本文件 `docs/hdl-divmod-design.md` | 新设计文档（已写） |
| `target/agent-divmod-probe.typort`、`target/agent-divmod-table.typort` | 本轮 probe（git 忽略的 target/ 下；已跑通） |

其它不需要改：`toCore*` / `coreBoxAt` / `hvalEq` / `hTypeDecEq` / `castHVal` / `coreOutBits` 系（按 HType 分发，不按 TExpr 构造）；`cirCondVL` / `leavesOfT`（wildcard）。`docs/hdl-typed-core-sint-design.md` 按 lead 要求没改。

**建议 Phase-2 顺序**：先按 §3 贴 helper、§2 加构造子、§4 补 6 个 consumer arm + §5.1 helper，编译；再改 hdl-ops 6 个 impl；跑 `l13a check` 的 14-arithmetic-extra 看新文本；然后加新 test/example（小心不要先跑长测试）；最后再决定是否加 `eSIntLit` 打印修复。任何 `eSIntLit` 打印修都会扩大 golden 面，建议和 lead 对齐后再做。

## 9. 给 lead 的拍板项（按重要性）

1. `eSIntLit` 打印修复是否纳入这次（§7.2）？不纳入则 div/rem 的「打印语义对齐」有洞。
2. Nat literal 的截断约定：接受 w-bit 约定，还是给 `Div[Nat,*]` 加范围 guard/fallback（§7.3）？
3. UInt 打印是否加 `$unsigned`（推荐加；会改 14a 的 3 条 UInt golden 文本）？SInt 打印当然要 `$signed`。
4. 构造子命名 `eUDiv/eURem` 是否定稿（我按这个写的 probe）。
5. 是否要 Phase-2 里顺便把「eSIntCmp 打印对 literal 的洞」和「eUCmp/eShr 在 eSIntToBits 后的 signedness 洞」一起记账；本轮只记录没动。

## 10. Phase 2 实施记录（2026-12-21，实现完成）

**状态：已实现并通过 lead 指定的 15 个 L13a suites（25 passed / 0 failed）；新增 `hdl_divmod_proof_tests` 3 passed / 0 failed（单独跑）；`hdl_l13a_examples_gate` 通过（未改 gate，当前 41 examples 的 gate 未把新 example 列入）。**

### 10.1 实际改动文件

- `src/prelude/hdl/hdl-core.typort`：`TExpr` 加 4 个构造子；§3 位级 + HVal 语义；`cirEval`/`cirVL`/`cirKey`/`cirReads` 各 4 arm；`tcoreUDiv`/`tcoreURem`/`tcoreSIntDiv`/`tcoreSIntRem`；另外修了 `natToBits`（见 §10.3）。
- `src/prelude/hdl/hdl-core-sem.typort`：`coreExprFacts` 4 arm；`coreEvalQuery` 4 arm。
- `src/prelude/hdl/hdl-ops.typort`：6 个 `/ %` impl 改 typed emitter（§5.2）。
- `src/L13_namespace/legacy_tests.rs:1569-1573`：只改 5 条受影响 golden 子串（`14-arithmetic-extra.typort`）为新 `$unsigned`/`$signed` 文本。
- 新 `examples/hdl_divmod_proof.typort`：module `divMod4`（6 个输出覆盖 6 个 impl）；`DivMod4Contract`（4 个 same-width 输出，全 env rfl）、`DivMod4NatContract`（2 个 Nat literal 输出 / rfl）；真实的 `cirEval` / `coreEvalQuery` 4-bit 常量 rfl（7/2、−7/2、除数 0）；打印 lowering 证明和 moduleTreeVL。
- 新 `tests/hdl_divmod_proof_tests.rs`（3 测）：contract/打印形状；Backend 零 ERROR；参数化 `w` 的 `/ %` 不 dangling。
- 本文件（§10）。

### 10.2 测试命令与结果

```text
cargo test --test hdl_divmod_proof_tests
  -> 3 passed; 0 failed  (contract/print, no-errors, param-width)

cargo test --test hdl_typed_core_tests --test hdl_shift_proof_tests \
  --test hdl_typed_core_edge_tests --test hdl_typed_core_cirkey_tests \
  --test hdl_contract_proof_tests --test hdl_hierarchy_core_tests \
  --test hdl_inline_hierarchy_tests --test hdl_hierarchy_builder_tests \
  --test hdl_uint_more_tests --test hdl_sint_ops_tests \
  --test hdl_sint_proof_tests --test hdl_sint_extras_tests \
  --test hdl_compose_proof_tests --test hdl_param_adder_tests \
  --test hdl_l13a_examples_gate
  -> all ok; 25 passed; 0 failed (15 test binaries, cargo_exit=0)
```

| suite | passed | suite | passed |
|---|---|---|---|
| hdl_typed_core_tests | 5 | hdl_shift_proof_tests | 3 |
| hdl_typed_core_edge_tests | 2 | hdl_typed_core_cirkey_tests | 1 |
| hdl_contract_proof_tests | 1 | hdl_hierarchy_core_tests | 1 |
| hdl_inline_hierarchy_tests | 1 | hdl_hierarchy_builder_tests | 1 |
| hdl_uint_more_tests | 1 | hdl_sint_ops_tests | 1 |
| hdl_sint_proof_tests | 1 | hdl_sint_extras_tests | 3 |
| hdl_compose_proof_tests | 1 | hdl_param_adder_tests | 2 |
| hdl_l13a_examples_gate | 1 | **合计** | **25** |

另：`target/debug/l13a.exe check examples/hdl_divmod_proof.typort --full-prelude --json` → `verdict: Ok`。重跑新增 suite 后，15-suite 矩阵的原始输出保存在 `target/divmod_tests_out.txt`（15 个 `test result: ok`）。

### 10.3 实现中发现的既有 L13a Nat bug 与 `natToBits` 修复（额外改动，必须知会）

- L13a 保留递归的 `nat_div`/`nat_rem`（cxt.rs 注释称保持 prelude 递归 def）；它们**在整除时差一**：L13a 实测 `nat_div 2 2 = 0`、`nat_rem 2 2 = 2`、`nat_div 4 2 = 1`、`nat_rem 4 2 = 2`。
- 原 `natToBits` 用 `nat_rem`/`nat_div` 逐位，因此具体值也错：`bitsToNat (natToBits[4] 2) = 0`、`… 5 = 1`、`… 8 = 6`（0..15 的实测表）。于是 `a / 2` 经 `literal(2)` 变成 `eBitsLit 4 0`，打印 `$unsigned(0)`（我们新 example 第一版就撞到）。这不只是 divmod 的设计问题：所有走 `toCore*Op literal(v)` 的 Nat 字面量都受影响（例如 `a + 2`）。
- 修法（在 `hdl-core.typort`，未改 `core/nat.typort`）：新增结构递归的 `natParity` / `natHalf`，`natToBits[w] (v)` 改为 `cons (natParity v) (natToBits[k] (natHalf v))`；不再经过 `nat_div/nat_rem`。L13a 上实测 round-trip `bitsToNat (natToBits[4] n) == n`（0..15）；`bitsToNat (natToBits[4] 2) = 2`，新 example 的 `qNat`/`sqNat` 打印 `$unsigned(2)`/`$signed(2)`。改后上列 15 suites 全部通过。
- **未修**：`core/nat.typort` 的 `nat_div`/`nat_rem` 本体（不在本 slice 文件范围，且它被 Reference 链使用）。直接写 Nat `2/2` 仍可能得 0；这是既有独立 bug，建议另开 slice。`natToBits` 改后的定义对符号 v 仍会卡（与改前相同的非可判定性）；未做任意 w 定理。

### 10.4 本轮没做 / 仍留的限制

- **`eSIntLit` 打印洞未修**（§4.2 / §7.2 仍适用）：`eSIntLit(w,bits)` 仍打 `bitsToNat` 十进制；高位为 1 的 SInt 字面量在 `$signed(...)` 中仍是 32-bit 正值。影响 eSIntCmp 与 div/rem 的 literal 操作数；按 lead 指示未做（改动面大）。
- **`$unsigned` 已按 §4.2 实装**（eUDiv/eURem 两侧），带来的 5 条 golden 已同步；`eUCmp`/`eShr` 的 signedness 漏口未动（既有，本轮只记录）。
- 除零 total=(0,0) 与无 guard 的 Verilog `/0 = x` 的差异保持（§1.1/§7.4）；未加 guard。
- 没有任意 w 的证明；只有具体 4-bit 全值表（`target/agent-divmod-table.typort`）+ 主 probe。`-8/-1` 回绕、Nat literal 截断约定（§7.3）未变。
- 参数化 width 的 4 个 `/ %` 输出已在新增 suite 验过不 dangling；没跑 `cargo test --features l13a --lib` 全库、也没跑其它未列 suites。

