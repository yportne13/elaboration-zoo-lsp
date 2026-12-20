# HDL typed core：SInt 有符号运算、符号扩展与 kind casts（S3e 预备设计）

> 状态：**设计 + 可执行语义原型**（未改 `src/`；`target/agent-sint-*.typort` 原型，target 被 git 忽略）。
> 基线：master HEAD `404fddf2` 的共享工作树；写作时工作树里另有并发 shift 切片的未提交改动
> （hdl-core 已加 `eSIntShl/eSIntShr/eSIntShlVar/eSIntShrVar`、`shiftRightArithBits*`，hdl-ops 已迁 SInt 移位）。
> 文中行号按 2026-12-20 18:40 的共享工作树；若并发改动再改行号，以符号名为准。

## 0. 结论摘要（lead 可直接照此开工）

1. **不把 SInt 塞进 `eUBin/eUCmp/eUNot/eResize`，也不 cast 成 `hBits` 再借无符号算子。**
   在 `TExpr` 增加 **以 `hSInt w` 为索引**的专属节点族：`eSIntNot`、`eSIntNeg`、
   `eSIntBin`、`eSIntCmp`、`eSIntResize`（第二梯队：`eSIntDiv`、`eSIntRem`；kind cast：
   `eBitsToSInt`、`eSIntToBits`）。语义在 `hSInt w` 上定义，`hSInt` 索引自始至终一致：
   `CoreSig(createSInt*) = hSInt w`、`toCoreSIntOp/w`、`eSIntLit w`、`eEq/eNeq` 都在同一索引上。
2. **移位不要重复加**：并发 shift 切片已加 `eSIntShl/eSIntShr/eSIntShlVar/eSIntShrVar` 与
   `shiftLeftBits/shiftRightArithBits/shiftRightArithBitsVar`；本设计直接采用，不再提议 `eSShr` 等。
3. **语义只用 Boolean / Vec / List 的结构递归**（`bitsCmp` 从尾巴比较、`flipMsb` 后取无符号序、
   `resizeSBits` 逐位消费 `w2`、SAR 用 list drop+repeat、div/rem 用 |x|÷|y| + 逐次减法）。
   不经过 `nat_add/nat_mul/nat_sub/nat_div/nat_rem/nat_lt` 或 `bitsToNat` 的组合式，避开问题 A。
4. **发射器必须用 `toCoreSIntOp`（不检查宽度），绝不能在 operator body 里 `natDecEq`**（问题 B）；
   `eSIntResize` 的结果索引用显式 `w2`，写法照 `eResize`。赋值 lowering 仍走带检查的 `toCore`，不放宽。
5. **kind casts 只做当前模型里真实存在的 kind 差**：UInt/Bits 声明现在都是 raw `hBits w`（`hUInt` 是休眠 kind），
   所以 `asBits`/`asUInt` 在核心层是恒等（不造节点）；`asSInt`/`SInt.asBits`/`SInt.asUInt` 用显式
   `eBitsToSInt` / `eSIntToBits`（逐位恒等，仅换 HType 索引）。把 `hUInt` 变成真 kind 是另一项更大改动，本稿不夹带。
6. **打印机义务（实现时）**：SInt 语义节点不能退回 legacy 的裸 `(a < b)` / `(a / b)`：legacy 只有 `>>>` 加了
   `$signed(lhs)`，比较/除模在混合 signedness 下按无符号求值（docs/archive/review-l13/a5-r1.md P1-4）。
   新 eSIntCmp/eSIntDiv/eSIntRem 建议两侧都 `$signed(...)`；eSIntResize 必须显式符号扩展或 `$signed`，
   不能只打印操作数；`eBitsToSInt` 打印 `$signed(x)`。
7. **原型已双引擎验证**（`typort check` = Reference；`l13a check --full-prelude --json` = L13a）：
   `target/agent-sint-compare-probe.typort`、`-resize-shift-probe`、`-sbin-probe`、`-divmod-probe` 四个文件
   的语义定义与全部 rfl 定理均 Ok。
8. **顺手发现既有 typed core 的危险漏洞**（独立于 SInt，但新节点 cirKey 一定不要复制）：
   `cirKey` 对字面量只编码宽度、对 `eUBin/eUCmp` 不编码 op；`coreMuxBind` 用 `cirKey` 相等就跳过 `eMux`。
   探针 `target/agent-sint-litkey-probe.typort` 证明：`when sel { y := 0 } otherwise { y := 1 }` 能 lower 成 `Some`，
   但 `sel=false` 时输出 0（应为 1）。详见 §6。**建议 lead 在实现 SInt 切片的同时修 cirKey。**

## 1. 现状调研

### 1.1 `hdl-ops.typort` 里的 SInt 语义（当前工作树）

| 族 | 行 | 当前实现 | 语义 / 要点 |
|---|---|---|---|
| `+ -` | 44-47, 70-73 | `binary(expr, op, expr)`，`Nat` 右操作数经 `Into` 变 literal | 同宽，mod 2^w 回绕（补码加/减）。`Nat + SInt` 经 `that.into` 后仍落到同一 `+`。 |
| `*` | 54-68 | `SInt[w] * Nat` → 同宽 `* literal`；`SInt[w1]*SInt[w2] → SInt[w1+w2]` | signed×signed 结果宽度 w1+w2（同 `UInt*UInt` 规则）；`Nat` 形式同宽。 |
| `+^ -^` | 97-108 | `{msb x, x} ± {msb y, y}` 再 `binary(expr, "+" 或 "-", expr)`，宽 w+1 | **两侧都**用 `bitsel(expr, pred width)` 符号扩展后按 w+1 位补码加减。注释明确：只扩 lhs 会让 rhs 零扩（错）。这不是普通 `+` 的上下文扩展。 |
| `/ %` | 126-144 | `binary(expr, "/" 或 "%", expr)`，有 `Div[Nat,SInt]` | 等宽结果，Verilog signed `/`、`%`：商向零截断，余数符号随被除数（IEEE 1364）；**但见下面 signedness 缺陷**。 |
| 位运算 | 178-187 | 位非/与/或/异或仍是 `unary/binary` | 逐位；位形与 signedness 无关。 |
| `neg` | 591-593 | `unary("-", expr)` | 二补码取负（w 位回绕）。 |
| `<<` `>>` | 200-205 | 已迁 typed（并发 shift 切片）：`<<`→`eSIntShl`，`>>`→`eSIntShr`；此前 `>>` 发 `>>>` | **`SInt >> nat` 是算术右移（`>>>`，高位补符号位）**；`<<` 是逻辑左移（低位补 0，截顶）。宽度保持 w。 |
| `\|<<` `\|>>` | 228-234 | 已迁 typed：`eSIntShlVar/eSIntShrVar`；此前 `\|>>` 也发 `>>>` | 与 `>>` **语义同类（都是算术）**，区别仅移位量是 UInt[s] 信号（hBits s 位向量）不是 Nat 常量。 |
| 比较 `< <= > >=` | 306-326 | **仍是 legacy `binary`**（SInt/SInt 与 SInt/Nat 两种） | 应有符号比较；当前依赖 Verilog 操作数都是 signed 才正确（见 P1-4）。 |
| `=== =/=` | 328-340 | 已迁 `tcoreCmp[hSInt width]` → `eEq/eNeq` | 按位相等；补码唯一表示，故位相等即值相等。 |
| 位选/切片 | 591-602 | `bitsel/partsel` legacy；`slice` 结果类型仍 `SInt[(hi-lo)+1]` | 还没有 typed 化；`partsel` 出来的 Slice 在 Verilog 里是 unsigned（潜在 signedness 问题）。 |
| `resize` | 620-621 | `SInt.mk(None, this.expr)` **纯重标，无节点** | 加宽完全依赖赋值上下文；对 `UInt→asSInt` 重标来的无符号 wire 会**零扩展**（a5-r1 P1-4 的例子 `b.asSInt.resize[9]`）。 |
| `asBits/asUInt` | 619-626 | 同 expr 直接换 wrapper | 纯重标、不改位形；kind 信息只在 Typort wrapper 上，Expr 丢 kind。 |
| `UInt.asSInt` / `Bits.asSInt` | 613-614 / 631-632 | 同上（同 expr 换 SInt wrapper） | 同样无节点：`let s = b.asSInt` 因 `isDeclaredSignal(createInWidth)=true` 是纯别名，无新 wire。 |
| `Bool.asBits/asUInt/asSInt` | 638-645 | 同 expr 换宽 1 wrapper | 需要 `eWord1` 才能进 typed。 |
| `abs` / `expand` | 651-658 | `mux(msb, -x, x)` → UInt；`expand = this.msb ## this` → SInt[w+1] | `expand` 就是符号扩展 1 位；`abs` 是 msb 选择 + 二补码 neg。 |
| `Cat` for SInt | 524-563 | legacy `binary("##")` | 未迁；typed 可用 `eSIntToBits` + `eConcat` (+ 回到 SInt)。 |

补码语义的归纳：`+`/`-` 的 bit 运算 = 无符号 `bitsAdd/bitsSub` 同一套 Boolean 涟漪（mod 2^w）；`neg` 是 `0 - x`；
`+^/-^` 是 w+1 位的补码 add/sub（**先两侧符号扩展**）；比较、`/`、`%`、算术右移是仅有的**依赖 kind** 的算子；
位运算/`~`/左移/`resize` 的 barrier 在“符号扩展”而不是 bit 运算本身。

**legacy 的 signedness 缺陷（决定打印和 cast 设计）**：IEEE 1364 说任一操作数 unsigned ⇒ 整式 unsigned。
`hdl-verilog.typort` 现在只为 `>>>` 的左操作数加 `$signed(...)`（line 65-79 的 `arithShiftLhsStr`，在 216/282/353 等使用）；
SInt 比较/除模直接 `binary`，`asSInt` 又只是别名 ⇒ `let s = b.asSInt; lt := s < 0` 会发成 `(b < 0)`，
b=8'hFF 时判成假（应为 -1<0）。同族还有 `b.asSInt.resize[9]` 的零扩。这是 a5-r1.md 的 P1-4，不是本轮引入的。
typed `hSInt` 索引**在语义层**彻底解决；**打印层**还要给新节点补 `$signed`，否则只是“索引对、文本错”。

### 1.2 `hdl-core`：`HVal hSInt` / `eSIntLit` / `hvalEq` / `coreOut` 的现状

- `HType` 有 `hSInt(w)`（hdl-core.typort:15-20）；`HVal` 有 `vSInt(w, bits: Vec[Boolean] w)`（84-89）。
  值的表示与 hBits/hUInt 相同：LSB-first `Vec[Boolean] w`；`hSInt` 只决定“怎么解释”。
- `eSIntLit(w, bits) : TExpr (hSInt w)` 已存在（45）；`cirEval` 的 `eSIntLit → vSInt(w,bits)`（400）。
  `toCoreSInt` 的 literal 分支是 `eSIntLit w (natToBits[w] v)`（1269 起）——Nat 值按位宽截成补码位形，
  **没有负数字面量节点**（`-k` 走 `neg`/减法；`natToBits` 截断即模 2^w）。
- `hvalEq` 对 `hSInt` 只做 `bitsEq xs ys`（386-390）：这是对的（补码唯一），但它不是数值比较/减法。
- `cirEval`（395-…）只给 `eSIntLit/eEq/eNeq/eMux` 等泛型构造子落值；没有 eSIntBin/Cmp/Resize。
- 声明路径：`coreRecordStmt` 里 `createSIntWidth/createSIntInWidth/createSIntOutWidth → CoreSig hSInt w`（1718-…；
  `createWidth/createInWidth/...` 是 `hBits w`，`createInOutWidth/createSIntInOutWidth` 仍 unsupported），
  `toCoreSInt/toCoreSIntOp` 的 whitelist 是 tcore box、`literal(v)`、4 个 `createSInt*Width` 叶（1269-1320）。
  `toCoreSIntOp` 不查宽度（1309-1318）——这是问题 B 的修复口径；`toCoreSInt` 用 `natDecEq` 检查宽度（仅赋值 lowering 用）。
- `toCoreSIntOp[w]` 的返回值是 `Option (TExpr (hSInt w))`；`coreBoxAt[hSInt w]` 用 `hTypeDecEq` + `castTExpr`，
  `HType` 的 hSInt 分支在 691 起，`htypeSIntWidth` 存在（可判宽度 eq）。`coreDefsTyped` 对 def 的 ty/sig ty 做 hTypeDecEq（hdl-core-sem.typort:88）。
- 输出 helper 现状：`coreOut[t] : Option (HVal t)`（hdl-core-sem 252）用 `hTypeDecEq d.ty t` + `castHVal`，但
  **只有** `coreOutBool/coreOutBits/coreOutBits8/coreOutUInt8`（263-292），**没有 `coreOutSInt`**——合同要新增。
- 结果：SInt 模块当前只有 wiring / mux / eEq-eNeq / eSIntLit 能过 `toCoreSInt` 进 lowered core；
  任何 SInt `+ - * & | ^ ~ < <= > >= neg resize` 还是 legacy binary ⇒ `toCore[sig.ty]` 得 None ⇒
  `coreRecordStmt` 置 `supported=false` ⇒ `lowerTopTree = None`。不会错证，只会在可验证子集外。
- 另一个既有缺口：UInt 声明是 raw `hBits w`，`hUInt w` 目前只被 `eUIntLit/vUInt/coreOutUInt8/toCoreUInt` 等“休眠”通道提及，
  并没有真正的 UInt kind。kind casts 若想造 hUInt 节点，就会与 hBits 的 UInt 信号不匹配（coreDefsTyped 拒绝）——所以本稿不这么干。

## 2. 推荐方案：`hSInt w` 索引的专属节点（不用 raw hBits 借算子）

### 2.1 为什么不“复用 raw `hBits` + kind cast”当算子本体

- `eUBin/eUCmp/eUNot/eResize` 都是 `TExpr (hBits w)`。SInt 的 `+ -`、位运算虽与无符号同 bit，但 **`<`、`/`、`%`、`>>`、`resize`**
  的语义依赖 signed 解释；靠 `eUCmp` 做不到，必须另加 `eSCmp` 等。与其让一半算子在 hBits、一半在 hSInt，
  不如让整个算子族消费、产出 `hSInt w`，类型索引就是 kind 的单一真相。
- “cast 到 hBits 再 eUBin”还要求 lowering 里反复插入 `eSIntToBits/eBitsToSInt`，证明要展开 cast；而且容易在
  cast 边上搞丢 kind（legacy 就是 `asSInt` 纯重标出的事故）。cast 应该是用户显式 `asSInt/asBits` 的语义，不是内部算子的常规路径。
- 通用 kind-indexed `eHTypeBin[t]` 需要把 HType 当 type-level index 做分派/motive，还要 equality proof 才能把 hBits 的算子搬过来，
  复杂度和证明负担都更大；本阶段不采用。
- **结论**：新增的 SInt 节点全部以 `hSInt w` 为索引或返回值；`hBits` 只作为 `asBits` 等显式 kind cast 的另一端。
  `HVal` 无需新增构造子（`vSInt` 已有）；`hvalEq` 的 hSInt=bitsEq 保持。

### 2.2 `TExpr` 新增构造子（建议签名）

```typort
// 与 UBinOp/UCmpOp 并列：
 enum SBinOp {
     sbAdd
     sbSub
     sbMul
     sbAnd
     sbOr
     sbXor
 }
 enum SCmpOp {
     scLt
     scLe
     scGt
     scGe
 }

// TExpr 内（名字与并发 shift 的 eSIntShl/eSIntShr 对齐；已有者不重复）：
 eSIntNot[w: Nat](a: TExpr (hSInt w)) -> TExpr (hSInt w)
 eSIntNeg[w: Nat](a: TExpr (hSInt w)) -> TExpr (hSInt w)
 eSIntBin[w: Nat](op: SBinOp, a: TExpr (hSInt w), b: TExpr (hSInt w)) -> TExpr (hSInt w)
 eSIntCmp[w: Nat](op: SCmpOp, a: TExpr (hSInt w), b: TExpr (hSInt w)) -> TExpr hBool
 eSIntResize[w: Nat](a: TExpr (hSInt w), w2: Nat) -> TExpr (hSInt w2)
 eSIntDiv[w: Nat](a: TExpr (hSInt w), b: TExpr (hSInt w)) -> TExpr (hSInt w)   // 第二梯队
 eSIntRem[w: Nat](a: TExpr (hSInt w), b: TExpr (hSInt w)) -> TExpr (hSInt w)   // 第二梯队
 eBitsToSInt[w: Nat](a: TExpr (hBits w)) -> TExpr (hSInt w)
 eSIntToBits[w: Nat](a: TExpr (hSInt w)) -> TExpr (hBits w)
```

命名说明：如果 lead 已按 `eSNot/eSCmp/eSResize` 定名，改成短名即可；**不要**和已有的 `eSIntShl/eSIntShr/...` 重名。
`eSIntResize` 的 `w2` 是显式构造字段（像 `eResize` 一样可取回），不是隐式索引；`eSIntResize[w]` 图案匹配时仍能取回 `w2`。

**为什么没有 `eSMul`**：`SInt[w] * Nat` 同宽 → `eSIntBin sbMul`；跨宽 `SInt[w1]*SInt[w2]` 的 w1+w2 位有符号积可以
降为 `eSIntBin sbMul (eSIntResize a (w1+w2)) (eSIntResize b (w1+w2))`（两侧先符号扩展，低位 w1+w2 的乘法 = 完整有符号积，
因为补码乘积恰好装得进 w1+w2 位）。所以不新增节点。`sbMul` 目前=ubMul 的 Nat 乘（见 §5.1），可以先不纳入双引擎 rfl 承诺。

### 2.3 语义函数（以下代码在探针里逐字通过 Reference + L13a）

`Cmp` 是内部三值序（原型名，避免与已有名字冲突）；`bitsCmp` 从 **高位的尾巴** 递归——这是不经过 `nat_lt` 的纯结构比较：

```typort
 enum Cmp {
     cLt
     cEq
     cGt
 }

 def bitCmp1(a: Boolean, b: Boolean): Cmp = match a {
     case false => match b {
         case false => cEq
         case true => cLt
     }
     case true => match b {
         case true => cEq
         case false => cGt
     }
 }

 def bitsCmp[w: Nat](x: Vec[Boolean] w, y: Vec[Boolean] w): Cmp = match x {
     case nil => match y {
         case nil => cEq
     }
     case cons(a, xs) => match y {
         case cons(b, ys) => match bitsCmp xs ys {
             case cEq => bitCmp1 a b
             case cLt => cLt
             case cGt => cGt
         }
     }
 }

 // 结构 msb（对 nil 返回 false，仅 w=0 退化）。不经过 pred w / bitsBitAt 的 Nat 索引。
 def bitsMsb[w: Nat](x: Vec[Boolean] w): Boolean = match x {
     case nil => false
     case cons(a, xs) => match xs {
         case nil => a
         case cons(_, _) => bitsMsb xs
     }
 }

 // 翻转符号位（补码符号-数值序的偏置）：有符号序 == 翻转后的无符号序。
 def flipMsb[w: Nat](x: Vec[Boolean] w): Vec[Boolean] w = match x {
     case nil => nil
     case cons(a, xs) => match xs {
         case nil => cons(a.not, nil)
         case cons(b, ys) => cons(a, flipMsb xs)
     }
 }

 def scmpCmp[w: Nat](x: Vec[Boolean] w, y: Vec[Boolean] w): Cmp =
     bitsCmp (flipMsb x) (flipMsb y)

 def scmpBool[w: Nat](op: SCmpOp, x: Vec[Boolean] w, y: Vec[Boolean] w): Boolean =
     match scmpCmp x y {
         case cLt => match op {
             case scLt => true
             case scLe => true
             case scGt => false
             case scGe => false
         }
         case cEq => match op {
             case scLt => false
             case scLe => true
             case scGt => false
             case scGe => true
         }
         case cGt => match op {
             case scLt => false
             case scLe => false
             case scGt => true
             case scGe => true
         }
     }
```

> 另：`scmpCmp` 可以直接把 `bitsCmp (flipMsb x) (flipMsb y)` 作为定义（探针 rfl：`probe_flip_definitional`）。

**符号扩展（`eSIntResize` 的语义）**：按目标宽度 `w2` 结构消费，`w2>w` 时在最后一个源位（MSB）后填 `w2-w` 个符号位，
`w2<=w` 时只取低 `w2` 位；完全不用 Nat 减法/比较：

```typort
 def signFill[n: Nat](b: Boolean): Vec[Boolean] n = match n {
     case zero => nil
     case succ(k) => cons(b, signFill[k] b)
 }

 def resizeSBits[w: Nat](x: Vec[Boolean] w, w2: Nat): Vec[Boolean] w2 =
     match w2 {
         case zero => nil
         case succ(k) => match x {
             case nil => signFill[succ k] false
             case cons(b, xs) => match xs {
                 case nil => cons(b, signFill[k] b)
                 case cons(_, _) => cons(b, resizeSBits xs k)
             }
         }
     }
```

（w=0 的 `x=nil` 分支是 total 化兜底，填 false；合法非空宽度不会走到。`resizeSBits` 的返回类型对 w2 依赖，
Typort 接受这个 indexed 递归；L13a 终止检查也过，因为递归的是结构子项 `xs` 与 `k`。）

**算术右移（已有 shift 切片）**：`shiftRightArithBits[w](x,n) = listToBits[w] (boolListAppend (boolListDrop n (bitsToList x)) (boolListReplicate n (bitsSignBit x)))`；
等价原型（探针）用结构 `bitsMsb` 和本地 `boolListRepeat`：

```typort
 def boolListRepeat(n: Nat, b: Boolean): List[Boolean] = match n {
     case zero => lnil
     case succ(k) => lcons(b, boolListRepeat k b)
 }
 def sarBits[w: Nat](x: Vec[Boolean] w, k: Nat): Vec[Boolean] w =
     listToBits[w] (boolListAppend (boolListDrop k (bitsToList x)) (boolListRepeat k (bitsMsb x)))
 def shlBits[w: Nat](x: Vec[Boolean] w, k: Nat): Vec[Boolean] w =
     listToBits[w] (boolListAppend (boolListRepeat k false) (bitsToList x))
```

- `k>=w` 时 drop 得 lnil，repeat 的 k 个符号位经 `listToBits[w]` 取前 w 位 → 全符号位，符合 Verilog `>>>`；`k=0` 原样；
  `shlBits` 的低 k 位补 0、截掉高位——`<<` 的位形与无符号同。
- 与并发 shift 切片的 `shiftRightArithBits` 对具体宽度等价（实测 4-bit truth table）；它用 `bitsSignBit x = bitsBitAt x (pred w)`，
  对 **中性 w** 会卡在 `pred w` 的 match 上；若将来要证符号宽度一般定理，建议换成上面的 `bitsMsb` 结构递归（本次未改 src）。

**同宽算术/位运算**：直接复用已有 Boolean 涟漪，不碰 Nat：

```typort
 def sbinBits[w: Nat](op: SBinOp, x: Vec[Boolean] w, y: Vec[Boolean] w): Vec[Boolean] w =
     match op {
         case sbAdd => bitsAdd x y
         case sbSub => bitsSub x y
         case sbMul => natToBits[w] ((bitsToNat x) * (bitsToNat y))   // 同 ubMul：A 未解，勿作双引擎 rfl 依据
         case sbAnd => bitsAnd x y
         case sbOr => bitsOr x y
         case sbXor => bitsXor x y
     }
 def snotBits[w: Nat](x: Vec[Boolean] w): Vec[Boolean] w = bitsNot x
 def snegBits[w: Nat](x: Vec[Boolean] w): Vec[Boolean] w = bitsSub (zeros[w]) x
```

**除法 / 余数（有符号）**：签名为 `sdivBits/sremBits[w](x,y): Vec[Boolean] w`。语义用「绝对值 + 无符号除法 + 商/余数符号」：
`|x|` 用 `bitsMsb x ? bitsSub zeros x : x`（对最小负数 `-2^(w-1)` 也正好是 w 位的 `2^(w-1)`，unsigned 可表示）；
商向零截断，`qSign = msb x xor msb y`，余数符号随被除数（Verilog/C `%` 语义）；`y=0` 用全 0 作 total fallback（见 §9）。
无符号除法 `udivmodBits` 用「逐次减 b」+ 结构 fuel（`pow2Nat w`，最多 2^w-1 次、每次 a−=b；纯 Boolean/Vec 运算）：

```typort
 def zeroVec[w: Nat]: Vec[Boolean] w = zeros[w]
 
 def oneBits[w: Nat]: Vec[Boolean] w = match w {
     case zero => nil
     case succ(k) => cons(true, zeroVec[k])
 }
 
 def bitsIsZero[w: Nat](x: Vec[Boolean] w): Boolean = match bitsCmp x (zeroVec[w]) {
     case cLt => false
     case cEq => true
     case cGt => false
 }
 
 // Repeated-subtraction unsigned division with a structural fuel parameter.
 // fuel = pow2Nat w is enough: a quotient cannot exceed 2^w - 1.
 def udivmodFuel[w: Nat](fuel: Nat, a: Vec[Boolean] w, b: Vec[Boolean] w, q: Vec[Boolean] w): Tuple2[Vec[Boolean] w, Vec[Boolean] w] =
     match fuel {
         case zero => (q, a)
         case succ(f) => match bitsCmp a b {
             case cLt => (q, a)
             case _ => udivmodFuel f (bitsSub a b) b (bitsAdd q (oneBits[w]))
         }
     }
 
 def udivmodBits[w: Nat](a: Vec[Boolean] w, b: Vec[Boolean] w): Tuple2[Vec[Boolean] w, Vec[Boolean] w] =
     udivmodFuel[w] (pow2Nat[w]) a b (zeroVec[w])
 
 def sabsBits[w: Nat](x: Vec[Boolean] w): Vec[Boolean] w =
     match bitsMsb x {
         case true => bitsSub (zeroVec[w]) x
         case false => x
     }
 
 // Truncate-toward-zero signed quotient (zero fallback for divisor 0).
 def sdivBits[w: Nat](x: Vec[Boolean] w, y: Vec[Boolean] w): Vec[Boolean] w =
     match bitsIsZero y {
         case true => zeroVec[w]
         case false =>
             let p = udivmodBits (sabsBits x) (sabsBits y);
             let q = p._1;
             let sx = bitsMsb x;
             let sy = bitsMsb y;
             match sx ^ sy {
                 case true => bitsSub (zeroVec[w]) q
                 case false => q
             }
     }
 
 // Remainder takes the sign of the dividend (Verilog/C `%`).
 def sremBits[w: Nat](x: Vec[Boolean] w, y: Vec[Boolean] w): Vec[Boolean] w =
     match bitsIsZero y {
         case true => zeroVec[w]
         case false =>
             let p = udivmodBits (sabsBits x) (sabsBits y);
             let r = p._2;
             match bitsMsb x {
                 case true => bitsSub (zeroVec[w]) r
                 case false => r
             }
     }
```

> 上面是 `target/agent-sint-divmod-probe.typort` 的原样定义（L13a 口径：`zeroVec[w]`、`(zeroVec[w])` 的括号要保留）。
> 探针共 12 条 rfl：四则正负组合 8 条（7/2=3, -7/2=-3, 7/-2=-3, -7/-2=3, -7%2=-1, 7%-2=1 等）、-8/-1=-8 回绕 2 条、除零 2 条。


**值层 wrapper（供 cirEval/coreEvalExpr）**：

```typort
 def sbinVal[w: Nat](op: SBinOp, a: HVal (hSInt w), b: HVal (hSInt w)): HVal (hSInt w) =
     match a {
         case vSInt(_, xa) => match b {
             case vSInt(_, xb) => vSInt(w, sbinBits op xa xb)
         }
     }
 def scmpVal[w: Nat](op: SCmpOp, a: HVal (hSInt w), b: HVal (hSInt w)): Boolean =
     match a {
         case vSInt(_, xa) => match b {
             case vSInt(_, xb) => scmpBool op xa xb
         }
     }
 def snotVal[w: Nat](a: HVal (hSInt w)): HVal (hSInt w) =
     match a {
         case vSInt(_, x) => vSInt(w, snotBits x)
     }
 def snegVal[w: Nat](a: HVal (hSInt w)): HVal (hSInt w) =
     match a {
         case vSInt(_, x) => vSInt(w, snegBits x)
     }
 def sresizeVal[w: Nat](a: HVal (hSInt w), w2: Nat): HVal (hSInt w2) =
     match a {
         case vSInt(_, x) => vSInt(w2, resizeSBits x w2)
     }
 // kind casts 是位恒等，只换 wrapper：
 def bitsToSIntVal[w: Nat](a: HVal (hBits w)): HVal (hSInt w) =
     match a {
         case vBits(_, x) => vSInt(w, x)
     }
 def sIntToBitsVal[w: Nat](a: HVal (hSInt w)): HVal (hBits w) =
     match a {
         case vSInt(_, x) => vBits(w, x)
     }
```

所有新节点都要在 `cirEval` 与 `coreEvalExpr` 各加一条完全相同语义的 arm（如：
`case eSIntBin(op, a, b) => sbinVal op (cirEval a env) (cirEval b env)`、
`case eSIntCmp(op,a,b) => vBool (scmpVal op ...)`、
`case eSIntResize(a,w2) => sresizeVal (cirEval a env) w2`、
`case eBitsToSInt(a) => bitsToSIntVal (cirEval a env)` 等）。

## 3. 其它必须同步的消费者（hdl-core / hdl-core-sem）

全仓 `case eMux` 共 5 处（hdl-core 4 处 + hdl-core-sem 1 处），新节点都要加 arm：

| 函数 | 位置（写作时） | 新 arm 要点 |
|---|---|---|
| `cirEval` | hdl-core.typort:395 | 调 §2.3 的 `sbinVal/scmpVal/snotVal/snegVal/sresizeVal/bitsToSIntVal/sIntToBitsVal/sdiv/srem`。 |
| `cirVL`（Verilog 文本） | 488 | 见下；**带 `$signed` 的打印义务**。 |
| `cirKey` | 543 | **把 op 与字面量 bits 纳入 key**（别复制现有 `UB(...)` 漏 op 的缺陷）。 |
| `cirReads` | 579 | eSIntBin/eSIntCmp/eSIntDiv/eSIntRem 都读 a,b；eSIntResize/eSIntNot/eSIntNeg/两 cast 读 a。 |
| `coreEvalExpr` | hdl-core-sem.typort:164 | 与 cirEval 同语义（用 coreEvalExpr 递归）。 |

还要：
- `hdl-core-sem.typort` 增加 `coreOutSInt[w]`（仿 `coreOutBits` 的 263-292）：
  `match coreOut[hSInt w] core env name { case None => zeros[w]; case Some(v) => match v { case vSInt(_, bits) => bits } }`；
  合同里可另加 `coreOutSInt8` 薄封装（或直接用 `coreOutSInt[8]`）。当前没有这个 helper，**这是证明 SInt 合同的前置**。
- `hdl-core.typort` 的 `toCoreSInt/toCoreSIntOp` 的 `tcore(box) → coreBoxAt[hSInt w]` 已能接新节点，不用改 whitelist。
  `coreRecordStmt` 的 `createSInt* → hSInt w` 已对，不用改。hTypeDecEq/`castHVal` 已对 hSInt 可用。
- 若增加 `scmpOpStr` 之类字符串表，可仿 `ucmpOpStr`（hdl-core:363）。

### 3.1 打印（必需，不是 nice-to-have）

legacy 的 SInt `<`/`/`/`%` 是 `(a < b)` 形态、只对两侧本来就是 signed 声明 wire 才正确；`asSInt` 重标/字面量/mux 都可能让文本 unsigned。
新节点的 `cirVL` 必须把 signedness 钉在文本里：

- `eSIntCmp(op,a,b)`：两侧都 `$signed(...)`，例如 `($signed(a) < $signed(b))`；`cirCondVL` 里也要把 eSIntCmp 列为可去最外层括号（仿 eUCmp）。
- `eSIntDiv/eSIntRem`：两侧都 `$signed(...)`；`eSIntNeg` 的 `-`/`eSIntNot` 的 `~` 位形与 signedness 无关。
- `eSIntResize(a,w2)`：**不能只 `cirVL a`**（legacy `resize` 的 no-op 就因此会给零扩展）。
  可打印 `$signed(cirVL a)`（赋给更宽 signed 目标的上下文会符号扩），或直接打印显式的 `{重复符号位, bits}`；
  不论哪种，都要在“signed 表达式自决定语境”之外测一条 `asSInt.resize[9]` 的反例回归。
- `eBitsToSInt(a)`：打印 `$signed(cirVL a)`（kind 重标在文本上的落点）；`eSIntToBits(a)` 只打印 `cirVL a`（回到 unsigned 语境）。
- `eSIntShl` 的 `<<` 可保持 `(a << n)`；`eSIntShr` 现有 shift 切片已打 `($signed(a) >>> n)`，正确。
- 这种带 `$signed` 的打印会让 SInt 比较/除模的 golden 文本改变（旧 `(a < b)` → `($signed(a) < $signed(b))`）；
  这是修复语义的代价，需同步对应 golden/期望（不要只改测试迁就旧错误输出）。
- `cirKey` 现缺 op/bits：建议下面 §6 一并修。新节点 key 必须包含 op 标签（`SC(scLt,...)`）、字面量位形（不是只宽度）、
  `eSIntResize` 的 w2 与 `eBitsToSInt/eSIntToBits` 的 distinct 标签。

## 4. `hdl-ops` 迁移优先级与 fallback

**统一 fallback 规则**：每个新 emitter 先 `toCoreSIntOp[w]` 转换操作数（**绝不 `natDecEq`**）；任一失败就原样返回 legacy Expr
（`binary(a, op, b)` / `unary(op, a)` / 原 `e`）。失败 ⇒ 模块 `supported=false` ⇒ `lowerTopTree=None`，不猜、不错证：
与 S3b/S3d 的“可转换才发 tcore，否则保留 legacy”完全同型。**保留 legacy 不是语义正确性承诺**，只是未在可验证子集内。

### 4.1 第一批（P0：风险低、语义定义已就绪）

| hdl-ops 位置 | 改法 | fallback |
|---|---|---|
| 44-47 `Add[SInt,SInt]`, 70-73 `Sub` | `tcoreSIntBin[width] a b sbAdd/sbSub "+"/"-"` | `binary(a, op, b)` |
| 178-187 SInt 位运算 not/and/or/xor | `tcoreSIntNot[width] a` / `tcoreSIntBin[...] ... sbAnd/sbOr/sbXor` | `unary("~",a)` / `binary(...)` |
| 591-593 `neg` | `tcoreSIntNeg[width] this.expr` | `unary("-", a)` |
| 306-326 `Compare[SInt]` 与 SInt/Nat 比较 | `tcoreSIntCmp[width] a b scLt/... legacyOp`；Nat 右操作数用 `literal(that)`（existing）经 `toCoreSIntOp` → eSIntLit | 原 `binary(a, op, b)`（legacy 形态） |
| 620-621 `resize` | `tcoreSIntResize[width, newWidth] this.expr` | 原 `this.expr` |
| 656-657 `expand` | `tcoreSIntResize[width, width+1] this.expr`（或先不做） | 原 `inner ##` 形态 |
| 104-108 `+^ -^` | 两侧 `eSIntResize … (width+1)` 再 `eSIntBin sbAdd/sbSub`（**两侧都符号扩**，不要只扩 lhs） | 原 `binary(concat..., "+", ...)` 结构 |
| 611-633 `asSInt/asBits/asUInt` 族 | `eBitsToSInt` / `eSIntToBits`，见 4.3 | 原 `this.expr` |
| 638-645 Bool.as* | `eWord1` + 可选 `eBitsToSInt`（Bool→SInt[1]） | 原 `this.expr` |
| 54-57 `SInt[w]*Nat` | `tcoreSIntBin[width] this.expr (literal(that)) sbMul "*"` | 原 `binary(... literal ...)` |
| 65-68 `SInt[w1]*SInt[w2]` | 两侧 `eSIntResize` 到 `w1+width2` + `eSIntBin sbMul` | 原 `binary(this.expr,"*",that.expr)` |

`sbMul` 的语义是 `natToBits[w] (bitsToNat x * bitsToNat y)`（与当前 `ubMul` 相同）——**仍受问题 A 限制**，不要拿它当
双引擎 rfl 证据；若没有时间改结构乘法，就先别把 `*` 的合同放进 gate（可以照常迁移，不宣称已验证）。

### 4.2 第二梯队（P2：语义复杂、需要更多证明）

- 126-144 `Div[SInt,SInt]`, `Div[Nat,SInt]`, `%`：eSIntDiv/eSIntRem；fallback 旧 legacy。需要先确认 golden/sim 对负数 `/ %` 的期望
  （截断向零、余数随被除数）与我们的 `sdivBits/sremBits` 的一致；除零 total fallback 是 **全 0**，与 Verilog 的 x/未定义**不同**（§9）。
- 591-602 SInt `msb/lsb/apply/slice`：可 `eSIntToBits` → 现有 eBitSel/eSlice → 若结果 SInt 再 eBitsToSInt。
  这是“符号性 slice?” 的既有语义（slice 保留 SInt 但 bitsel 是 Bool），需要定好 `slice` 的语义后再说；低优先。
- 524-563 SInt `Cat`：`eSIntToBits` + eConcat（+ 结果 SInt 的 eBitsToSInt）。跨 `Bool` 的 eWord1 已在。
- 651-658 `abs`：msb 条件 mux + neg → 结果 UInt（hBits）；用 `eSCmp(scLt,x,0)` 或 eBitSel(msb) 做条件，再 eSIntToBits 出结果。可后做。
- `andR/orR/xorR`（411-418）暂留 legacy；`UInt.asBool` 继续 legacy（宽度≠1 语义未定义，不新造 Bool 节点）。

### 4.3 emitter 形状与 kind cast 的具体 helper（可直接粘贴）

```typort
 def tcoreSIntBin[w: Nat](a: Expr, b: Expr, op: SBinOp, legacyOp: String): Expr =
     match toCoreSIntOp[w] a {
         case Some(x) => match toCoreSIntOp[w] b {
             case Some(y) => tcore(corePack[hSInt w] (eSIntBin(op, x, y)))
             case None => binary(a, legacyOp, b)
         }
         case None => binary(a, legacyOp, b)
     }

 def tcoreSIntCmp[w: Nat](a: Expr, b: Expr, op: SCmpOp, legacyOp: String): Expr =
     match toCoreSIntOp[w] a {
         case Some(x) => match toCoreSIntOp[w] b {
             case Some(y) => tcore(corePack[hBool] (eSIntCmp(op, x, y)))
             case None => binary(a, legacyOp, b)
         }
         case None => binary(a, legacyOp, b)
     }

 def tcoreSIntResize[w: Nat, w2: Nat](e: Expr): Expr =
     match toCoreSIntOp[w] e {
         case Some(x) => tcore(corePack[hSInt w2] (eSIntResize(x, w2)))
         case None => e
     }

 // UInt/Bits 的当前核心类型是 raw hBits w：asSInt 走 toCoreBitsOp（不是 toCoreSIntOp！）。
 def tcoreBitsToSInt[w: Nat](e: Expr): Expr =
     match toCoreBitsOp[w] e {
         case Some(x) => tcore(corePack[hSInt w] (eBitsToSInt x))
         case None => e
     }
 def tcoreSIntToBits[w: Nat](e: Expr): Expr =
     match toCoreSIntOp[w] e {
         case Some(x) => tcore(corePack[hBits w] (eSIntToBits x))
         case None => e
     }
```

- `UInt.asSInt` / `Bits.asSInt` → `tcoreBitsToSInt[width] this.expr`；`SInt.asBits` / `SInt.asUInt` → `tcoreSIntToBits[width] this.expr`
  （返回的 `TExpr (hBits w)` 在现模型下同时就是 UInt 的承载类型）。`UInt.asBits`、`Bits.asUInt` **不用造节点**（都是 hBits w，恒等）。
- Bool → bit vector：`Bool.asBits/asUInt` 用 `toCoreBool e` 成功则 `tcore(corePack[hBits 1] (eWord1 x))`；`Bool.asSInt` 再套 `eBitsToSInt`。
  `eWord1` 已有（`TExpr hBool → TExpr (hBits 1)`），不要另造。
- 注意 `toCoreSIntOp[w]` 的白名单**不包含 `createWidth` 叶**（createWidth 是 UInt/Bits 共用叶）。所以 `x.asSInt` 必须先 `toCoreBitsOp` 得到 hBits 的 `eVar`再 cast。
- 「let alias」副作用：`asSInt` 以前返回原 expr，`let s = b.asSInt` 因 `isDeclaredSignal(createWidth)=true` 是别名（无新 wire，且埋了 signedness 坑）；
  迁移后它变成 `tcore(...)`，`isDeclaredSignal(tcore)=false` ⇒ `LetNamed[SInt]` 会真的 `createSIntWidth` 建一条 signed wire 并 assign。
  **这会影响既有例子的产码形状/golden**（可能是更正确的 signed wire），要与 golden 更新一起检查。

### 4.4 参数化宽度（问题 B）与要加的回归

- 新 emitter **必须** 走 `toCoreSIntOp[width]`（与 S3b 的 `tcoreUBin` 一样），不能为“省事”用 `toCoreSInt/width` + `natDecEq`。
  对 `SInt[w]` 的类字段，宽度是 frozen/neutral 时 `natDecEq w w2` 会卡住，其 unifier match 被塞进 `Expr.tcore`，quote 时 dangling。
- 回归建议照 `tests/hdl_typed_core_tests.rs::parameterized_width_uint_ops_do_not_dangle` 加一个 SInt 版：

```typort
module paramSIntOps[w: Nat] {
    input a = SInt[w]
    input b = SInt[w]
    output y = SInt[w]
    output lt = Bool
    y := a + b
    lt := a < b
}
println(moduleTreeVL(paramSIntOps.create[8].tree))
```

  两引擎零 error、不 dangling，`create[8]` 后 `assign y = (a + b)` 保留；`lt` 的打印形状按 §3.1 的 `$signed` 决策断言。
- `eSIntResize` 的 `w2` 是节点内数据（同 `eResize`/`eSlice`）。参数化模块里的相对宽度（`w+1`、`w-1` 等）会沿用 §18.2 的已知坑：
  **不要把相对宽度 resize 标为已验证**；本设计不把它作为成功条件（只保证常量 w2 与 `w+1` 这种能算的）。
- 赋值 lowering 仍要保留带检查的 `toCore`（不要为了过 param 改成 toCoreSIntOp）：那会放开宽度错配。现有 UInt 的 param 回归说明这条路径能过。

## 5. 问题 A / B 与本设计的对应关系（检查单）

### 5.1 问题 A（Reference Nat prim vs L13a 递归 Nat 归一化）

- **不要**在 SInt 语义里用 `nat_add/nat_mul/nat_sub/nat_div/nat_rem/nat_lt` 或对 `bitsToNat` 做算术后 `natToBits`：
  这些在 Reference 被换成 primop（cxt.rs:1151-1166），L13a 保留递归 def（L13a cxt.rs:319-324），rfl 的归约形状会分叉。
- 本稿的 `bitsCmp`（尾巴递归）、`flipMsb`、`scmpBool`、`resizeSBits`、`sarBits` → 全链只走 Boolean/Vec/List match，
  **两引擎下相同的归约路径**；`sbinBits` 的 add/sub/and/or/xor 复用既有结构 `bitsAdd/bitsSub/bitsAnd...`。
- 仍带 Nat 的两处要如实标注：(a) `sbMul` 的 `natToBits ((bitsToNat x) * (bitsToNat y))` 就是现有 `ubMul` 的配方 — A 未解；
  (b) `sdiv/srem` 的 fuel 用 `pow2Nat w`（其 `double = n+n` 是 nat_add）— **具体宽度**（如 4）双引擎 rfl 通过，
  但符号宽度的归纳证明没给，不能声称“任意 w 两引擎都 rfl”。原型已用 4-bit 全具体真值表验证 div/rem。
- 推荐顺路改 `ucmpBits` 的 `nat_lt` 分支为 `bitsCmp`（`ucLt => match bitsCmp x y { case cLt => true; ... }`），
  让 UInt/SInt 共用同一结构序，把问题 A 从比较器彻底移走；这不在必需路径上，但改了更好证。
- 证明语句用表形式（`Eq ... (sbinBits[8] sbAdd a b) = rfl`）而不是展开 Nat 公式（照 §17.5 的实测口径）。
- 本次没有给出任意 w 的归纳定理（尝试过 flipMsb 对合/bitsCmp 自反，L13a 的归一化与 refl pattern 下没写通，已删除）；
  这是残余工作量，不阻塞“常量宽度合同由 rfl 判定”。

### 5.2 问题 B（参数化宽度的 `natDecEq` 卡住 → dangling）

- 所有新 typed emitter **只** 用 `toCoreSIntOp[w]`（它按 wrapper 宽度直接 `eVar`，不读叶子的 w2）；
  operator body 里不要做 `natDecEq width width2`。这是 §17.5 的已证路线，新节点完全同构。
- `eSIntResize` 的 `w2` 是显式构造参数（同 eResize），发射不检查宽度；如果 `w2` 来自相对 Nat 表达式，会复现 §18.2 的残余
  （中性 Nat 归一化不上），不要把它算进已验证。
- `toCoreSIntOp[w]` whitelist：`tcore box`（hSInt）、`literal(v)`、四个 `createSInt*Width`。它 **不** 认 `createWidth`（unsigned 叶）
  ⇒ 做 `UInt.asSInt` 必须 `toCoreBitsOp` 得到 hBits `eVar` 再 `eBitsToSInt`。
- 要加 SInt 版 param regression（§4.4）。赋值走 `toCore` 带检查，勿改成 unchecked。
- 注意 `hTypeDecEq (hSInt w) (hSInt w)`/`coreBoxAt[hSInt w]` 在路径上仍会经过 `natDecEq`（同 UInt 现状）；
  如果 SInt param 回归挂 dangle，按同一根因处理（不要用转成 toCoreSIntOp 来掩）；UInt 已过的路径说明现有实现可行。

## 6. 顺手发现的既有 bug（建议立刻另修）：`cirKey` 碰撞让 when 合并静默丢 eMux

**静态事实**（hdl-core.typort）：
- `cirKey`（543-576）对 `eBitsLit/eUIntLit/eSIntLit` 只编码宽度：`"BL:" + nat_to_dec(w)` 等（549-551）——**不含 bits**；
- `eUBin/eUCmp` 的 key 也不含 op（560-561）——`a+b` 与 `a-b` 同 key；
- `coreMuxBind`（830-835）在 `str_eq (cirKey b.value) (cirKey elseVal)` 时**直接返回 `b.value`，不生成 eMux**。

**可执行反例**（`target/agent-sint-litkey-probe.typort`，19 行 little module + env）：

```typort
module litMux {
    input sel = Bool
    output y = UInt[8]
    when sel { y := 0 } otherwise { y := 1 }
}
// litMux_lowers : Eq (isSomeCore litMuxBuilt) true = rfl   —— 通过，lower 得 Some
// sel=false 时应得 1；实际 coreOutBits[8] ... 得全 0，rfl 证明失败（两引擎都失败）。
```

即：两个不同字面量（同宽）在 when 合并时被 `cirKey` 视为“同一值”折掉 mux。该 bug 与 SInt 无关，
但**新 SInt 节点的 cirKey 不能复制这个简化**（eSIntCmp 必须带 op 标签；eSIntLit 必须带 bits 内容），
否则带 SInt 字面量/不同 SInt 运算的 when 会被错证。建议：给所有字面量加位形（结构式 bool-list key，别用会递归算 Nat 的），
给 UBin/UCmp/SInt op 都加 op 标签；加一条 `when sel { y:=0 } otherwise { y:=1 }` 的 rfl 回归。
（现有 `switchMux` 等例子没碰到：它们分支是变量 a/b，不是不同字面量。）

## 7. 合同证明草案（真实 module，待实现后放进 examples/hdl_module_proof.typort）

下面为草案（现有 helper 名字照抄 examples；`builtIsSome`/`builtOutBool` 已存在）。**尚未运行**（src 未实现新节点）。
`envSIntCmp`/`envSIntResize`/`envAsSInt8` 照 `envSIntAdd` 的形参形状写（`coreSInt4Val` 之类换宽度即可）；`coreOutSInt8` 是 §3 要新增的 helper。实现后应最先看到这些 rfl 绿灯。

```typort
module sintAdd8 {
    input a = SInt[8]
    input b = SInt[8]
    output y = SInt[8]
    y := a + b
}
def sintAdd8Built: Option[CombCore] = lowerTopTree(sintAdd8.create.tree)
def sintAdd8_lowers: Eq (builtIsSome sintAdd8Built) true = rfl

def coreSInt8Val[w: Nat](bits: Vec[Boolean] 8): Option[HVal (hSInt w)] =
    match natDecEq w 8 {
        case yes(h) => Some (castHVal[hSInt 8, hSInt w]
            (cong (x => hSInt x) (symm h)) (vSInt(8, bits)))
        case no(_) => None
    }

def envSIntAdd(a: Vec[Boolean] 8, b: Vec[Boolean] 8): (t: HType) -> String -> HVal t =
    t => name => match t {
        case hBool => zeroVal hBool
        case hBits(w) => zeroVal (hBits w)
        case hUInt(w) => zeroVal (hUInt w)
        case hSInt(w) => match str_eq(name, "a") {
            case true => match coreSInt8Val[w] a {
                case Some(v) => v
                case None => zeroVal (hSInt w)
            }
            case false => match str_eq(name, "b") {
                case true => match coreSInt8Val[w] b {
                    case Some(v) => v
                    case None => zeroVal (hSInt w)
                }
                case false => zeroVal (hSInt w)
            }
        }
    }

// 新增 helper（hdl-core-sem）：coreOutSInt8 = coreOut[hSInt 8] 的 Vec 投影（无值返 zeros[8]）。
def sintAdd8_ok(a: Vec[Boolean] 8, b: Vec[Boolean] 8):
    Eq (coreOutSInt8 sintAdd8Built (envSIntAdd a b) "y") (sbinBits[8] sbAdd a b) = rfl

module sintCmp4 {
    input a = SInt[4]
    input b = SInt[4]
    output lt = Bool
    lt := a < b
}
def sintCmp4_lowers: Eq (builtIsSome (lowerTopTree sintCmp4.create.tree)) true = rfl
// env 同 envSIntAdd 把 4-bit 以 vSInt 注入 hSInt w（其余 zeroVal）；
def sintCmp4_ok(a: Vec[Boolean] 4, b: Vec[Boolean] 4):
    Eq (builtOutBool sintCmp4Built (envSIntCmp a b) "lt") (scmpBool[4] scLt a b) = rfl

module sintResize8 {
    input a = SInt[4]
    output z = SInt[8]
    output t = SInt[3]
    z := a.resize[8]
    t := a.resize[3]
}
def sintResize8_lowers: Eq (builtIsSome (lowerTopTree sintResize8.create.tree)) true = rfl
def sintResize8_zext_ok(a: Vec[Boolean] 4):
    Eq (coreOutSInt8 sintResize8Built (envSIntResize a) "z") (resizeSBits a 8) = rfl
def sintResize8_trim_ok(a: Vec[Boolean] 4):
    Eq (coreOutSInt[3] sintResize8Built (envSIntResize a) "t") (resizeSBits a 3) = rfl

module asSInt8 {
    input b = UInt[8]
    output s = SInt[8]
    s := b.asSInt
}
def asSInt8_lowers: Eq (builtIsSome (lowerTopTree asSInt8.create.tree)) true = rfl
def asSInt8_ok(b: Vec[Boolean] 8):
    Eq (coreOutSInt8 asSInt8Built (envAsSInt8 b) "s") b = rfl
```

期望与解释（实现后核对）：
- add: lowering `y ↦ eSIntBin(sbAdd, eVar a, eVar b)` → `coreEvalExpr` ≡ `sbinBits sbAdd a b` 按定义相等。
- cmp4: `scmpBool[4] scLt a b` 是**表形式**，不展开成 Nat 公式；rfl 的归一化只展开定义，不需要把 a,b 全枚举。
- resize8: `resizeSBits a 8` / `resizeSBits a 3` 分别验符号扩展与截断（正是 legacy no-op 的两个错误面）。
- asSInt8: `eBitsToSInt` 是位恒等，RHS 可以就写 `b`；同时验证 `UInt→SInt` 不经 `hSInt` 的宽检查丢失。
- 如果要把 `a.asSInt.resize[9]` 的 bug 回归也钉住，可另加 8→9 的 module（`asSInt8` + resize）；它现在会走
  `eBitsToSInt`→`eSIntResize` 的 $signed 打印，应当给出正确的符号扩展。
- `builtOutBool` 用 hBool 投影；`coreOutSInt8` 需要新增（§3）。

## 8. 验证记录（本次实际运行，2026-12-20，共享工作树）

构造 `l13a` 探针（未改 Cargo 文件/源码，仅 target 构建产物）：

```powershell
cargo build --features l13a --bin l13a          # 1m35s, exit 0 -> target/debug/l13a.exe
.\target\debug\typort.exe check target/agent-sint-compare-probe.typort
.\target\debug\l13a.exe check target/agent-sint-compare-probe.typort --full-prelude --json
```

> 注意 `typort check` 即使有 ERROR 也 exit 0（CLI 文档）；所以判读看 stderr 里有没有 `error:`（或 JSON 的 verdict）。
> `l13a check --json` 的 `"verdict":"Ok"` 才是过；`--full-prelude` 是 HDL 必须的（35 文件）。

| 探针文件（target/，git 忽略） | 内容 | Reference | L13a full-prelude |
|---|---|---|---|
| `agent-sint-compare-probe.typort` | bitsCmp/flipMsb/scmpBool；12 条 rfl（-1<0、-8<-1、9/7/... 真值表，定义性等式） | 无 error | verdict Ok |
| `agent-sint-resize-shift-probe.typort` | signFill/resizeSBits/sarBits/shlBits；16 条 rfl（符号扩 4→8、截 8→4、-8>>>1=-4、-1>>>3=-1、7>>>1=3、移位≥w 全符号、左移） | 无 error | verdict Ok |
| `agent-sint-sbin-probe.typort` | sbinBits/snotBits/snegBits；11 条 rfl（7+1 回绕 -8、0-1=-1、-1+-1=-2、按位与/或/异或、~、neg min 回绕、sbAdd≡ubinBits ubAdd） | 无 error | verdict Ok |
| `agent-sint-divmod-probe.typort` | udivmodFuel→sdivBits/sremBits；12 条 rfl（7/2=3, -7/2=-3, 7/-2=-3, -7/-2=3 及四组 %；-8/-1=-8；除零→0） | 无 error | verdict Ok |
| `agent-sint-litkey-probe.typort` | §6 的**反例**（when sel→0/1） | 预期必挂：rfl can not unify（实际得 0，应 1） | 同挂 |

结论：所有**通过型**探针的语义定义与 rfl 定理在 Reference 和 L13a（full prelude）都过；
`litkey` 是确认既有 bug 的负探针，不计入通过集。未运行 `l13_twin_examples_gate`（按 lead 指示），未改 src/examples/tests。
另：把 §2.3 的 typort 代码块按原样拼起来（仅加 SBinOp/SCmpOp 枚举）写成 `target/agent-sint-doccheck.typort`，Reference 与 L13a full-prelude 也都编译通过（verdict Ok，无 rfl 断言）——文档中的语义函数是可编译的，不是伪码。

### 8.1 写 Typort 原型时踩到的引擎/语法坑（实现时省时间）

- **L13a 终止检查只认结构子项**：`flipMsb` 里写 `flipMsb (cons(b,ys))`（同一构造的再应用）Reference 能过，L13a 报
  `cannot prove termination of recursive call to flipMsb`；改成 match 绑定的 `xs`（`case cons(b,ys) => ... flipMsb xs`）后过。
- **方括号隐式调用的实参位置要加括号**：`match bitsCmp x zeroVec[w] {` 触发 `can not unify [x_: ... ] → ... == Cmp`；
  `match bitsCmp x (zeroVec[w]) {` 就过。`bitsSub zeros[w] x` 报 `icit mismatch Impl Expl`，写 `bitsSub (zeros[w]) x` 过。
  所以新写的 def 里凡 `zeros[w]` 不是实参末尾时都加括号（或先 `let z = ...`）。
- `^` 与方法调用混写要小心优先级：`match bitsMsb x ^ bitsMsb y {` 会被读成把 x 当 receiver；先 `let sx = bitsMsb x; let sy = bitsMsb y; match sx ^ sy {...}`。
- enum 的构造子每行一个（分号不行）；`match` arm 也是换行，只有一行的写法是文档缩略、不要原样粘。
- 原型不是唯一正确实现：只要满足“递归在结构子项上、Bracket 参数加括号”就行；`bitsCmp` 的 match 若少写 `case nil => match y {...}`（只写直接 cEq）在 L13a 下 unify 失败（Reference 过）——照探针的嵌套 match 写。

## 9. 残余限制 / 未决问题（诚实清单）

1. **本任务没有改 src**：所有新节点/helper 都是设计和原型；`sintAdd8_ok` 等合同是未执行的草案，不能当已验证。
2. **问题 A 未根治**：`sbMul` 仍是 nat 乘；div/srem 用 `pow2Nat w` 作 fuel 只在具体宽度验证过；没有任意 w 的归纳证明。
   若要求“任意宽度 rfl”，需先做结构乘法 / 换声明方式，工作量另计。
3. **除零语义**：`sdivBits/sremBits` 对除零返回全 0（total 定义）。Verilog 的 /0 是 x/未定义，二者不同；合同需带 y≠0 前提
   或在文档/语法层禁止。`-2^(w-1) / -1` 的位形回绕为 `-2^(w-1)`（我们的 4-bit rfl 已验证）；需要确认 Verilog/电路 golden 是否同意。
4. **除法/取余的符号规则要与 golden 对齐**：这里按 IEEE 1364 / C 的「商截断向零、余数随被除数」；
   现有 examples 没有负数除法的验证，移植前要先跟旧 codegen/仿真对拍。逐次减法只适合当语义表（规约很慢），
   8-bit 的 rfl 可能很贵；实际实现可保留它作为规范，另做 restoring 除法并证等价（不在本轮）。
5. **打印是另一个未完成面**：修改 $signed 的文本会改 golden；eSIntResize 若只打印操作数会重演 legacy 的错。
   需要实现时对拍例子（尤其 `asSInt`/`resize`/比较/除模），并按新形状更新 golden。
6. **`asSInt` 迁移会改 let 的结构**：由纯别名变成 tcore，`LetNamed` 会为 `let s = b.asSInt` 真建 signed wire；
   既有 golden/例子（a5-r1 的 b.asSInt 例子、04-compare、14a divMod）需重看。这可能是正确性的好事，但属于可观察变化。
7. **相对宽度**（`a.slice[w-1,0]`、`resize[w+1]` 之类）仍受 §18.2/问题 B 残余影响，见 §4.4；本轮只承诺常量 w2。
8. **hUInt 仍是休眠 kind**：本设计没有把 UInt 的 hBits 改成 hUInt；若以后做完整 kind 通道，需要把 eUBin 等也重索引，
   并给 `BitsToUInt/UIntToBits` 加 cast 节点。当前“hBits=UInt/Bits raw”不会掩盖 SInt 的 sign 语义（SInt 是 hSInt 索引）。
9. **cirKey bug（§6）是既有漏洞**：即使不做 SInt，也建议先修；否则 any when 中不同字面量/不同 op 的 branch 会错。
10. **`bitsSignBit`（shift 切片）用 `bitsBitAt x (pred w)`**：具体宽度对，但符号宽度下 pred w 卡住（归约不是引擎分歧，是中性 match 卡住）。
    若要证符号宽度的 shift/比较定理，建议改结构 `bitsMsb`（本稿原型）——本次不改 src。
11. **Nat 字面量转 SInt 是 `natToBits w` 截断**：`a < 300`（w=8）会被当成位形 44 的 SInt 比较；这是沿用现有 toCore 的 literal 语义，
    若 semantics 要求范围检查是 surface 的事（既有 UInt 也一样）。

## 10. 建议的“最小下一步”清单（给 lead）

1. 在 `TExpr` 加 `SBinOp/SCmpOp` 与 `eSIntNot/eSIntNeg/eSIntBin/eSIntCmp/eSIntResize`（先不加 Div/Rem与 cast 也可）；
   `hdl-core-sem` 加 `coreOutSInt[w]`；5 处 TExpr match 同步；`cirKey` 带 op/bits（顺带修 §6）。
2. 粘贴 §2.3 语义 helper（compare/resize/sbin；shift 已用现成的）；加值层 wrapper 与 cirEval/coreEvalExpr arms。
3. hdl-ops P0 迁移：`+ - & | ^ ~ neg`、4 个比较（含 Nat 形式）、`resize`、`+^ -^`；全部 toCoreSIntOp + legacy fallback。
4. 加 §7 的 sintAdd8 / sintCmp4 / sintResize8 三组例子 + 测试（至少确认 lowers rfl 与表形式 rfl 在两引擎过），
   以及 §4.4 的 paramSIntOps 回归。
5. P1：asSInt/asBits/asUInt、Bool.as*、expand、sbMul 与跨宽乘（`sbMul` 先别纳入 rfl 验证）。
6. P2：div/rem（先与 golden 对齐，并加 y≠0 前提/文档）、slice、Cat、abs。

### 未决（要 lead 拍板）

- 新节点命名用 `eSInt*` 长名（与并发 shift 的 eSIntShl/eSIntShr 对齐）还是短 `eS*`？本稿用 eSInt*。
- 打印：统一给 eSIntCmp/eSIntDiv/eSIntRem 的两侧 `$signed(...)`（最安全，golden 改），还是只要求“所有 hSInt 表达式打印 signed”的不变量？
- 是否现在就把 `ucmpBits` 的 nat_lt 换 bitsCmp、以及把 `sbMul` 换成结构乘法（影响面/工时）。
- 是否同一小修里修 `cirKey`（建议是；否则 SInt 字面量/算子 when 合同不可信）。