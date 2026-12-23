# HDL 类型化电路核心（typed core）设计草案

> 测试口径（2026-12-20 起）：所有 typed-core 回归与示例 gate **统一用 L13a 引擎**编译/运行；较早章节中的“两引擎 / Reference”只作历史对照记录。见 §22。
>
> 状态：设计草案；S1 原型（§10）、S2a Bool 组合切片（§13）、S2b 结构化 when / `boolMux`（§14）、S2c 泛型核心 / 真实 UInt[8] `mux2`（§15）、S3a typed equality / `switch`（§16）、S3b raw-bit UInt 算术/位运算/比较（§17）、S3c 位选/切片（§18）、S3d 拼接与无符号 resize（§19）、S3e typed 移位（§20）、S3-A 契约层（§21）、S3-B 层次核心数据/denotation/校验（§23）、S3-C/D 与 S4 的算子/参数化/组合切片（§25–§34）已落地。
> 范围：先定**组合逻辑最小核**：类型、表达式、模块、语义、surface 降级规则，以及两个手算样例（`mux2` / `fullAdder1`）。
> 结论来源：讨论定下的方向——保留 surface 宏与副作用 builder（它的职责是 elaboration 期的语法脱糖），
> 在它之后引入**纯的、一等的、带类型的电路核心 IR**，作为语义、证明、与（未来）Verilog 形式语义之间的唯一对象。
> 最终目标仍是形式化 Verilog 语义；本稿只把「核心到语义」这一段钉住，并说明它如何为 printer 保持性定理铺路。

---

## 0. 位置与纪律

```
友好表面语法（Verilog/SpinalHDL 风格：module / := / when / for / 命名）
   │  elaboration：宏脱糖、类型/宽度检查、名称管理（builder 在这里，允许副作用）
   ▼
类型化电路核心 IR（纯、一等、显式宽度、算子枚举、顺序无关）
   ├─ denotation ⟦·⟧ → 数学语义
   ├─ Satisfies / Verified 契约与证明
   └─ printer → Verilog 文本（以后证它保持语义）
```

三条纪律：

1. **副作用只属于构造，不属于被构造的电路。** surface 仍可写成命令式样子；有语义的对象是 builder 产出的核心项。
2. **每个节点自带类型与宽度，不依赖上下文。** 隐式宽度规则在降级时全部物化为显式节点（扩展、截断、拼接）。
3. **核心是唯一真相源。** 打印、语义、证明都读同一个 `CombCore`；不再让 `ModuleTree`/`Expr` 同时充当打印 IR 与“语义 IR”。

本稿不涉及：时序（reg/时钟/复位/CDC/mem）、层次实例与契约复合、Bundle/Vec 聚合、黑盒、`assert`。它们在第 8 节列为后续切片。

---

## 1. 为什么不能直接解释现在的 `Expr`/`ModuleTree`

做最小样例的过程中确认了四个具体障碍：

| # | 现状 | 影响 |
|---|---|---|
| 1 | `Expr.binary(lhs, op: String, rhs)` 无类型；宽度只存在于构造时的 `UInt[w]` 等包装类型里（`hdl-core.typort:194-328`） | 写不出类型正确的 `denot : Expr -> ...`：`+`、`<`、`!` 的意义都取决于操作数类型，节点本身没带 |
| 2 | 类型重标不产生节点：如 `UInt.resize[newWidth]` 仅返回同 `expr` 的新包装（`hdl-ops.typort:600-603`），零扩展 `+^` 是构造期拼的 `{1'b0,a}+b`（`:90-95`） | 「核心表达式宽度」与「节点结构」脱钩；语义与打印都得反推/依赖 Verilog 上下文 |
| 3 | `addWhenContext` 把整条 when 链折叠进每一条赋值的条件（`hdl-core.typort:614-628`、`:734-737`），链结构丢失：`otherwise` 只是折好的 `!sel` | 想把 `when sel { y:=a } otherwise { y:=b }` 降成 `mux(sel,a,b)` 并证明完备，就得先证 `sel ∨ ¬sel` 之类的布尔恒等式——不必要且脆弱。降级需要**结构化的控制流** |
| 4 | builder 靠全局可变状态展开，结果树是不透明运行值 | 固定宽度的语义可以做；「任意 w」的归纳证明需要生成器本身是纯的、按参数结构递归的（和 `vec_adder` 一样） |

---

## 2. 核心类型与值

### 2.1 类型标签 `HType`

核心只保留标量位向量类型（Bundle/Stream 作为 surface 聚合，降级前展平成命名端口/信号）：

```typort
enum HType {
    hBool
    hBits(w: Nat)
    hUInt(w: Nat)
    hSInt(w: Nat)
}
```

宽度的 `Nat` 与 surface 的 `UInt[w]` 参数一致：可以是具体数，也可以是证明里的变量 `w`（用于参数化定理）。

### 2.2 值域：统一用 LSB-first 的 `Vec[Boolean] w`

```
Val[hBool]       = Boolean
Val[hUInt w]     = Val[hSInt w] = Val[hBits w] = Vec[Boolean] w   -- 下标 0 = LSB
```

取 LSB-first 是刻意与现有 `adder_proof.typort` 的 `Vec[Boolean] n`（`to_nat`、`pow2`、逐列引理）对齐，
直接复用那套证明。`UInt`/`SInt` 的区别只体现在算术/比较算子的解释上，不在表示上：
`to_nat` 解码无符号值；`SInt` 用补码解码（最高位权重为负）。

约定写进文档并在核心层只维护一处：位向量 `v` 的 `v[0]` 是最低位；`eExtract(e, hi, lo)` 取 `e` 的第 `lo..hi` 位；
`eConcat(hi, lo)`（surface 的 `hi ## lo`）的结果是 LSB-first 的 `lo` 位后接 `hi` 位（即 Verilog `{hi, lo}` 的位序）。

### 2.3 类型化表达式 `TExpr(t: HType)`

目标形态是索引归纳族（GADT）——构造子的结果索引固定其结果类型；Typort 已有索引归纳族（`Vec[T](len)` 等），
但按下标枚举值索引的具体编码（S1 要验证）可能需退化为按种类分层的结构 + 带标签的存在包装。
下面只固定**节点集合与类型规则**，不绑定实现语法：

```typort
-- 示意：每个构造子末尾是它的结果类型索引
enum TExpr(t: HType) {
    eBool(b: Boolean)                                              -- hBool 常量
    eLit(w: Nat, bits: Vec[Boolean] w)                             -- 定宽常量（hBits/hUInt/hSInt w）
    eVar(id: SigId)                                                -- 读信号，类型取 id 的声明类型

    -- Bool 逻辑
    eNot(a: TExpr(hBool))
    eAnd/eOr/eXor(a: TExpr(hBool), b: TExpr(hBool))

    -- 位向量运算（同宽，t ∈ {hBits w, hUInt w, hSInt w}）
    eBitNot(a: TExpr(t))
    eBitAnd/eBitOr/eBitXor(a: TExpr(t), b: TExpr(t))

    -- 结构：位选 / 切片 / 拼接 / 显式宽度转换
    eExtract(e: TExpr(t), lo: Nat, hi: Nat)          -- 结果类型显式：Bits(k) 或同 kind（规则见 §3 表）
    eConcat(hi: TExpr(t1), lo: TExpr(t2))            -- 结果宽 = w1 + w2
    eZext / eSext(e) / eTrunc(e)                     -- 显式位宽转换，结果宽写在节点

    -- 多路选择（条件 Bool，两个分支同类型）
    eMux(c: TExpr(hBool), a: TExpr(t), b: TExpr(t))

    -- 数值原子的首批规划（M1 先不实现，语义表先定）
    eAdd/eSub/eMul(...)  eEq/eNeq/eLt/eLe/...
}
```

要点：

- **常量必带宽度**；核心不存在无宽字面量。surface 的 Nat 字面量在 `Into[UInt[w]]` 时定宽并物化为 `eLit(w, …)`
  （值按位宽截取，语义总是明确的；是否报溢出是 surface 检查的事，不进入核心语义）。
- **运算的结果宽度是节点的一部分**，不由目标表达式或 Verilog 上下文决定。
- **宽度改变必走显式节点**：`+^` 降为 `eAdd(w+1, eZext(eLit(0)…a), eZext(…b))`；`resize` 按方向降为 `eZext/eSext/eTrunc`。
- **M1 最小算子集**：`eBool · eLit · eVar · eNot · eAnd · eOr · eXor · eMux · eExtract · eConcat`。
  `eBitXor/eBitAnd/eBitOr` 等位运算以及 `eAdd` 等数值原子按同一规则加表；加法器最小样例只用到上面的集合。

---

## 3. 算子语义表（会与 printer 逐条对拍）

`eval(t, e, env)` 对表达式结构递归；每个原子的语义在核心层定义一次，是**唯一的规范**。
下表记位向量为 LSB-first 的 `Vec[Boolean] w`；`b2n`、`n2b(w, ·)` 为 `Boolean/Vec` 与 `Nat` 的编解码，
`to_nat` 即现有 `adder_proof.typort:59-63` 的定义：`to_nat(cons(b, rest)) = 2*to_nat(rest) + bool_to_nat(b)`。

| 节点 | 语义（在 `env` 下） |
|---|---|
| `eBool(b)` | `b` |
| `eLit(w, bits)` | `bits`（按目标 `HType` 解释；`hUInt`/`hSInt` 只是重新解读同样的位） |
| `eVar(id)` | `env(id)` |
| `eNot(a)` | `¬a` |
| `eAnd/eOr/eXor` | 对应布尔函数 |
| `eBitNot(a)` | 逐位取反 |
| `eBitAnd/eBitOr/eBitXor` | 逐位运算 |
| `eMux(c,a,b)` | `c = true` 取 `a`，否则取 `b` |
| `eExtract(e, lo, hi)` | 取 `e[lo..hi]`（长度 `hi-lo+1`）；结果 kind 按 surface `slice` 规则（UInt→hUInt、SInt→hSInt、Bits→hBits；位选 `apply[i]`→hBool） |
| `eConcat(hi,lo)` | LSB-first：`lo` 的位在前，`hi` 的位在后 |
| `eZext(w→w')` / `eSext(w→w')` / `eTrunc(w→w')` | 零扩展 / 符号位补全 / 取低 `w'` 位 |
| `eAdd(w)`（UInt） | `n2b(w, (to_nat(a) + to_nat(b)) mod 2^w)`，结果宽 `w`（回绕是语义的一部分） |
| `eSub/eMul/…` | 同理按模 `2^w`/对应积宽度规则定义 |
| `eEq/eNeq/eLt/…` | 按操作数 kind 的 `to_nat`/补码值比较；结果 `hBool` |

**注意**：数学加法在 spec 里是 `Nat` 的 `+`，硬件 `add[w]` 是 mod `2^w`。这是 `+` 与 `+^` 的分界，两者在证明里绝不能混用。

---

## 4. 组合模块核心 `CombCore`

```typort
enum SigDir { dIn; dOut; dInternal }

struct CoreSig {
    id: SigId            -- 唯一编号（Nat）；语义身份，名字只是元数据
    name: String         -- 打印/诊断用
    ty: HType
    dir: SigDir
}

struct Def {
    target: SigId
    rhs: TExpr(ty(target))
}

struct CombCore {
    name: String              -- 打印用
    sigs: Vec[CoreSig]        -- id 与 Vec 下标一致（或提供查表）
    defs: Vec[Def]
}
```

良构条件（降级/构造时检查，不满足就出诊断、**不产生可被证明的核**）：

1. 每个非输入信号（内部线、输出）**恰好**有一条 `def`；输入信号没有 `def`。
2. 所有 `eVar(id)` 指向已声明信号；有 `def` 的依赖图无环（DAG）。
3. 输出信号存在且被定义；没有 reg、没有多驱动。

语义与语句书写顺序、源码顺序无关：

```
Env = (id: SigId) -> Val[ty(id)]

denot(M) : (∀ 输入端口 p, Val[ty(p)]) -> (∀ 输出端口 q, Val[ty(q)])
```

定义：把输入值放进 `env`，按任一拓扑序求值 `defs`（DAG 保证结果唯一），读出输出。
每个函数只依赖 DAG；这是纯 Typort 可定义的函数，也是内核以后要检查的命题的语义基础。

---

## 5. Surface → 核心的降级规则（组合子集）

| surface | 核心 | 备注 |
|---|---|---|
| `input x = T[w]` / `output y = T[w]` | `CoreSig{id, name, ty, dIn/dOut}` | 分配唯一 id |
| `let x = T[w]`（硬件声明） | 内部 `CoreSig` | — |
| `let z = e`（表达式绑定） | 物化为内部 wire `z`，`def z = ⟦e⟧` | 保留名字便于打印；语义上透明，后续可内联 |
| `y := e`（y 为线/输出） | `def y = ⟦e⟧` | 同一目标多条驱动在良构检查报错 |
| `x := e`（x 为 reg） | —（不在本子集） | 时序切片再定义 |
| `a + b`（UInt/UInt，结果 UInt[w]） | `eAdd(w,a,b)` | 回绕语义在算子内 |
| `a +^ b`（UInt） | `eAdd(w+1, eZext(w→w+1,a), eZext(w→w+1,b))` | SInt 版两边 `eSext` |
| `a ## b` | `eConcat(a,b)` | a 为高位 |
| `a[i]` / `a.slice[hi,lo]` | `eExtract(a,i,i)` / `eExtract(a,lo,hi)` | |
| `c.mux(a,b)` / 三目 | `eMux(⟦c⟧, ⟦a⟧, ⟦b⟧)` | 条件必须是 `hBool` |
| `resize[newWidth]` | `eZext`/`eSext`/`eTrunc` | 按源/目标的 kind 与宽窄；不再是类型重标 |
| `when c { A } elsewhen c2 { B } otherwise { C }` | 对每个被赋值目标构造 `eMux(c, ⟦A⟧, eMux(c2, ⟦B⟧, ⟦C⟧))` | **需要链结构**，见下 |
| `switch sel { is v { A } … default { D } }` | 降为嵌套 `eMux(eEq(sel,v), ⟦A⟧, …)` | 后续切片 |
| `for i in lo until hi { B }` | elaboration 期展开，每轮独立 id 与名字后缀 | 核心无循环 |
| `<>`、Bundle 字段赋值 | 先按字段展平成逐字段赋值再降级 | 后续切片 |
| `assert(...)` | 不属于核心语义 | 仿真/断言事务 |

### 5.1 `when` 的关键结论：保留链结构，别折进每条赋值

现状：`when c { x := a } otherwise { x := b }` 在记录时已变成两条独立语句，条件分别是 `sel` 和 `!sel`
（`whenBegin`/`whenOtherwiseBegin`/`wrapDefaults` + `addWhenContext`，`hdl-core.typort:538-628`）。
降级若从这种折叠后的条件出发，要证明 `mux` 链覆盖所有情况就不得不做布尔完备性推理。

因此二选一（倾向前者）：

1. **构造期直接产核心项**：`when` 宏保留为结构化语句节点（或在发射 core 表达式时直接生成 `eMux`），条件按源码写的 `c`、`c2`、… 使用，`otherwise` 是显式 else 默认支，而不是 `!c`。
2. 保留现有扁平记录，但在旁边记录链结构（branch id / 分支嵌套树），降级时重建。

同时定下完备性规则：目标在全部路径上都有定义（有显式默认、或外层已有无条件赋值、或 when/otherwise 完整）才允许进入核心；
否则是锁存器（surface 自检的 HDL032 域），拒绝并给诊断。嵌套 when 按「外层条件 ∧ 内层链」组合，逐目标合并成单个 mux 表达式。

---

## 6. 手算样例

### 6.1 `mux2`：when/otherwise → eMux

```typort
module mux2 {
    input a = UInt[8]
    input b = UInt[8]
    input sel = Bool
    output y = UInt[8]
    when sel { y := a } otherwise { y := b }
}
```

核心（id 任意，仅示范）：

```
sigs: a#0 hUInt 8 dIn; b#1 hUInt 8 dIn; sel#2 hBool dIn; y#3 hUInt 8 dOut
defs: y#3 = eMux(eVar sel#2, eVar a#0, eVar b#1)
```

语义：`⟦mux2⟧(a,b,sel) = if sel then a else b`（位向量层面逐位相等）。
spec：`MuxSpec(sel,a,b,y) := Eq y (if sel then a else b)`；证明就是展开 `denot` 后 `rfl`。

若沿用现有折叠条件，你会看到 `y := a`（guard `sel`）与 `y := b`（guard `!sel`），还得额外证明 guard 完备互斥才敢说无锁存——这正是 §5.1 的动机。

### 6.2 `fullAdder1`：门级结构 → 接入 `full_adder_ok`

按 `adder_proof.typort:52-53` 的同一个公式写 surface：

```typort
module fullAdder1 {
    input a = Bool
    input b = Bool
    input cin = Bool
    output sum = Bool
    output cout = Bool
    let axb = a ^ b
    sum := axb ^ cin
    cout := (a && b) || (a && cin) || (b && cin)
}
```

核心：

```
sigs: a#0 hBool dIn; b#1 hBool dIn; cin#2 hBool dIn;
      sum#3 hBool dOut; cout#4 hBool dOut; axb#5 hBool dInternal
defs:
  axb#5 = eXor(eVar a#0, eVar b#1)
  sum#3 = eXor(eVar axb#5, eVar cin#2)
  cout#4 = eOr(eOr(eAnd(eVar a#0, eVar b#1), eAnd(eVar a#0, eVar cin#2)),
               eAnd(eVar b#1, eVar cin#2))
```

展开 `denot`（`eXor` 对布尔是异或、`eOr/eAnd` 是或与）恰好得到 `full_adder(cin, a, b)` 的公式。
于是可以直接引用已有引理，得到模块的算术契约：

```
fullAdder1_spec(a,b,cin,s,co) := Eq (bool_to_nat(s) + 2*bool_to_nat(co))
                                   (bool_to_nat(a) + bool_to_nat(b) + bool_to_nat(cin))

fullAdder1_ok : Satisfies(fullAdder1, fullAdder1_spec)
  证明：展开 denot 与 full_adder 定义后，即 full_adder_ok(cin, a, b)（8 种输入分支）。
```

这一步的意义：`Satisfies` 是普通 Typort 命题，证明是普通 Typort 项，内核照常检查；
`vec_step`/`column_step` 那套逐列引理（`adder_proof.typort:138-198`）原样成为物理层证明的底座。
若模块用别的等价公式写 `cout`（如 `(a^b)&cin | a&b`），需要先证一条逻辑等价引理——契约是外延的，不依赖语法同形。

### 6.3 小练习暴露的四件事

1. 布尔样例里节点类型已经够用；到字级必须把宽度与转换显式化（`resize` 现状是重标不是节点）。
2. `when` 记录必须保留链结构（§5.1），否则降级被迫做布尔推理。
3. `let` 名字只是打印/诊断；核心用 id，DAG 语义与名字无关。`axb` 既可以是 wire 也可以内联，证明等价。
4. 现有 `Expr` 可以直接退休为打印细节；不要试图给它补一个 `denot`——缺的信息（类型、宽度、链结构）在构造当时有，事后恢复是做不干净的。

---

## 7. 契约层与打印边界

### 7.1 `Satisfies` / `Verified`

```
Spec = (输入值) -> (输出值) -> Type 0        -- 关系式规格；函数式规格是它的特例
Satisfies(M, S) := ∀ 输入值, S 输入值 (denot M 输入值)

-- 打包：只暴露证明过的规格
struct Verified[Spec] { core: CombCore; proof: Satisfies(core, Spec) }
```

- 组合逻辑的一层复合（后续切片）：父模块实例化已证子模块时，用子模块的 `Spec` 替换该实例的输出表达式；
  组合函数就是函数复合，无需重证子模块。层次实例进入核心后（`Inst`/`eInstOut`）再落这条规则。
- 参数化（后续）：`∀ w` 的定理要求生成器是**纯的、按 w 结构递归的**核心构造函数（例如按位切片 `fold` 返回 `CombCore`），
  这样归纳与现有 `vec_adder_correct` 同形；不要试图对带全局状态的 builder 做符号 w 的归纳。
- 时序（后续）：规格换成状态不变量/轨迹关系（延迟、复位、协议），`Satisfies` 的形状会扩展，但 `Verified` 的打包与组合规则保持同一角色。

### 7.2 到 Verilog：信任边界与后续定理

- 内核现在证明的是关于 `denot`（核心语义）的命题。`print : CombCore -> Verilog文本` 还是 Typort 函数、尚未被证明。
- 为了让以后 `⟦print(M)⟧_V = ⟦M⟧` 可做：
  - 每个核心算子打印成**自决定宽度**的固定 Verilog 形态（宽度写在核心节点上，不依赖 Verilog 的上下文定宽）；
  - printer 按构造子逐条小规则实现，语义表（§3）与每条打印规则一一对应；任何不一致是一方的 bug；
  - 先只对 printer 实际发射的 Verilog 子集形式化语义，不必一开始覆盖整个 IEEE 1364/1800。
- 在证明完成前，printer 是明确的信任基；Verilator/iverilog 差分仿真用于验证信任基，不冒充证明。

---

## 8. 后续切片（本稿之后）

| 切片 | 内容 | 验收 |
|---|---|---|
| S1 | 在 Typort 里试编码 `HType`/`TExpr`/`CombCore`/`eval`/`denot`（最小算子集） | `mux2`、`fullAdder1` 的核心项手写成字面量，`rfl` 证出行为等式；确认索引编码可行 |
| S2 | builder 改为发射类型化核心项，或增加结构化 when 记录 + 降级 pass；良构检查与诊断；printer 吃核心 | 现有 HDL 样例产码语义不回退（与旧 `moduleTreeVL` 输出对拍） |
| S3 | `Satisfies`/`Verified`；`fullAdder1_ok` 接 `full_adder_ok`；`mux2` 证明 | 两个证明过内核 |
| S4 | 数值原子 + 显式转换规则；层次实例核心与组合规则；参数化纯构造子；字级加法器 | 行波进位加法器模块的 `∀n` 正确性定理（复用 `adder_proof` 的引理） |
| S5 | 时序核心：单时钟 `reg`/`when`/次态方程、状态不变量；`switch`/enum、Bundle/Vec 展平 | 先做一个寄存器模块的不变量证明 |
| 更远 | 形式化所发射 Verilog 子集的语义 + printer 保持性定理；surface 脱糖/宏的正确性（作为受信任 elaboration 的独立目标） | — |

---

## 9. 待定/风险

1. **编码风险（S1 先验证）**：`TExpr` 按 `HType` 值索引的 GADT 在 Typort 的语法/内核上是否好写、`eval` 是否能按索引让内核接受。退路：按 kind 分层表达式 + 带标签的存在包装，或核心索引用更简单的 `(kind, width)` 两个 Nat 参数。
2. **聚合与引用**：`Vec[UInt]`/Bundle/Stream 作为端口时在核心如何展平与命名（M2+）。黑盒/`instanceWithPorts` 永远不进入可证核，除非以后给出契约语义。
3. **时序语义形状**：单步 `step` + 不变量，还是轨迹关系；延迟/复位/协议如何进入 `Spec`。本稿只留位，不承诺。
4. **旧 `Expr`/`ModuleTree` 的去留**：建议 builder 直接产核心项、printer 读核心；`ModuleTree` 与字符串 `Expr` 退成过渡期兼容视图或删除，避免双 IR 漂移。S2 定案。
5. **数值原子 vs bit-blast**：核心保留字级数值原子（`eAdd` 等）并在语义表定义清楚，不把它们的证明展开成门级；门级实现想证等价时按具体结构用逐列引理。两条路都可用，不让核心强制 bit-blast。
6. **优先级**：先 S1-S3（组合核心 + 契约 + 复用 full_adder 证明）打穿一条端到端的最小链，再扩宽度/层次/时序；中途不碰时序语义的泛化。

---

## 附：本稿引用的现状位置

- `Expr` 枚举：`src/prelude/hdl/hdl-core.typort:194-328`
- `ModuleTree`/`ModuleDef`：`src/prelude/hdl/hdl-core.typort:404-451`
- when 折叠：`src/prelude/hdl/hdl-core.typort:509-628`、`:734-737`
- 硬件类型包装：`src/prelude/hdl/hdl-types.typort:60-212`
- 宽度重标与 `+^`：`src/prelude/hdl/hdl-ops.typort:80-108`、`:560-660`
- 现有加法器证明：`examples/adder_proof.typort:43-304`
- HDL 规范与自检：`docs/hdl-language-spec.md`、`docs/hdl-selfcheck-design.md`

---

## 10. S1 结果（2026-12-20，原型已落地）

落点：`examples/hdl_typed_core.typort`（原型）、`tests/hdl_typed_core_tests.rs`（回归，两测通过）。
`cargo test --test hdl_typed_core_tests` 验证 L13a `run_with_full_prelude` 的输出与两引擎零 error；
`target/debug/typort.exe check`（参考版）同样接受该文件。

已验证（内核检查通过）：

- `enum TExpr(t: HType)` 用**值级** `HType`（含 Nat 宽度）索引的 GADT 可写；`enum HVal(t: HType)` 同理。
- `eval[t: HType](e: TExpr t, env: (t: HType) -> Nat -> HVal t): HVal t` 全类型检查：GADT 细化让每个 arm 无需 fallback
  （`eNot` 里 `eval a env` 直接是 `HVal hBool`；`eMux` 对任意 t 返回 `HVal t`）。
- 依赖字段 struct `CoreDef { target: Nat; ty: HType; rhs: TExpr ty }` 可定义（`CombCore` 数据形状可用）；
  S1 只构造了数据，通用 `denot(CombCore)` 的 DAG 求值还没写（见下）。
- 机器检查的定理（都是普通 Typort 项）：
  - `muxBool_ok : ∀ a b sel, Eq (muxBool a b sel) (if_then_else sel a b)`
  - `mux2UInt8_ok : ∀ sel a b : Vec[Boolean] 8, Eq (mux2UInt8 sel a b) (if_then_else sel a b)`
  - `fullAdder1_ok : FullAdder1Spec(...)`，8 个输入分支 `rfl`；`FullAdder1Spec` 与 `adder_proof.typort` 的 `full_adder_ok` 同形。
- 原型算子集：`eBool` · `e{Bits,UInt,SInt}Lit` · `eVar` · `eNot/eAnd/eOr/eXor`(Bool) · `eMux`。
  `eExtract/eConcat/eZext/eAdd` 等尚未进 S1 原型（S2/S4）。

S1 暴露的两个实现问题（S2 前要解决）：

1. **异质环境查找**。`env` 现在是类型索引函数 `(t: HType) -> Nat -> HVal t`。给样例手写 env 时 `hBool` 容易注入符号值；
   但要在任意 `t = hUInt w` 返回 `Vec[Boolean] 8` 的数据，需要 `w ≡ 8` 的等式/transport（或把上下文编码成类型化 de Bruijn 表）。
   原型绕开了它：UInt8 mux 的数据用 `eUIntLit(8, a)` 携带符号 `Vec[Boolean] 8`，`env` 只在 Bool 上注入变量。
   **S2 需给 `HType` 做可判定等式 + `subst`/transport，或换结构化 typed environment**，否则写不出通用 `envFromInputs`。
2. **L13a 解析器 quirk**：`fullAdder1_ok` 的返回类型若跨行写成 `Eq (...) (...)` 两组括号（第二行以 `(` 开头接 `=`），
   L13a 报 `leftover token def`；拆成命名规格 `FullAdder1Spec` 后两引擎均过。与语义无关，长命题建议命名。

其余对齐：`CombCore` 的样例 `defs` 只引用输入（`axb` 内联）；通用 DAG 求值留 S2。

---

## 11. `when` 改造：可行性结论（2026-12-20 调查）

**结论：不能当独立小补丁安全做掉；应与「builder 发射 typed core」同一切片（S2）完成。** 依据：

- 折叠后的条件（`addWhenContext`，`hdl-core.typort:614-628/734-737`）被多处消费：
  hdl-verilog 的独立 if / else-if 渲染（`:225-241`、`:357-373` 等）、hdl-check 的 `exprKey`/`scanStmt`/`scanExpr`
  （`:349-352`、`:483-489`、`:573-579`）、hdl-check-graph 的驱动/锁存/环分析（多处 `case when`）、以及 hdl-fsm 等库。
- 现有扁平记录里，`otherwise` 与用户写的 `when !sel` 同形（都是 `!sel`），独立 when 与同一链的分支也同形；
  只凭记录无法可靠还原链结构，需要改记录形状或在构造期直接产 core。
- 直接调 `whenBegin`/`whenEnd` 的库（hdl-utils、stream、fsm、crossclock、bus-proto、verilog-compat）不少；
  只改宏不改它们会留下两套行为。

建议做法（并入 S2）：

1. `when`/`switch`/`whenIsActive` 等控制流统一走**结构化 core 发射函数**：begin 开一个 core 帧、分支边界、
   `otherwise` 记为显式默认；结束时按目标构造 `eMux` 链（reg 目标生成 enable 次态 mux）。
2. 先做组合子集：`when ... otherwise/elsewhen`；FSM/stream 等库逐个迁移，迁移前不在可验证子集。
3. 过渡期旧 `ModuleTree` 扁平记录留给旧 printer/selfcheck（未迁移路径沿用旧实现；或由结构化记录展开出旧形状）。
   **不要再给旧记录加并行的启发式解析**；typed core 成为权威后删除旧机制。

验收：`when sel { y := a } otherwise { y := b }` 降成 `eMux(eVar sel, eVar a, eVar b)`，
不产生任何布尔完备性证明义务；嵌套/`elsewhen`/reg 目标各有回归，迁移完成前旧产码不回退。

---

## 12. 宽度信息：机制与迁移（2026-12-20 定案）

**结论：宽度不在事后从 `Expr` 恢复，而是在构造期以类型化节点发射。**
`UInt[w]`/`Bits[w]`/`SInt[w]` 的静态类型里已有全部宽度；算子 impl、访问器、字面量 `Into`、信号工厂在构造节点时都知道
操作数与结果的 kind/width，直接发 `TExpr`（结果类型索引）即可；不要写「吃字符串 `Expr` 猜宽度」的语义函数。

- **叶子**：信号引用用声明时分配的 `SigId`（名字只做打印/诊断），`TExpr` 用 `eVar(id)`；常量带宽度
  （`Into[UInt[w]] for Nat` 直接产出 `eUIntLit(w, bits)`，不再靠无宽 `literal`）；位选/切片/拼接的结果类型在节点里。
- **隐式宽度变换全部显式化**：`+^` → `eZext/eSext + eAdd`（结果 w+1）；`resize` → `eZext/eSext/eTrunc`；
  比较/拼接/字面量按静态类型规则插节点。核心算子结果宽固定，打印规则自决定宽度，不依赖 Verilog 上下文定宽。
- **迁移边界**：只有经过类型化构造的模块进入可验证子集。`hdl-ops` 的 operator impl 是主入口，但 helper 库大量直接拼树：
  hdl-utils 107 次 `binary(`、hdl-stream 55、hdl-misc 35、hdl-ops 98（含 check/verilog 的匹配点则另计）：全 prelude 约 370 处构造点。
  不可能一次改完，顺序：
  1. M1 最小算子：Bool `! && || ^`、`when→eMux`、`let`/`:=` 连线、input/output/wire 声明、字面量转换（够 `fullAdder1`+`mux2`）。
  2. 位选/切片/拼接/zext/sext/trunc、UInt/SInt/Bits 位运算与比较、`+ - *` 数值原子（S4 加法器）。
  3. hdl-utils/stream/misc 等逐库迁移；未迁移模块照旧产码，但**没有语义/定理**（明确报不支持，不猜宽度）。
- **过渡表示**：builder 直接发射类型化 core 节点；旧字符串节点只给未迁移 helper 用，语义 pass 碰到就拒绝。
  typed core 能打印后旧字符串路径按节点退役，避免双 IR 漂移。

验收顺序：`fullAdder1`（门级 Bool）→ `mux2`（UInt[8]+when）→ `+^` 显式化与参数化 ripple。

---

## 13. S2a 结果（2026-12-20）：Bool 组合切片已接入真实 `module`

落地范围：Bool 运算的 typed core 发射 + `ModuleTree -> CombCore` lowering + 全加器**真实模块**的算术契约证明。
S1 原型（§10）改为直接使用 prelude 的 `HType`/`TExpr`/`HVal`/`cirEval`，仍全绿。

### 13.1 代码改动

- `src/prelude/hdl/hdl-core.typort` 顶部新增：`HType`、`TExpr`（GADT，值索引）、`HVal`、`zeroVal`、
  `cirEval`（表达式 denotation）、`cirVL`/`cirCondVL`/`cirKey`/`cirReads`，以及 `tboolOf`/`tboolBin`/`tboolUn` 转换助手。
  `Expr` 新增唯一变体 `tbool(e: TExpr hBool)`（S2a 只装 Bool 类型化表达式；后接 `tcore` 泛化）。
- `src/prelude/hdl/hdl-ops.typort`：Bool 的 `&& || ! & | ^` 在**两个操作数都能转成 `TExpr hBool`** 时发射 `tbool(...)`
  （操作数：已有 `tbool` 节点 / Bool 信号叶 `create*` / `0,1` 字面量）；转换失败保持旧 `binary`/`unary` 节点，
  该模块随即不在可验证子集。Bool `===`/`=/=` 尚未迁移（仍 legacy；作条件时布尔分解逻辑照旧）。
- 消费者：`hdl-verilog` 的 `exprVL`/`exprVL_proc`/`emitCondStr` 渲染 `tbool`（`cirVL` 与旧 binary/unary 形状逐字节一致）；
  `hdl-check` 的 `exprKey`/`scanExpr`（`mfAddReads` 从 `cirReads` 加读集）；
  `hdl-check-graph` 的 `exprKey` 兼容、`leavesOfN`/`eqLeavesOfTerms` 对 `eAnd`/`eNot` 的分解保持原有互斥/完备精度、
  `scanExprEx` 为核心读名登记 pending 边。
- 新文件 `src/prelude/hdl/hdl-core-sem.typort`（追加到两引擎 `PRELUDE_HDL` **末尾**，不动既有文件下标）：
  `SigDir`/`CoreSig`/`CoreDef`/`CombCore`；`lowerCombCore`/`lowerTopTree`；
  `lowerCombCore` 只接受 Bool 声明（`create`/`createIn`/`createOut`）与 `assign`（LHS 为线/输出；RHS 经 `tboolOf` 转换），
  并检查：输入无 def、每个内部/输出恰好一个 def、def 目标存在且非输入、**无环**（`coreAcyclic`，燃料 = def 数 + 1）。
  其他一律 `None`（不支持），不猜宽度、不默认驱动。
- Denotation：`coreOutBool(core, env, name)` 经 `coreEvalBoolExpr` 递归沿 core defs 求值（`eVar` 先查内部 def，再查外部 `env`）。
  **信任边界**：该递归不是结构递归（沿 `d.rhs`），L13a 用 `//#[trusted]`（注明由 `coreAcyclic` 保证有限），
  Reference 引擎的 `TERMINATION_ALLOWLIST`（`src/L13_namespace/elaboration.rs`）同步加入 `coreEvalBoolExpr` 及理由。
  `CombCore`/`CoreDef` 暂为 **Bool 专用**（`CoreDef.rhs : TExpr hBool`）：依赖字段按 `d.ty` 值匹配不细化投影，
  泛型 type-indexed defs 与通用 env 留到可判定 HType 等式/transport 落地后。

### 13.2 真实模块证明（`examples/hdl_module_proof.typort`）

```typort
module fullAdder1 {
    input a = Bool; input b = Bool; input cin = Bool
    output sum = Bool; output cout = Bool
    let axb = a ^ b
    sum := axb ^ cin
    cout := (a && b) || (a && cin) || (b && cin)
}
```

- `fullAdder1Built = lowerTopTree(fullAdder1.create.tree)` 归约到 `Some` core（`sum`/`cout`/`axb` 的 defs 都在，
  内部 wire `axb` 由 `coreEvalBoolExpr` 沿 def 解析）；
- `fullAdder1_lowers : Eq (builtIsSome fullAdder1Built) true = rfl`（定义性检查）；
- `fullAdder1_ok(a,b,cin)`：模块 lowering 结果的输出满足 `bool_to_nat(sum)+2*bool_to_nat(cout)=...`，8 个输入分支 `rfl`；
- `tests/hdl_typed_core_tests.rs`：4 测试全过（两引擎零 error；L13a 全量 prelude 输出含 `Eq[Nat]::refl(2)` 证明）。

### 13.3 S2b 待办（按顺序）

1. `tbool` 泛化为 `tcore(box: CoreBox)`（`HType` + `TExpr`）并迁移其余 Bool 比较（`===`/`=/=`）与 `literal` 宽度；
2. 迁移 UInt/Bits/SInt 算子与 `eExtract/eConcat/eZext/eSext/eTrunc/eAdd...`，并给 `CoreDef`/`CombCore` 去 Bool 特化
   （需先解决 HType 可判定相等 + transport 或换 typed environment）；
3. `when`/`switch` 的结构化 core 发射（§11）：在构造期直接形成 `eMux`/enable 次态，旧扁平记录不再用于降级；
   这是 `mux2`（`when ... otherwise`）模块进入可验证子集的前提；
4. 层次实例与契约复合（S3 `Satisfies`/`Verified`），参数化纯构造子与 ripple 加法器定理。

---

## 14. S2b 结果（2026-12-20）：结构化 `when` 发射 + `boolMux` 真实模块证明

### 14.1 设计：CoreCtl 随 ModuleDef 走

`ModuleDef` 新增 `core: CoreCtl` 字段（`hdl-core.typort`），把 typed-core 构造状态和模块快照放在一起：

- 现有 ModuleTree 的保存/恢复规律（`_prev`、子模块 create 推栈/弹栈）自动让每个模块拥有独立的 core 状态，
  无需新全局、无需在模块宏里额外保存；`ModuleDef.mk` 各调用点补 `emptyCoreCtl`。
- `CoreCtl { supported: Boolean; sigs: List[CoreSig]; cur: List[CoreBind]; frames: List[CoreFrame] }`；
  只跟踪 Bool 子集（声明 `create/createIn/createOut`，赋值 `assign` 且 RHS 经 `tboolOf` 转成 `TExpr hBool`）。
- **符号值地图** `cur`: 已赋值 Bool 线/输出 → `TExpr hBool`；未赋值 = 不在 map（表示该路径未定义，最终校验会拒绝锁存）。
  输入不进 map；`eVar` 在 denot 时回落到外部 env。
- **结构化 when 栈** `frames`: 每层 `CoreFrame { base; done; cond; isDefault }`。
  分支开始从 `base` 复制语义（`cur=f.base`）；`whenBegin/ElseBegin/OtherwiseBegin/whenEnd` 钩子维护分支边界；
  `whenEnd` 用**原始分支条件**把分支 map 合成嵌套 `eMux`（`whenElseBegin` 的条件不做否定——嵌套 mux 天然表达 else-if，
  不需要证明 `sel ∨ ¬sel` 完备性）。
- 合并规则 `coreMergeMaps(cond, thenMap, elseMap)`：名字只在两条路径都有定义时保留；两边结构键相同则不加 mux，
  否则 `eMux(cond, then, else)`。没有 otherwise 时以 `base` 作隐式 else：仅在分支中赋值的未定义目标会消失 → lowering 拒绝（锁存）。
- `coreFoldBranches(done, merged)`：`done` 是最近完成的分支在前的表；现在从旧到新包裹（先累计最近的，再让较早分支在外层）：
  `when c0 {a} elsewhen c1 {b} otherwise {c}` → `eMux(c0,a,eMux(c1,b,c))`；嵌套 when 也正确。
  （初版写成 head 最外层，探针发现优先序反转；已修正并验证三层/嵌套。）

### 14.2 钩子与降级

- `createSignalExpr` 入口调用 `coreRecord(e)`（在旧 `addWhenContext` 之前）：把声明/赋值写进 CoreCtl；
  不可识别构造（`reg`、`createWidth`、`memWrite`、`instance`、`assert…` 等）粘性置 `supported=false`。
- `whenBegin` / `whenElseBegin` / `whenOtherwiseBegin` / `whenEnd` 在原有 WhenStack 操作旁调用 core 钩子。
  旧扁平条件、旧 Verilog 输出、自检逻辑均不动（`whenBegin` 的折叠条件照旧）。
- `lowerCombCore` 不再从旧 Expr 记录里反推结构；它只校验 `md.core`：
  `supported=true`、无未闭合 frame、`sigs`/`defs` 良构（输入无 def、每个内部/输出恰一 def、目标存在且非输入）、`coreAcyclic`。
  任一不满足返回 `None`。`lowerTopTree` 读 `headModuleDef(t.data).core`。
- `coreEvalBoolExpr` 仍沿 defs 求值（信任边界同 §13.1）；`coreOutBool` 不变。

### 14.3 Reference 引擎的两个 quirk（实现时踩到，已规避）

1. `change_mutable("ModuleTree", x => ModuleTree.mk(x.num, setHeadModuleCore x.data newc))` 可在 lambda 里捕获普通值
   （`newc`）；但原先把**函数值** `f` 捕获进 lambda（`x => ... f h.core`）会让 Reference 引擎 quote 时 `lvl2ix` 下溢 panic。
   现改为外层先算 `newc = f current`，再用 `setHeadModuleCore ... newc`（只捕获普通值）。
2. 在 `updateCoreCtlWith` 里调用 `change_mutable_default("ModuleTree", x => x, ModuleTree.mk(zero,nil))` 也触发同一 panic；
   该函数只在模块 create 期间由语句钩子调用（ModuleTree 必已存在），删除该默认初始化即可。
   另外**零参 def 读全局**（`currentCoreCtl()`）会被求值缓存成初始空值：CoreCtl 每次都被覆盖成“只含最新语句”的状态；
   根因是 Typort 无参 def 的 side-effect 重放规则不覆盖 `get_global_default` 纯读。修法：把读全局内联到带参 `updateCoreCtl(f)` 里。
   这两条对今后在 builder 钩子里读写全局有参考价值。

### 14.4 验收

- 既有真实模块 `fullAdder1` 仍 `Some` 且 8 分支 `rfl`；
- 新真实模块 `boolMux`：
  ```typort
  module boolMux { input a = Bool; input b = Bool; input sel = Bool; output y = Bool
      when sel { y := a } otherwise { y := b } }
  ```
  旧 Verilog 输出仍是独立 `if (sel)`/`if (!sel)`（不变）；CoreCtl.cur = `y ↦ eMux(sel, a, b)`；
  `boolMux_lowers : Eq (builtIsSome boolMuxBuilt) true = rfl`；
  `boolMux_ok(a,b,sel) : Eq (coreOutBool ... "y") (if_then_else sel a b)`，两分支 `rfl`。
- 探针验证 `elsewhen` 三层（`eMux(s0,a,eMux(s1,b,c))`）与嵌套 when（`eMux(s0,eMux(s1,a,b),c)`）。
- `tests/hdl_typed_core_tests.rs` 4 测试全过（两引擎零 error，L13a 全量 prelude 输出包含三处 true refl 证明 + fullAdder 的 refl 2）。

### 14.5 剩余（S2c）

1. `tbool` → 通用 `tcore(box)`，Bool 比较 `===`/`=/=` 与带宽度常量迁移（`switch` 条件需要）；
2. UInt/Bits/SInt 声明与算子（位选/切片/拼接/扩展、算术/比较）、泛型 `CoreDef`/`CombCore` 与通用 typed env；
3. 把 `boolMux` 升级为文档最初设想的 `UInt[8]` mux2；
4. 实例/契约复合（S3 `Satisfies`/`Verified`）与参数化/时序（S4/S5）。

---

## 15. S2c 结果（2026-12-20）：泛型 typed core、可判定等式与真实 `UInt[8]` mux2

### 15.1 泛型表示

- `Expr.tbool(e)` 泛化为 `Expr.tcore(box)`，`CoreBox { ty: HType; expr: TExpr ty }` 保存任意类型索引表达式；
  `coreBoxAt[t](box)` 用 `hTypeDecEq` + `subst[HType, TExpr]` 逻辑取回 `TExpr t`；codegen `coreBoxVL`、
  selfcheck `coreBoxKey`/`coreBoxReads` 不再假定 Bool。
- `CoreBind { name; ty; value: TExpr ty }`、`CoreDef { target; ty; rhs: TExpr ty }`、`CombCore` 均类型索引泛化；
  分支合并 `coreMergeOne` 用 `hTypeDecEq` 对齐两条路径的类型后 `eMux`；类型不一致的条目被丢弃（校验失败，不猜）。
- 新增可判定等式：`natDecEq : (a b: Nat) -> Dec (Eq a b)`（succ 单射、zero/succ 不相交用 `subst`+谓词证伪，
  避开 L13 对 `no(...)` lambda 的依赖匹配 quirk，写具名 refutation helper）；
  `hTypeDecEq : (a b: HType) -> Dec (Eq a b)`（12 个构造子错配 refutation + 宽度相等 `cong` + 宽度不等 `natDecEq`）。
- 通用 denotation：`coreEvalExpr[t: HType](core, e, ext): HVal t` 沿 defs 递归（`eVar` 先查内部 def，`hTypeDecEq` 命中则
  `castHVal` 到目标类型），`coreOut[t]` 返回 `Option (HVal t)`；`coreOutBool`/`coreOutUInt8`/`coreOutBits8` 是薄投影。
  `coreEvalExpr` 仍标 `//#[trusted]` 并列入 Reference `TERMINATION_ALLOWLIST`（lowering 的 `coreAcyclic` 拒绝环）。
- `toCore[t] : Expr -> Option (TExpr t)` 按期望类型解释 legacy 叶子：Bool 信号叶/0-1 字面量；`create*Width`
  等宽叶子按 `natDecEq` 核对宽度后用显式 `subst` 造 `eVar`（Bits/UInt 共用 unsized-kind 的叶子，由期望类型区分）；
  `createSInt*` 叶子对应 `hSInt`。不能解释的形状返回 None，模块保持 legacy / 不可验证。

### 15.2 声明与 `UInt[8]` mux2

- `coreRecordStmt` 现在直接登记带宽度声明：`createWidth/createInWidth/createOutWidth` → **`hBits w`**，
  方向按 In/Out/Internal；`createSInt*` → `hSInt w`；inout 仍不支持（置 unsupported）。
- **已知缺口（如实记录）**：legacy `Expr` 不区分 `UInt[w]` 与 `Bits[w]`（两者共用 `create*Width` 节点），
  所以 S2c 把这些无符号宽度声明统一当 raw `hBits w`。mux/接线语义按位透明，证明仍成立；
  `UInt` 算术/比较需要真正的 kind 通道（在 typed 算子发射时携带，或恢复按值工厂的 kind 登记）——留到算术切片。
  尝试过在模块宏/工厂里加 kind 登记钩子，但经过模块宏重复体发射的字段在 Reference/L13a 下未按预期触发，
  已全部回退；当前实现只靠 `createSignalExpr` 节点本身，不依赖宏改动。
- 真实模块：
  ```typort
  module mux2 {
      input a = UInt[8]; input b = UInt[8]; input sel = Bool; output y = UInt[8]
      when sel { y := a } otherwise { y := b }
  }
  ```
  旧 Verilog 输出不变；CoreCtl.sigs = `y:hBits 8(dOut), sel:hBool(dIn), b:hBits 8(dIn), a:hBits 8(dIn)`；
  `cur = y ↦ eMux(eVar sel, eVar a, eVar b) : TExpr (hBits 8)`；`lowerTopTree` 返回 Some。
- [hdl_module_proof.typort](../examples/hdl_module_proof.typort) 新增：
  - `mux2_lowers : Eq (builtIsSome mux2Built) true = rfl`
  - `mux2_ok(a,b : Vec[Boolean] 8, sel : Boolean) : Eq (bits(y)) (if_then_else sel a b)`，按 `sel` 两分支 `rfl`。
    环境 `envMux2` 用 `hTypeDecEq`/`natDecEq` + `castHVal` 把 `Vec[Boolean] 8` 注入任意 `hBits w`（仅 w=8 命中，
    其他宽度取 `zeroVal`；通用 input-env 构造仍可复用同样模式）。
- 验收：`tests/hdl_typed_core_tests.rs` 4 测全过（两引擎零 error；L13a 输出含 4 处 `true` refl、fullAdder 的
  `refl(2)` 与 `Eq[Vec[Boolean](8)]::refl`）；既有 HDL 双引擎 examples gate 另行复跑。

### 15.3 剩余

1. typed UInt/SInt/Bits 算子核（+ - * & | ^ 比较、位选/切片/拼接/扩展），及 UInt kind 通道（见上）；
2. typed `===`/`=/=`/`literal` 泛化，`switch`/enum 条件进入结构化 when；
3. 层次实例 + `Satisfies`/`Verified` 契约复合（S3），参数化纯构造子与 ripple 加法器；
4. 时序核心（reg/时钟/when→enable/次态），然后才是形式化 Verilog 子集与 printer 保持性。

---

## 16. S3a 结果（2026-12-20）：typed equality、字面量转位向量、`switch` 真实模块

### 16.1 内容

- `TExpr` 新增 `eEq[t](a,b) : TExpr hBool` 与 `eNeq[t](a,b)`；语义 `bitsEq`/`hvalEq`（Bool 比较值；Bits/UInt/SInt 比较 LSB 位向量，
  SInt 的补码表示下按位相等即值相等）；`cirEval`、通用 `coreEvalExpr` 都加了对应 arm。
- `cirVL` 打印为旧版相同形状 `(<lhs> == <rhs>)` / `!=`；`cirCondVL` 顶层去冗余括号；`cirKey`/`cirReads` 同步。
- **字面量到位向量**：`natToBits[w](v)`（按位取模 2，递归于 w，用 `nat_rem`/`nat_div`）；`toCoreBits/toCoreUInt/toCoreSInt`
  的 `literal(v)` 分支现在产生 `eBitsLit/eUIntLit/eSIntLit w (natToBits w v)`。反向 `bitsToNat` 用于 `cirVL` 打印
  `nat_to_dec`，使比较中的字面量仍打印为旧版的十进制（例如 `sel == 0`，不是 sized/占位符）。
- **`hdl-ops` 的 `===`/`=/=` 迁移**（Bool、UInt/UInt、UInt/Nat、SInt/SInt、SInt/Nat）：经 `tcoreCmp[ty]` 在操作数可转换时
  发 `tcore(eEq/eNeq)`，否则保留 legacy binary。
  - Bool 用 `hBool`；SInt 用 `hSInt width`。
  - **UInt 用 `hBits width` 而不是 hUInt**：S2c 的 UInt 声明在 CoreSig 里是 raw hBits（legacy Expr 不区分 UInt/Bits），
    无符号按位相等与 kind 无关；用 hBits 让 typed 操作数与声明 sig 类型一致，规范 env（仅按 sig 类型供给）就能求值。
    若用 hUInt，会出现在 hBits sig 之外还需要 hUInt 外部值的“双表示 env”，已弃用。
- `switch` 宏不需要改：其条件本来就是 `($sel === $val).expr`；typed `===` 之后条件成为 tBool，
  现有 when 链/结构化 CoreCtl 自动得到 `eMux(eEq(...), then, eMux(eEq(...), else, default))`。
- 仍存在的 kind 缺口不变：UInt 算术结果会是 `hUInt width`，赋给 raw-hBits 的 UInt 输出会被 `coreDefsTyped` 拒绝；
  等迁移数值算子时引入 kind 通道（预期把 UInt 声明统一 hUInt、typed 操作数/字面量用 hUInt，并去掉 raw hBits 兜底）。

### 16.2 真实 `switchMux` 证明

```typort
module switchMux {
    input a = UInt[8]; input b = UInt[8]; input sel = UInt[2]; output y = UInt[8]
    switch sel { is 0 { y := a } is 1 { y := b } default { y := a } }
}
```

- lowering：`y ↦ eMux(eEq(hBits 2, eVar sel, eUIntLit…0), eVar a, eMux(eEq(…1), eVar b, eVar a))`；
  旧 Verilog 打印仍是 `if (sel == 0)` / `if ((sel == 1) && !(sel == 0))` / default（十进制字面量逐字节同旧形状）。
- `examples/hdl_module_proof.typort` 新增 `switchMux_lowers` 与
  `switchMux_ok(a,b : Vec[Boolean] 8, sel : Vec[Boolean] 2)`:
  `Eq (bits(y)) (if_then_else (bitsEq sel 0) a (if_then_else (bitsEq sel 1) b a))`；
  按 `sel` 的 2-bit 位模式四路（`cons(s0, cons(s1, nil))` 嵌套 Boolean 分支）`rfl`。
  env 只按 sig 类型（hBits 8 的 a/b、hBits 2 的 sel、hBool）注入；无 hUInt 重复表示。
- 验证：`tests/hdl_typed_core_tests.rs` 4 测全过；输出新增 `switchMux_lowers` 的 true refl 与第二个
  `Eq[Vec[Boolean](8)]::refl`；既有 HDL examples gate 复跑。

### 16.3 下一步

1. UInt 算术/比较（`+ - *`、`< <= > >=`、位选/切片/拼接/扩展）与 kind 通道（UInt 声明统一 hUInt）；
2. `switch`/enum 穷尽性、条件完备性（目前无 default 的 switch 按 when 语义保持旧值 → 若目标未定义则 lowering 拒绝）；
3. 层次实例 + `Satisfies`/`Verified` 契约复合（原 S3 主体）；参数化 ripple；时序（S5）。

---

## 17. S3b 结果（2026-12-20）：raw-bit `UInt` 算术 / 位运算 / 比较

### 17.1 核心算子

沿用 S2c/S3a 的 raw-Bits 表示：UInt 声明和 UInt 操作都落在 `hBits w` 上（无符号语义由算子决定；Bits 无算术语法，不混淆）。
`TExpr` 新增：

- `enum UBinOp { ubAdd; ubSub; ubMul; ubAnd; ubOr; ubXor }`
- `enum UCmpOp { ucLt; ucLe; ucGt; ucGe }`
- `eUNot[w](a: TExpr (hBits w)) -> TExpr (hBits w)`
- `eUBin[w](op, a, b: TExpr (hBits w)) -> TExpr (hBits w)`
- `eUCmp[w](op, a, b: TExpr (hBits w)) -> TExpr hBool`

语义（`ubinBits`/`ucmpBits`）：
- `ubAdd`/`ubSub` 用**结构递归 ripple-carry**：`bitsAddCarry` 沿 LSB→MSB 的 Boolean 全加器链
  （`p=a^b; s=p^cin; c=(a&b)|(cin&p)`）；`ubSub x y = add x (~y) 1`（补码）。为避免 Vec 长度索引求逆，
  进位链在无索引 `List[Boolean]` 上计算，再恢复成 `Vec[Boolean] w`；输入 vec 与列表等长时一一消费，
  `listToBits` 的 `lnil` padding 与 `listAddGo` 的长度错配分支只为穷尽匹配，合法调用永不触发（文档 §17.5 记录）。
- `ubMul` 暂用 `natToBits w (bitsToNat x * bitsToNat y)`；`ubAnd/Or/Xor` 逐位；`eUNot` 逐位取反；
- `ucLt` = `nat_lt (toNat a) (toNat b)`，`ucLe`/`ucGt`/`ucGe` 由 `nat_lt` 与取反导出。
`cirVL` 打印仍为旧形态 `(a + b)`、`(a & b)`、`(a < b)`、`~a`；`cirCondVL` 对 `eUCmp` 顶层去括号；
`cirKey`/`cirReads`/`cirEval` 与 `coreEvalExpr` 同步。

### 17.2 `hdl-ops` 迁移

- UInt：`+`、`-`（UInt/UInt、Nat/UInt 委托）、`*`（Nat/UInt 常量乘）、`& | ^ ~`、`< <= > >=`
（UInt 与 Nat 形式）。可转换则发 `tcore(eUBin/eUCmp/eUNot)`，否则保留 legacy。
- 仍未迁移（legacy，模块落出可验证子集）：UInt `/`、`%`、移位、跨宽 `UInt * UInt`/加宽乘、`+^ -^`、
  SInt/Bits 的全部算术/比较（SInt 相等除外），以及位选/切片/拼接/扩展。
- 代码生成形状检查：`assign y = (a + b); assign an = (a & b); assign lt = (a < b);` 与旧一致。

### 17.3 真实 `arith8` 模块证明

```typort
module arith8 {
    input a = UInt[8]; input b = UInt[8];
    output y = UInt[8]; output an = UInt[8]; output lt = Bool
    y := a + b;  an := a & b;  lt := a < b
}
```

lowering 后 `y ↦ eUBin(8, ubAdd, a, b)`、`an ↦ eUBin(8, ubAnd, a, b)`、`lt ↦ eUCmp(8, ucLt, a, b)`；
`examples/hdl_module_proof.typort` 新增：

- `arith8_lowers : Eq (builtIsSome arith8Built) true = rfl`
- `arith8_sum_ok(a,b : Vec[Boolean] 8) : Eq (bits y) (ubinBits[8] ubAdd a b) = rfl`
- `arith8_and_ok : Eq (bits an) (ubinBits[8] ubAnd a b) = rfl`
- `arith8_lt_ok : Eq (bool lt) (ucmpBits[8] ucLt a b) = rfl`

即字级 UInt 模块的 denotation 展开到核心算子语义表（`ubinBits`/`ucmpBits`）后按定义相等；env 只按 sig 的
raw hBits 8 / hBool 注入。`tests/hdl_typed_core_tests.rs` 4 测全过（true refl ≥ 6、Vec refl ≥ 4）；既有 examples gate 复跑。

### 17.5 引擎归一化差异与有界诚实说明

> 两个问题的现象、最小复现、代码位置、根因链、修法与残余风险详细实录：
> [hdl-typed-core-engine-issues.md](hdl-typed-core-engine-issues.md)。以下只列摘要与当前测试口径。

- 直接的 Nat 展开式（如 RHS 写 `natToBits 8 (bitsToNat a + bitsToNat b)` 或 `nat_lt ...`）在 Reference 下 `rfl`
  通过；在 L13a 下**符号输入甚至具体 200+100 的 `rfl` 都失败**：Root cause 是 Reference 用原生 prim 替换
  `nat_add/mul/sub/div/rem`（`src/L13_namespace/cxt.rs:1151-1166`），而 L13a 保留递归 def（`src/L13a_hybrid/cxt.rs:319-324`），
  归一化产物不同，报 `can't unify Eq[Vec[Boolean](8)]` 并展开出巨项。本切片不修改任一引擎的归一化，
  只把 `ubAdd/ubSub` 改成纯 Bool/Vec 结构递归（两引擎都按同一 reduction 路径）；`ucmp` 仍用 `nat_lt`，
  已验证的是表形式 `ucmpBits[8] ucLt a b` 在双引擎通过；直接写 `nat_lt (...)` 展开式在 Reference 通过，L13a 未单独作为通过项。
- `ubinBits wx ubMul` 仍走 Nat 乘；若对其做 L13a 的 `rfl` 合同，预计同样受差异影响，因此未列入双引擎验证范围。
  这是已知限制，不是已验证结论。
- `bitsAdd` 的 padding/长度错配分支只保证 total/穷尽；`bitsAdd` 只对等长 Vec 调用（`ubinBits` 的 `x,y` 同型
  `Vec[Boolean] w`），因此合法求值不会走 padding。若以后把 `listAddGo`/`listToBits` 暴露给不等长输入，需要另加长度前提。
- **算子操作数转换不走宽度判定**：`tcoreUBin/UCmp/UNot/tcoreCmp` 用 `toCoreBitsOp`/`toCoreSIntOp`/`toCoreOp`，
  对白名单叶节点直接按 wrapper 的 `width` 构造 `eVar`（不调用 `natDecEq`）。理由：算子的操作数来自类型化 wrapper
  `UInt[width]`/`SInt[width]`，工厂不变量保证叶节点宽度 = wrapper 宽度；而 `width` 在参数化 module 类体中可能是
  中性变量，`natDecEq width width2` 卡在 `match width` 后把 neutral match 嵌进类字段，Reference 在 quote 时触发
  dangling level（`examples/hdl/01-basics.typort` 的 `basicDecls[w]` 实际踩到）。赋值 lowering 仍用带判定等式的
  `toCore` 并拒绝宽度错配，不放宽。

### 17.6 仍需完成

1. UInt 剩余算子：`/ %`、移位（<< >> |<< |>>）、`+^ -^`、跨宽乘、位选/切片/拼接/resize（显式零/符号扩展/截断）；
   SInt 有符号算术/比较与补码语义、Bits 位运算迁移；
2. UInt 声明 kind（现统一作 raw hBits；算术已无碍，但 `UInt` 与 `Bits` 在类型层面的区分/转换仍缺）；
3. 参数化生成子/for 展开与契约层 `Satisfies`/`Verified`、层次实例复合；
4. 时序核心（reg/时钟/次态）与形式化 Verilog 子集。

---

## 18. S3c 结果（2026-12-20）：typed bit select / slice

### 18.1 核心节点与语义

- `TExpr` 新增：
  - `eBitSel[w](a: TExpr (hBits w), idx: Nat) -> TExpr hBool`
  - `eSlice[w](a: TExpr (hBits w), hi: Nat, lo: Nat) -> TExpr (hBits ((hi - lo) + 1))`
    （`hi/lo` 是显式构造字段，模式匹配可取回；`w` 仍为隐式索引）。
- 语义（`bitsBitAt` / `bitsSlice`）：Vec→List 后用结构递归 `boolListDrop` / `boolListTake`；
  `bitsBitAt x idx` = 第 idx 位（越界返回 `false`，合法 Verilog 索引在范围内；作为 total 定义）；
  `bitsSlice x hi lo` = 取 `[lo .. hi]` 的 LSB-first 位并 `listToBits` 回长度 `((hi - lo) + 1)`。
  同样避免 Vec 的 Nat 索引求逆；`listToBits` padding 在合法范围外才出现。
- 打印：`cirVL` 输出 `a[idx]` / `a[hi:lo]`（`nat_to_dec`，与旧 `bitsel`/`partsel` 的 Verilog 形状逐字一致：
  `assign lo = a[3:0]; assign m = a[7];`）；`eBitSel` 在条件位置无冗余括号（走 `cirCondVL` 默认 `cirVL`，
  对应旧 `emitCondStr` 对 bitsel 的 fallback）；`cirKey` 为 `B(k,idx)` / `S(k,hi,lo)`；`cirReads` 只递归 `a`；
  `cirEval` 与通用 `coreEvalExpr` 加对应 arm。
- 通用输出 helper：`coreOutBits[w]`（返回 `Vec[Boolean] w`）加入 `hdl-core-sem`。

### 18.2 操作符迁移与参数化宽度

- `hdl-ops` 中 `Bits[width]` 与 `UInt[width]` 的 `msb`、`lsb`、`apply[idx]`、`slice[hi,lo]` 迁移：
  经 `tcoreBitSel[width]` / `tcoreSlice[width]` 用 `toCoreBitsOp[width]`（§17.5 / issues 文档问题 B 的不走宽度判定转换），
  成功则发 `tcore(eBitSel/eSlice)`，否则保留 legacy `bitsel/partsel`。`SInt` 的 bit select/slice 暂留 legacy。
- 参数化 module 实测：`module pbit[w: Nat] { input a=UInt[w]; ... b0 := a.apply[0]; bm := a.msb; y := a.slice[3,0] }`
  在 `create[8]` 下正常生成 `a[0]`/`a[7]`/`a[3:0]`，无 dangling（已并入 `parameterized_width_uint_ops_do_not_dangle` 回归）。
- **残余风险**：相对宽度的切片/索引（例如参数化类里 `a.slice[w - 1, 0]`，hi 是中性宽度上的 Nat 运算）
  会把该 Nat 表达式嵌入 `eSlice.hi` 数据；本轮只验证了常数 idx/hi/lo 的参数化 module。上游修复
  `docs/l13-typeclass-instance-nat-param-bug.md` 的冻结宽度前，不保证这类坐标可安全进入 typed core；
  若在既有例子中遇到需按问题 B 的方式回避/回退 legacy。

### 18.3 真实 `slice8` 模块证明

```typort
module slice8 {
    input a = UInt[8]
    output lo = UInt[4]; output hi = UInt[4]
    output b0 = Bool; output b3 = Bool; output m = Bool; output l = Bool
    lo := a.slice[3, 0]; hi := a.slice[7, 4]
    b0 := a.apply[0]; b3 := a.apply[3]; m := a.msb; l := a.lsb
}
```

- lowering 后输出分别对应 `eSlice(8)(a,3,0)`、`eSlice(8)(a,7,4)`、`eBitSel(8)(a,{0,3,7,0})`；旧 Verilog 输出
  `a[3:0]` / `a[7:4]` / `a[0]` / `a[3]` / `a[7]` / `a[0]` 形状不变。
- `examples/hdl_module_proof.typort` 新增 `slice8_lowers` 与：
  `slice8_lo_ok(a) : Eq (bits lo) (bitsSlice a 3 0) = rfl`、`slice8_hi_ok(a) : Eq (bits hi) (bitsSlice a 7 4) = rfl`、
  `slice8_b0_ok/b3_ok/msb_ok/lsb_ok(a) : Eq (bool out) (bitsBitAt a {0,3,7,0}) = rfl`；
  env 只按 raw hBits 8 / hBool 注入。
- `tests/hdl_typed_core_tests.rs` 5 测全过：`true refl ≥ 8`、`Eq[Vec[Boolean]` refl ≥ 6；含参数化宽度回归
  （+、<、apply、msb、slice）；examples gate 复跑。

### 18.4 下一步

1. `##` 拼接与宽度 `+` 索引、显式扩展/截断（`resize` 的零/符号扩展语义）、布尔作为 1-bit 的拼接；
2. UInt 剩余算子：`/ %`（含 Nat 常除）、移位族（常量/变量、算术右移）、`+^ -^`、跨宽乘法；
3. SInt 有符号算术/比较与 `el`；Bits 的算术 split；
4. 参数化生成子/for、层次实例与 `Satisfies`/`Verified`；时序核心。

---

## 19. S3d 结果（2026-12-20）：typed concatenation（`##`）与 unsigned `resize`

### 19.1 核心节点与语义

- `TExpr` 新增：
  - `eWord1(a: TExpr hBool) -> TExpr (hBits 1)`：Bool 作为 1-bit 向量进入拼接；
  - `eConcat[l](a: TExpr (hBits l), b: TExpr (hBits r)) -> TExpr (hBits (l + r))`（实际声明 `eConcat[l: Nat, r: Nat]`，
    左操作数占高位、右操作数占低位）；
  - `eResize[w](a: TExpr (hBits w), w2: Nat) -> TExpr (hBits w2)`：无符号 resize，目标是低 w2 位，源较窄时高位置 0。
- 语义 helper（`hdl-core.typort`）：
  - `word1Bits(b) = cons(b, nil)`；
  - `concatBits a b = listToBits[l+r] (boolListAppend (bitsToList b) (bitsToList a))`（LSB-first 下低位的 b 在前、高位的 a 在后）；
  - `resizeUBits[w](x, w2) = listToBits[w2] (bitsToList x)`：`listToBits` 恰好消费 w2 项，源更长即截断、更短即补 `false`（零扩展）。
  - `word1Val` / `concatVal` 在 `HVal` 层包装这些 helper；`cirEval` 与通用 `coreEvalExpr` 加 `eWord1/eConcat/eResize` arm。
- 打印（保持旧 Verilog 形状）：
  - `eWord1(a)` 打印 `cirVL a`，但若 a 是 `eBool(true/false)` 则分别打印 `1'b1` / `1'b0`（对应旧 `catLitStr` 的拼接内 1-bit 字面量）；
  - `eConcat(a,b)` 打印 `"{" + cirVL a + ", " + cirVL b + "}"`，嵌套拼接自然得到 `{{a,b},c}` 形状；
  - `eResize(a, _)` 打印 `cirVL a`（旧 `UInt.resize` 就只是换 wrapper，Verilog 仍写 `assign z = a;`，由赋值宽度做上下文扩展/截断）。
  - `cirKey`: `W1(k)` / `C(kl,kr)` / `R(k,w2)`；`cirReads` 对 `eWord1/eConcat/eResize` 递归相应操作数。

### 19.2 操作符迁移

- `hdl-ops` 的 Cat 10 个 impl 迁移到 typed 发射：`tcoreCatBitsBits`、`tcoreCatBoolBits`、`tcoreCatBitsBool`、
  `tcoreCatBoolBool`（均用 `toCoreBitsOp` 或 `toCoreBool` 转换；转换失败保留 `binary(..., "##", ...)`）：
  - `Bits ## Bits`、`Bits ## UInt`、`UInt ## UInt`、`UInt ## Bits`；
  - `Bool ## Bits`、`Bool ## UInt`、`Bool ## Bool`（返回 `Bits[2]`）、`UInt ## Bool`、`Bits ## Bool`。
  - 仍未迁移：`SInt ## SInt`、`SInt ## Bits`、`Bool ## SInt`（以及任何一侧为 SInt 的 Cat）；继续 legacy。
- `UInt.resize[newWidth]` 迁移到 `tcoreUResize[width, newWidth]`（`toCoreBitsOp` 成功发 `tcore(eResize)`，失败原样返回 legacy Expr）。
  `SInt.resize`、`asBits/asSInt/asUInt` 转换族仍 legacy（跨 HType kind 的转换留待后续）。

### 19.3 真实 `cat8` / `resize8` 证明

`examples/hdl_module_proof.typort` 新增：

```typort
module cat8 {
    input a = UInt[8]; input b = UInt[8]; input f = Bool
    output y = UInt[16]; output z = UInt[9]; output w = UInt[9]; output bb = Bits[2]
    y := a ## b; z := f ## a; w := a ## f; bb := f ## f
}
def cat8_lowers : Eq (builtIsSome cat8Built) true = rfl
def cat8_yy_ok(a,b,f) : Eq (bits y) (concatBits a b) = rfl
def cat8_bf_ok(a,b,f) : Eq (bits z) (concatBits (word1Bits f) a) = rfl
def cat8_fb_ok(a,b,f) : Eq (bits w) (concatBits a (word1Bits f)) = rfl
def cat8_bb_ok(a,b,f) : Eq (bits bb) (concatBits (word1Bits f) (word1Bits f)) = rfl

module resize8 {
    input a = UInt[8]; output z = UInt[12]; output t = UInt[4]
    z := a.resize[12]; t := a.resize[4]
}
def resize8_lowers : Eq (builtIsSome resize8Built) true = rfl
def resize8_zext_ok(a) : Eq (bits z) (resizeUBits a 12) = rfl
def resize8_trunc_ok(a) : Eq (bits t) (resizeUBits a 4) = rfl
```

- 旧 codegen 保持：`assign y = {a, b}; assign z = {f, a}; ...`；resize 仍 `assign z = a; assign t = a;`。
- `tests/hdl_typed_core_tests.rs` 5 测全过（`true refl ≥ 10`、`Eq[Vec[Boolean]` refl ≥ 10）；examples gate 复跑。

### 19.4 已知边界（诚实清单）

- `eConcat` 的结果索引取 `l + r`；`Bool ## UInt[width]` 的 wrapper 类型是 `width + 1`（即 `r + 1`），在具体数值宽度下
  定义性相等；对中性宽度 `1 + width` 与 `width + 1` 不可定义性统一。因此参数化宽度里的拼接（如 13-adder-tree 的
  `widenOne[width]`）typed CoreBox 类型可能不匹配，降级/不支持是预期行为；不应把它当作已验证的顺序语义。
  既有 `13-adder-tree` 例子仍通过（legacy 代码生成路径不依赖该 typed 匹配；gate 已验证无 panic/error）。
- `eConcat` 打印只给 `eWord1(eBool)` 特判 `1'b0/1'b1`；若拼接直接遇到 `eBitsLit/eUIntLit/eSIntLit` 的向量字面量，
  `cirVL` 仍打印十进制（旧 `catLitStr` 只对 0/1 特判 sized）。这是一个已知的打印边界，常用拼接（信号/Bool）保持旧形状。
- `eResize` 只实现了无符号零扩展/截断（`UInt.resize`）；`SInt.resize` 的符号扩展未迁移，仍 legacy。
- `SInt` 的 Cat、`asBits/asSInt/asUInt` 等 kind 转换未迁移。
- 闭包/参数化宽度的问题详见 [hdl-typed-core-engine-issues.md](hdl-typed-core-engine-issues.md)（问题 B）；
  新节点携带宽度值时仍应加参数化/中性宽度回归（本轮 `06/13/16/22` 既有例子已 CLI 核对并被 gate 覆盖）。

### 19.5 下一步

1. UInt 剩余算子：`/ %`（含 Nat 常除）、常量/变量移位族、算术右移、`+^ -^`、跨宽乘；
2. SInt 有符号算术/比较/位运算与 `resize` 符号扩展；Bits/UInt/SInt 的 kind cast（`asBits/asSInt/asUInt`）；
3. 参数化生成子/for、层次实例与 `Satisfies`/`Verified` 契约；时序核心（reg/时钟/次态）。

---

## 20. S3e 结果（2026-12-20）：typed 移位算子（常量 / 变量 / 算术右移）

> 本切片由子 agent `shift-impl` 在限定文件内完成，负责人审阅、复跑测试与统一门禁。

### 20.1 核心节点与语义（全结构递归，不依赖 Nat 原语归一化）

- raw-bit（`hBits`，UInt/Bits 共用）：
  - `eShl[w](a, n: Nat) -> TExpr (hBits w)`、`eShr[w](a, n: Nat) -> TExpr (hBits w)`；
  - `eShlVar[w, s](a: TExpr (hBits w), amount: TExpr (hBits s)) -> TExpr (hBits w)`、
    `eShrVar[w, s](...)`。
- SInt（`hSInt`）：`eSIntShl/eSIntShr`（常量）、`eSIntShlVar/eSIntShrVar`（变量）；右移均为**算术右移**（符号扩展）。
- 语义函数（`hdl-core.typort`）：
  - `boolListReplicate(n,b)`；`shiftLeftBits[w](x,n) = listToBits[w] (boolListAppend (replicate n false) (bitsToList x))`（低位补 n 个 0，溢出丢弃）；
  - `shiftRightBits[w](x,n) = listToBits[w] (boolListDrop n (bitsToList x))`（丢弃低 n 位，高位由 listToBits 补 0；n≥w 为全 0）；
  - `shiftLeftBitsVar` / `shiftRightBitsVar`（Go 辅助）：按 amount 的 LSB-first 位逐位折叠，第 i 位为真则串接一次 `2^i` 位移（step 从 1 起、每步 `step + step`）。
    合法逻辑移位可复合，所以该折叠等于按移位量数值移位；未做 bitsToNat/natDecEq；
  - `shiftRightArithBits[w](x,n) = listToBits[w] (boolListAppend (boolListDrop n x) (replicate n (sign x)))`，
    `bitsSignBit = bitsBitAt x (pred w)`；n≥w 时全为符号位；变量版 `shiftRightArithBitsVar` 同 fold。
- `cirEval`、通用 `coreEvalExpr`、`cirVL`、`cirKey`、`cirReads` 对 8 个新 arm 全部同步：
  - 打印保持旧形状：`(a << 2)`、`(a >> 2)`、`(a << sh)`、`(a >> sh)`；SInt 右移 `($signed(sa) >>> 2)` / `($signed(sa) >>> sh)`；
  - key：`SHL/SHR/SHLV/SHRV` 与 `SSHL/SSHR/SSHLV/SSHRV`；变量移位 `cirReads` 同时读操作数与移位量。
- `hdl-core` 发射 helper（全部使用 `toCoreBitsOp` / `toCoreSIntOp` + 移位量 `toCoreBitsOp[s]`，不调用宽度 `natDecEq`）：
  `tcoreShiftLeft/Right/LeftVar/RightVar`、`tcoreSIntShiftLeft/Right/LeftVar/RightVar`；转换失败保留原 legacy binary（`literal(n)` 或 amount.expr）。

### 20.2 `hdl-ops` 迁移

- 12 个方法迁移：UInt/Bits/SInt 的 `<<`、`>>`（常量）以及 UInt/Bits/SInt 的 `|<<`、`|>>`（变量，移位量 `UInt[s]`）。
  SInt 的 `>>` / `|>>` 原 legacy 打印就是 `>>>`，现绑定到算术右移语义（符号扩展）；UInt/Bits 为逻辑右移。
- 未迁移：`rotateLeft` / `rotateRight`（内部仍 legacy `<<`/`>>` 组合，保持旧代码生成）。
- 发射失败路径：如 `sa.asUInt << 1`（`asUInt` 仍 legacy，操作数不可转换）保持旧二进制节点，模块不进入 typed core（有显式 non-lowering 证明样例）。

### 20.3 证明与测试

新文件 `examples/hdl_shift_proof.typort`（5 个真实 module）：

- `shift8`：UInt[8] `a<<2`、`a>>2`、`a|<<sh`、`a|>>sh`（`sh: UInt[3]`）→ `shift8_lowers` + 4 条 `rfl` 对 `shiftLeftBits`/`shiftRightBits`/`shiftLeftBitsVar`/`shiftRightBitsVar`；
- `shiftEdge8`：移位量 8/12 边缘（全 0 逻辑移位）→ lowering + 4 条 rfl；
- `bitsShift8`：Bits[8] 四移位 → lowering + 4 条 rfl；
- `sintShift8`：SInt[8] 四移位 + `>> 8`/`>> 12` 算术右移 → lowering + 6 条 rfl（含符号扩展）；
- `shiftLegacy8`：`sa.asUInt << 1`，断言 `shiftLegacy8` 不入 typed core（`builtIsSome = false`）并保留旧 Verilog `(sa << 1)`。

共 4 个 true lowering + 1 个 false 的 legacy 证明 + 18 条 `Eq[Vec[Boolean]]` rfl。env 只按 raw hBits/hSInt/hBool 注入。

独立测试（统一 L13a）：

- `tests/hdl_shift_proof_tests.rs`（3 测）：L13a 全 prelude 输出证明与 Verilog 形状断言；L13a 零 ERROR；参数化宽度 `paramShift[w]` 无 dangling（`assign yl = (a << 2);` 等）；
- `tests/hdl_typed_core_edge_tests.rs`（`edge-tests` 子 agent，2 测，现统一 L13a）：参数化宽度 `+ < == apply msb slice resize[w+4]` 形状与零 error；15 条具体位向量结构语义 rfl（`bitsAdd/bitsSub/bitsBitAt/bitsSlice/concatBits/resizeUBits`）；
- **健全性修复（问题 C，见 issues 文档）**：`cirKey` 补上字面量位串与 `eUBin/eUCmp` operator tag，修复
  `coreMuxBind` 把 `y:=0`/`y:=1` 或 `a+b`/`a&b` 错误去重成同一分支的漏洞；新增 `tests/hdl_typed_core_cirkey_tests.rs`
  （litMux 真假两分支 + opMux 两分支 L13a proof/无 error）。所有新增节点（含 8 个 shift 节点）已逐一复核 key。
- 负责人复跑：`cargo test --test hdl_typed_core_tests --test hdl_shift_proof_tests --test hdl_typed_core_edge_tests --test hdl_typed_core_cirkey_tests --test hdl_contract_proof_tests` → 5 + 3 + 2 + 1 + 1 全部通过；`hdl_l13a_examples_gate` 1 测通过（32 示例全部 L13a Ok）。

### 20.4 残余限制（诚实清单）

- `rotateLeft/rotateRight` 仍 legacy；`asBits/asSInt/asUInt` 等 kind casts 未迁移，所以用这些 cast 后的移位会 fallback 不进入 typed core。
- 常量移位 `n` 与 `eSlice/eResize` 的宽度值一样嵌入节点字段；若移位量是从参数化 module 的中性宽度计算出的 Nat（如 `a << (w - 1)`），会把该 Nat 表达式嵌入数据，属 `hdl-typed-core-engine-issues.md` 问题 B/§18.2 的残余风险。
  本轮验证的是**具体字面量移位量** + 参数化宽度 module（宽度中性但移位量具体）；相对宽度移位量未纳入已证范围。
- 变量移位 fold 的 `step` 是具体 Nat 的倍增（1,2,4,…），依赖两引擎对具体 numeral 的 `+` 归约一致（已验证通过）；没有使用 bitsToNat/Nat prim 对符号移位量做归约。
- `shiftRightArithBits` 的 `bitsSignBit` 依赖 `pred w`（w=0 的 total fallback 为 false）；0 宽 SInt 非法/退化情形不在证明范围。
- 相对宽度切片在 Reference 下的限制（edge-tests 实测，见 issues 文档问题 B）仍存在：`a.slice[w-1,0]` L13a 过、Reference 报 `Into[UInt[(w-1)+1], UInt[w]]`。

### 20.5 下一步

1. UInt 剩余算术：`/ %`、`+^ -^`、跨宽乘/加宽规则；
2. SInt 完整有符号算术/比较/位运算/符号扩展（设计文档由 `sint-design` 子 agent 并行准备）；
3. 契约层 `Satisfies`/`Verified` 与层次实例复合（`contract-design` 子 agent 并行准备）；参数化生成子/for 与时序核心。

---

## 21. S3-A 结果（2026-12-20）：契约层 `CoreEnv` / `CoreSpec` / `Satisfies` / `Verified`

> 由子 agent `contract-design` 给出设计 + 双引擎 probe（[hdl-typed-core-contract-design.md](hdl-typed-core-contract-design.md)）；负责人落地 S3-A 最小切片并补测试。

### 21.1 定义（`hdl-core-sem.typort`，`CombCore` 之后）

```typort
def CoreEnv: Type 0 = (t: HType) -> String -> HVal t
def CoreSpec: Type 1 = CombCore -> CoreEnv -> Type 0
def Satisfies(core: CombCore, spec: CoreSpec): Type 0 =
    (env: CoreEnv) -> spec core env
struct Verified[spec: CoreSpec] {
    core: CombCore
    proof: Satisfies core spec
}
```

- 沿用 denotation 的 env 形状；契约是 `CombCore -> CoreEnv -> Type 0` 的谓词，`Satisfies` 对**所有** `env` 全称量化；
  `Verified` 把 core 值与证明打包。`spec` 必须方括号参数：`Verified[Mux2Contract]`、`Verified.mk[Mux2Contract] core proof`。
- 宇宙实测（设计文档 §2.4）：`CoreEnv/CoreSpec/Satisfies` 分别在 Type 0/1/0；固定 spec 的 `Verified[spec]` 是 Type 0，
  不需要 `Type : Type`；没有 proof irrelevance，不能对 `Verified` 两值证 `Eq`。
- **证明 ergonomics**：
  - `rfl` 要求 Spec 写成 evaluator 的 `HVal` match 形状：Bool mux 需要 `hvalMuxBool`（`match c { vBool(cc)=> match cc { true=>a; false=>b } }`），
    Boolean-level `if_then_else` 形状 rfl 不过（probe-naive 反例）。
  - 对具体 `mux2Verified.core` 做投影的返回类型不能定义性归约到 `mux2Core`；下游使用写**泛型 helper**：
    `def verifiedProofUse[spec: CoreSpec](v: Verified[spec], env: CoreEnv): spec v.core env = v.proof env`。
  - `arith8` 三个输出用 `Tuple3` 拼 Spec，证明 `(rfl, rfl, rfl)`；输出语义用 `ubinVal/ucmpVal` 表，不要写展开 Nat 公式（问题 A）。

### 21.2 真实模块契约（`examples/hdl_contract_proof.typort`）

- `contractMux2`（`when sel { y := a } otherwise { y := b }`，raw hBits 8 的 mux2）：
  `Mux2Contract(core, env) := Eq (coreOut[hBits 8] core env "y") (Some (hvalMuxBool[hBits 8] (env hBool "sel") (env (hBits 8) "a") (env (hBits 8) "b")))`；
  `mux2Satisfies(env: CoreEnv): Mux2Contract mux2Core env = rfl` → `mux2Verified : Verified[Mux2Contract]`。
- `contractArith8`（`y := a + b`、`an := a & b`、`lt := a < b`）：
  `Arith8Y/An/Lt` 各自 `Eq (coreOut...) (Some (ubinVal/ucmpVal...))`，`Arith8Contract = Tuple3[...]`；
  `arith8Satisfies(env) = (rfl, rfl, rfl)` → `arith8Verified : Verified[Arith8Contract]`。
- 覆盖 `mux2_lowers` / `arith8_lowers` 两条 `true` rfl 与泛型 `verifiedProofUse` 下游投影；打印 `contract: Verified mux2 + arith8`。
- 独立测试 `tests/hdl_contract_proof_tests.rs`：L13a full-prelude 成功且输出含 marker / 2 条 true rfl；L13a Backend 无 ERROR（Reference 循环已移除，见 §22）。

### 21.3 后续（S3-B / S3-C 已落地，见 §23 / §25；以下为当初蓝图，留档）

1. **层次实例核心**：`CoreDef/CombCore` 要从 `hdl-core-sem` 上移到 `hdl-core`（在 `CoreCtl` 之前），`CombCore` 加 `insts`，
   `CoreConn` + `eInstOut` + `coreInstEnv`/`coreEvalExpr` 子实例 denotation，校验 `coreInstsWellFormed`/`coreInstRefsOK`/`coreAcyclicInst`；
2. **builder 钩子**：`module` macro 两个 typort arm 的 `_res` 传给 `mkInstanceIfParentCore`，`coreRecordStmt` 记录 `u.port := rhs` 为 `CoreConn`、
   并支持 `subSignal` 作为 RHS 的 `eInstOut`（`toCore` 失败后按 `subSignal` 查 `hTypeDecEq`）；blackbox/compat arm 不动；
3. **安全网**：现有 `lowerTopTree` 对『有实例但未连接/未读取』的模块仍返回 Some；S3-C 后应收紧为 None（实例计数与连接校验）；
4. S3-D（已落地，见 §26）：让 `u.y` 进入 typed 算子（`toCoreBitsOp` 等加 `subSignal` 分支）并扩展 refs 校验；
5. 可选端口级量化 `HVals`（probe3 已通过），env-level 先行；
6. 参数化实例/生成器仍受冻结宽度问题限制。

---

## 22. 测试口径统一：全部用 L13a 编译器（2026-12-20）

此前部分回归同时跑 `Engine::Reference`（L13 参考版）或 CLI `typort check`（固定 Reference），主例子 gate 也是
`l13_twin_examples_gate`（Reference vs Twin）。自本节起，**typed-core 的全部验证统一以 L13a 为编译器**：

### 22.1 测试改动

- `tests/hdl_typed_core_tests.rs`：测试名 `*_on_both_engines` → `*_on_l13a`；所有循环改为仅 `Engine::L13a`；
  `parameterized_width_uint_ops_do_not_dangle` 只验证 L13a Backend；
- `tests/hdl_shift_proof_tests.rs`、`tests/hdl_typed_core_edge_tests.rs`、`tests/hdl_typed_core_cirkey_tests.rs`、
  `tests/hdl_contract_proof_tests.rs`：全部测试/子进程断言只创建 `Engine::L13a` Backend（或 `L13a_hybrid::prelude::run_with_full_prelude`），
  不再构造 `Engine::Reference` / `Engine::Twin`；测试注释与名称同步改为 `*_on_l13a`；
- **新增 `tests/hdl_l13a_examples_gate.rs`**：一个 L13a Backend（`load_prelude` 一次）依次处理 4 个 typed-core 示例 + 28 个 `examples/hdl/*.typort`，
  断言每个文件零 ERROR 诊断；实测 **1 passed（32 个示例）**，约 9s。

### 22.2 命令（L13a 为编译器）

```text
# 所有 typed-core 回归（12 测，全部 L13a）
cargo test --test hdl_typed_core_tests --test hdl_shift_proof_tests \
           --test hdl_typed_core_edge_tests --test hdl_typed_core_cirkey_tests \
           --test hdl_contract_proof_tests

# L13a 示例门禁（32 个 examples/*.typort，全部 L13a）
cargo test --test hdl_l13a_examples_gate -- --nocapture

# 需要直接跑 L13a CLI 时（注意 `typort check` 是 Reference，不可用于本口径）
cargo build --features l13a --bin l13a
target/debug/l13a.exe check <file.typort> --full-prelude --json   # 看 verdict == Ok
```

### 22.3 实测结果（2026-12-20）

- 5 个测试套件：`hdl_typed_core_tests`(5)、`hdl_shift_proof_tests`(3)、`hdl_typed_core_edge_tests`(2)、
  `hdl_typed_core_cirkey_tests`(1)、`hdl_contract_proof_tests`(1) → **12 passed, 0 failed**（全部 Engine::L13a；不再跑 Reference）；
- `hdl_l13a_examples_gate` → **1 passed**（32 示例，全部 `Engine::L13a` 无 ERROR）；
- 直接 L13a 二进制复核：`l13a.exe check` 以上 4 个 typed-core 示例 + `examples/hdl/*.typort`（28 个，含 23–27 曾标 REF-FAILED 的）
  `--full-prelude --json`：**32/32 verdict Ok**。

### 22.4 说明

- 文档 §13–§21 及 [hdl-typed-core-engine-issues.md](hdl-typed-core-engine-issues.md) 中出现的 Reference/双引擎语句是当时定位问题（如问题 A 的
  Nat 归一化差异、问题 C 的 Reference dangling panic）的历史记录，保留不改写；它们**不再代表当前测试入口**。
- `typort check`（Reference）只用于历史上的快速诊断；今后提交前以 L13a 测试套件 + L13a examples gate 为准。
- 既有仓库测试 `l13_twin_examples_gate` 仍存在，但它是 Reference/Twin 的旧门禁，不属于 typed-core 的新验证口径。

---

## 23. S3-B 结果（2026-12-20）：层次实例核心数据、denotation 与校验（手工 core）

> 蓝图来自 [hdl-typed-core-contract-design.md](hdl-typed-core-contract-design.md) §3–§4；本切片先做数据/语义/校验，不碰 builder（S3-C 留给下一步）。

### 23.1 核心数据移动与扩展（`hdl-core.typort`）

- `CoreDef` 与 `CombCore` 从 `hdl-core-sem.typort` 上移到 `hdl-core.typort`（`CoreSig` 之后、`CoreBind` 之前）；
  因为 `CoreCtl.insts` 需要引用 `CombCore`，Typort 无前向引用。`CombCore` 新增字段：
  `insts: List[Tuple3[String, CombCore, List[CoreConn]]]`（实例名、子 core 值快照、子输入连接列表）。
- 新增 `struct CoreConn { port: String; value: CoreBox }`。
- `CoreCtl` 新增 `insts` 字段（S3-C builder 会填充；当前 builder 路径恒为 `lnil`），11 处 `CoreCtl.mk` 补参数；
  `CombCore.mk` 调用点（`lowerValidatedCore`、`examples/hdl_typed_core.typort`、`examples/hdl_contract_proof.typort`）补 `lnil`。
- `TExpr` 新增 `eInstOut[t: HType](inst: String, port: String) -> TExpr t`；
  - `cirEval`：无 core 上下文时按合成名 `inst_port` 从 env 查值（不静默返回 0）；
  - `cirVL`：打印 `inst_port`（对齐旧 Verilog `subSignal` 的 `inst_signal` 形状）；
  - `cirKey`：`IO(inst,port)`；`cirReads`：把 `inst_port` 进读取表（现有 hdl-check 路径）。

### 23.2 Denotation：单一递归 query 打破互递归（`hdl-core-sem.typort`）

- 直接互递归顺序不可定义（`coreEvalExpr → coreInstOut → coreInstEnv → coreEvalExpr`），因此引入：
  - `enum CoreQuery(t: HType) { qExpr[t](e); qOut[t](name) }`（构造子的 GADT 索引参数必须写成 `[t: HType]`）；
  - `def CoreExprEval: Type 0 = (t: HType) -> CombCore -> CoreEnv -> TExpr t -> HVal t`；
  - `coreInstEnvWith(parent, env, ci, evalFn)`（以及 `coreConnEval` helper）：按子 sig 方向构造子 env；
    `dIn` 找连接并用 `hTypeDecEq`/`castHVal` 对齐类型，`dOut/dInternal` 回落父 env；
  - `//#[trusted] def coreEvalQuery[t](core, env, q)`：单一自递归函数；`qExpr` 处理全部 TExpr 构造子，
    `eInstOut` 查 `coreInstFind(core.insts, inst)` 得到 `ci`，用 `coreInstEnvWith core env ci (递归 lambda)` 得到子 env，
    再 `coreEvalQuery ci._2 childEnv (qOut port)`；`qOut` 按 `coreFindDef` 找 def 并 cast 求值；
  - `coreEvalExpr` 保留原签名（`coreEvalQuery core ext (qExpr e)` 的薄 wrapper），现有 `coreOut/coreOutBits...` 不变；
  - 公开给证明复合的 helper：`coreInstEnv`（按 `ci`）、`coreInstEnvByName(parent,env,inst)`、`coreInstOut[t](parent,env,inst,port)`。
- `src/L13_namespace/elaboration.rs` 的 Reference `TERMINATION_ALLOWLIST` 增加 `coreEvalQuery`（保留 `coreEvalExpr`）。
- 正确性依赖校验拒绝实例环；`coreAcyclicInst` 等见下节。

### 23.3 校验扩展

- **单趟事实 walker**：`CoreExprFacts { instOK; hasInstOut; instNames; varNames }` + `coreExprFacts[t](core,e)`：
  - `eInstOut` 必须找到实例、子 sig 为 `dOut` 且 `hTypeDecEq sig.ty t` 通过（`instOK`）；记录实例名；
  - `eVar` 收集名字；其它构造子结构合并（`&&/||`/list_append）；
- `lowerValidatedCore(name, sigs, defs, insts)` 现依次检查：sig 良构、def 良构/类型对齐、
  `coreDefsRefsDeclared`（所有 `eVar` 必须是声明 sig 或 def target；堵住 `probe-ghost` 缺口）、
  `coreDefsInstOK`（全部 `eInstOut` 合法）、`coreInstsWellFormed`、`coreAcyclicC`；
- `coreInstsWellFormed`：实例名唯一（`coreInstNameCount == succ zero`）、子 core 基础检查（sigs/defs 良构与类型对齐，
  不递归校验孙实例——builder 产生的子 core 已经过 `lowerValidatedCore`，手搭测试用真实 leaf core）、
  每个子 `dIn` 恰好一条连接且 `conn.value.ty` 与 sig.ty 匹配、连接表达式不含 `eInstOut` 且变量名在父声明（sig 或 def target）；
  每个 conn 的 port 必须是子 `dIn`；重复连接/缺连接/错类型/错 port 全部拒绝；
- `coreAcyclicC`：对 def 的待查集合 = 直接 `eVar` 读取 ∪ 该 def 中 `eInstOut` 所引用实例的**全部连接表达式读取**
  （保守超近似：任一子输出可能依赖所有输入）；展开 def 时用同样公式，fuel = def 数 + 1；
  这样 `x := u.y` 且 `u.a` 由 `x` 驱动 → 环被拒。
- 第 9 项安全网（instance 计数 = insts 长度）留到 S3-C 与 builder hook 一起；当前非 hook 路径的 `instance` 节点仍不被 S3-B 涉及。

### 23.4 手工层次 core 示例/测试（`examples/hdl_hierarchy_core.typort`、`tests/hdl_hierarchy_core_tests.rs`）

- leaf：真实 module `hierLeafMux2` 经 `lowerTopTree` 得 `leafCore`；`LeafContract` 用 `hvalMuxBool2` 写 env-level 规格，
  `leafSatisfies(env) = rfl`，`leafVerified : Verified[LeafContract]`；
- parent（手搭）：sigs `a,b: hBits8 dIn, sel: hBool dIn, y: hBits8 dOut`；defs `y ↦ eInstOut hBits8 "u" "y"`；
  insts `u ↦ (leafCore, [a↦eVar a, b↦eVar b, sel↦eVar sel])`；`lowerValidatedCore "hierTop" ...` `Some`；
  `hier_ok : Eq (isSomeCore hierOption) true = rfl`；
- 复合证明：`hierSatisfies(env) : HierContract hierCore env = leafSatisfies (coreInstEnvByName hierCore env "u")`
  （直接在父 env 导出的子 env 上应用子合同；`hierVerified`；另有 `hierRfl` 验证定义性 denotation）；
- 负例 4 条均 `Eq ... false = rfl`：缺 `u.sel` 连接；`u.a` 连接 Bool 错类型；`eInstOut` 指向子非 out 端口 `a`；
  `x := u.y` 且 `u.a := x` 的实例依赖环；
- `tests/hdl_hierarchy_core_tests.rs`（L13a only）：full-prelude 成功、2 个 true refl + 4 个 false refl、L13a Backend 无 ERROR。

### 23.5 残余限制

- **S3-C 未做**：module macro 的 `_res` hook、`mkInstanceIfParentCore`、`coreRecordStmt` 记录父子连接/读输出、instance 计数安全网尚未落地；
  因此真实源代码层次模块仍不会自动进入 typed core（手搭 core 测试通过）。
- 子 core 的校验只做基础 sig/def 检查，不递归校验子 core 内部实例；builder 路径的子 core 来自已验证 `lowerTopTree`。
- `coreAcyclicC` 保守近似：子输出按所有输入依赖处理，可能拒绝实际无环的跨实例反馈（返回 None，不会错证）。
- `cirReads` 对 `eInstOut` 用合成名 `inst_port`，后续 S3-C 接入 hdl-check read-set 时需确认不产生假警告/错误。
- 测试继续统一 L13a（§22）；手工 core 例子不含 Reference 验证。

---

## 24. 统一两类 module 写法的实例端口句柄（S3-C 前置修复，2026-12-21）

### 24.1 问题

`module` 宏有两/三套写法：
- **头部件式**（端口写在 `{` 前）：`module m[w: Nat] input a = UInt[w] ... { ... }`。既有 module 宏 arm 直接捕获端口组，
  先用 `createPortExpr`/`createBoolPortExpr` 等建真实端口信号，body 之后再用**同名** `let a = UInt.mk(None, subSignal(bn.name, "a"))`
  字段覆盖（header arms 注释里的 "Ports are declared TWICE"）。因此实例上 `u.a` 是 `subSignal(实例名, "a")` 句柄。
- **内联式**（端口写在 `{` 内）：`module m[w: Nat] { input a = UInt[w] ... }`。以前只由普通 body `Expr` 宏的
  `input $x = UInt[$w] => let x = newUIntInput(w)` 等 arms 展开，生成的是**子模块自己的端口对象**，没有子实例
  `subSignal` 同名覆盖字段。父模块写 `u.a := a` 时取到的仍是子模块端口自己的 `createInWidth("a")` 表达式，结果
  Verilog 生成 `assign a = a`，hdl-check 报 HDL022（端口未连接）/HDL023（驱动自己的 input）。
- 之前手工 core 测试用的 `hierLeafMux2` 恰是内联式，但不实例化它，所以未暴露；09-hierarchy 的 `myAdder` 用头部件式所以能正常连接。

### 24.2 修复：递归扫描 Expr 展开后的 body，为任意位置的内联端口补 subSignal 字段

**不再用有限的“前导端口连续 run”槽位 pattern。** 新的做法分成两层：

1. 在 `macro_rules module` 前面定义递归宏 `module_inline_body`。两个内联 arm（cd 在前，普通在后）捕获整段
   `{ $($body: Expr)* }`，这是与既有 plain header arm 相同的 body 捕获方式：`Expr` 宏先把内联端口声明展开为
   `let a: UInt[8] = newUIntInput(8);` 等 typed-let 语句。arm 的 transcriber 不再把 class 写在同层，而是发出
   `module_inline_body { $name ; [ class ... impl Module 的前缀 ] [ prologue字段 ] [ ] [ ] ; body... }`，由声明级的
   `p_top` 递归调用 helper（class body 里不能直接放裸宏调用）。
2. `module_inline_body` 递归处理 **整个** 展开后 body（不是只吃前导端口）：
   - 20 个 specific arms 匹配 `Expr` 宏现有端口工厂的展开形态：
     `new{Bits,UInt,SInt}{Input,Output,InOut}`、`new{Bits,UInt,SInt}OutReg[InitNat]`、
     `newBool{Input,Output,InOut,OutReg,OutRegInitNat}`（带 `init` 的参数原样保留在重建的声明里）；
   - 匹配到的端口语句原样留进 body 累积列表，并在 alias 累积列表追加
     `let x: T[w] = T.mk(None, subSignal(bn.name, stringify x));`（Bool 对应 `Bool.mk`）；
   - 任何非端口语句只进 body 列表（generic `$head: stmt` arm）；
   - 空 rest arm 发出 `class prefix { prologue; body; _res/restore/mkInstanceIfParent; aliases; def tree }`。
   扫描器不要求端口语句必须在开头：它们可以穿插在 `let`/`reg`/其他语句之间，数量不限，顺序保留。内部 `reg` 的
   展开是 `new*Reg*` 而不是 `new*Input/Output/InOut/OutReg*`，所以不会被误抓成端口。
3. 为此给 L13a 与 Reference 两套 macro parser 的 `MacroFragment` 各加了两个 fragment（twin 同步）：
   - `tt`：单个 token tree；遇到成对括号组时按平衡组整体消费，遇到孤立右分隔符则失败——所以
     `[ $($xs:tt)* ]` 会在 `]` 前停下，可用来承载 body/alias/前缀 token 列表（Typort 是扁平 token 流）。
   - `stmt`：一条已展开顶层语句（消费到括号深度 0 的 `;`），遇到深度 0 的右分隔符在消费前停下——所以
     `... $($rest:stmt)* }` 的终止 `}` 能正确匹配。它**不重新跑 Expr 宏**（展开后的 typed let 会被 Expr 的普通 let arm
     当 wire 重写，不能再次展开），只做 token 级切分。
4. token 列表经 `$()` 转写时，每个 bracketed 列表是单独的宏转写 repetition 单元（Typort 的 Group 长度对齐规则要求
   不同长度的 metavariable 不能挤在同一 group 中）；prologue 字段截入列表后换行会被 Many0 吃掉，所以在内联 arm 的
   prologue 每句补了 `;` 作分隔（旧 header arms 的其余内容未改）。

**关键实现坑（已由修复固化）**：macro 模式的 typed-let 要写 `let $x: ident : UInt[$w: raw] = ...`——
直接写 `$x: UInt` 会被 macro parser 当成名为 `UInt` 的 fragment 而不是“ident 后跟字面 colon”，全部端口 arm 都匹配不上。

### 24.3 现在的边界

- **位置/数量限制已去掉**：不需要 leading，也不再有 12 槽/方向类别 run 上限；任意数量、任意穿插位置的内联 port
  声明都走同一递归 scanner（`examples/hdl_inline_hierarchy.typort` 新增了 ports 穿插在 `let` 之间的回归）。
- scanner 的 specific arms 绑定的是 `Expr` 宏**当前**的 20 个端口工厂展开形态。以后若给 `Expr` 新增端口工厂或改变其
  展开文本，必须同步在 `module_inline_body` 加对应 arm（否则该新形态不会获得 alias 字段；既有形态不受影响）。
  旧 `Boolean` 错误 arm / 自定义非法类型的 port 本来就让 elaboration 失败，不参与 alias。
- `tt`/`stmt` 是给 macro-internal 使用的解析 fragment，在 L13a 和 Reference 的 `parser/macros.rs` + `parser/mod.rs`
  (fragment 名映射) 同时落地；L13a-only 门禁仍全绿。
- 验证仍全走 L13a：新 `tests/hdl_inline_hierarchy_tests.rs` 断言 inline / output-reg / 非前导穿插端口三种实例连接，
  并断言无 HDL022/HDL023/`assign a = a;`；`hdl_l13a_examples_gate` 仍覆盖 34 个示例；全部 15 个测试通过。

---

## 25. S3-C 结果（2026-12-21）：真实 module builder 接入层次 typed core

> 蓝图见 [hdl-typed-core-contract-design.md](hdl-typed-core-contract-design.md) §3.2–§3.3、§S3-C。

### 25.1 builder 钩子：module macro 正常 arm 传 `_res`

- `hdl-macros.typort` 三个正常 arm 的 `mkInstanceIfParent(bn.name, stringify $name)` 改为
  `mkInstanceIfParentCore(bn.name, stringify $name, _res)`：inline 递归 scanner 的 base arm，以及 header 的
  cd / plain 两个 arm。blackbox / Verilog-compat arm 保持旧 `mkInstanceIfParent` 不动（其 `_res` 不能证）。
- `hdl-core-sem.typort`（`lowerTopTree` 之后）新增 `mkInstanceIfParentCore(instName, moduleName, t: ModuleTree)`：
  1. 先照旧 `change_mutable("ModuleTree", addInstanceIfParent …)` 把 `instance` 节点记进父树；
  2. `lowerTopTree t`（子模块自己的 create-time `_res` 快照）→ `Some(child)` 时经 `updateCoreCtl` 把
     `Tuple3.mk(instName, child, lnil)` 追加到父 `CoreCtl.insts`；`None` 或同名实例已存在 → `coreUnsupported`。

**关键教训（`ModuleRegistry` 陷阱，别再用它做这个查询）**：prelude 装载后 `ModuleRegistry` 里已经有一条声明期
构造的污染条目（其 `name` 是 open level-0 值）。任何对它 `.name` 的强制（哈希/str_eq/打印）都会在 `quote` 时触发
`lvl2ix: Lvl(0) out of range`；hook 里即使不炸，模块的 `supported` 也会因 `coreRegistryChild` 走 None 分支而变 false。
所以**不要**从 `ModuleRegistry` 反查子 core，直接把子模块自己的 `_res` 值传进钩子。

### 25.2 `coreRecordStmt` 的层次记录（`hdl-core.typort`）

- `struct CoreConn { port: String; value: CoreBox }` 已有（S3-B）；新增 helpers：
  `coreCtlInstFind` / `coreCtlConnExists` / `coreCtlInstSetConns` / `coreInstOutAt[t]`。
- `coreRecordStmt` 的 `assign(lhs, rhs)`：
  - `lhs` 是 `subSignal(inst, port)` → `coreRecordConn c inst port rhs`：只允许 `c.frames == lnil`（when 内连接 →
    `coreUnsupported`）；实例必须在 `c.insts`；子 sig 必须在且 `dir == dIn`；同 port 重复连接 → unsupported；
    `toCore[csig.ty] rhs` 必须 `Some x`，然后 `CoreConn.mk(port, corePack[csig.ty] x)` 追加进该实例 conns（不 last-wins）。
  - 其他 lhs：照旧按信号名找到 sig 再 `toCore`；`toCore` 失败时再试 `coreSubSignalOut[sig.ty] c rhs`：
    `rhs == subSignal(inst, port)` 查子 sig 必须 `dOut`、`hTypeDecEq` 为 yes（`castTExpr[childTy, sig.ty]`）
    → 绑定 `eInstOut[hBits…] inst port`。S3-C 时只在直接赋值层兜底；S3-D（§26）后算子也支持子输出。
- `coreRecordStmt` 的其它构造子分支未变（`regAssign*` / non-assign 照旧 unsupported）。

### 25.3 `lowerCombCore` 的 instance 计数安全网

`coreVecInstanceCount(md.expr)` 数 `Vec[Expr]` 里的 `instance(_,_)` 节点；`coreInstListLen(md.core.insts)`；
两者 `natDecEq` 不等 → `None`。所以「实例存在但没 hook 上」（如 blackbox/compat 的旧 path、`instanceWithPorts`）
不再偷偷 Some。实现挂在 `lowerCombCore` 的 `frames == lnil` 分支里，在 `lowerValidatedCore` 之前。

### 25.4 无环校验的 fuel bug 修复（`coreAcyclicC` 重写）

原 `coreReachesC` 每走到一个 pending 名字就扣 1 fuel（包括「不是 def 名的普通输入读」）。builder 的 `eInstOut`
pending 集是「该实例的全部 conn 读」= `[sel, b, y]`，`fuel = succ(#defs) = 2` 在第 3 个名字 y（target）前就耗尽了，
导致 `y := u.y; u.a := y` 这种环被**误放行**（`lowerTopTree` 返回 Some，而 hdl-check 已报 HDL031）。

改为**分轮闭包**：`coreReachClosure(core, defs, names, fuel)` 每轮做 `coreExpandNames`（把每个名字若是 def target
就并上 `corePendingOf(def.rhs)`），`fuel` 只按轮数扣（= `succ(#defs)`，足够覆盖所有简单环）；`coreNameIn` 判断
target 是否在闭包里。旧 `coreReachesC` 删除。`corePendingOf` 不变（`coreExprFacts` 的 eVar reads ∪ eInstOut 实例的
`coreConnReads`，对 conn 表达式用 `cirReads`）。

### 25.5 示例与测试（L13a only）

- 新 [examples/hdl_hierarchy_builder.typort](examples/hdl_hierarchy_builder.typort)：
  - inline 子 `builderChildMux2`（mux2）→ `childBuilt`/`child_lowers`（true rfl）；
  - 源码层次 `builderTop`：`let u = builderChildMux2.create; u.a := a; u.b := b; u.sel := sel; y := u.y` → `top_lowers`；
    `TopContract`/`topSatisfies(env) = childSatisfies (coreInstEnvByName topCore env "u")`，`topVerified`；
  - 负例（`rfl` 证 `false`）：`builderBadMissing`（缺 `u.sel`）、`builderBadDup`（`u.a` 重复连接）、
    `builderCycle`（`u.a := y` + `y := u.y`）、`builderOpRhs`（S3-C 时是负例，S3-D 已改成正例 `builderOpTop`）；
  - header-style 参数化子 `headerChildMux2[w: Nat]`（`create[8]`）→ `headerChild_lowers`；`headerTop` → `headerTop_lowers`。
- 新 [tests/hdl_hierarchy_builder_tests.rs](tests/hdl_hierarchy_builder_tests.rs)：L13a full-prelude 输出含
  `hierarchy builder ok`、≥4 true rfl、≥4 false rfl；L13a Backend 无 ERROR。
- `hdl_l13a_examples_gate` 加入该示例 → 共 35 个示例；全部 L13a suites 16 个测试通过。

### 25.6 残余

- S3-C 时「实例输出进 typed 算子」仍 None ⇒ 已在 S3-D（§26）支持。
- `when` 内连接仍 unsupported（`c.frames` 非空直接 coreUnsupported）；when 内读子输出（`y := u.y`）可。
- 子核心来自 `_res` 的 `lowerTopTree`：若子 module 本身 unsupported / 未连接，父也 unsupported（计数网 + 连接校验）。
- 无环闭包 `fuel = succ (#defs)`：只看简单环（长度 ≤ defs），这是求解「target 是否可达」的完备判定式（不追踪 visited
  的重复展开会稍慢；但例子模块规模下无碍：gate 12.4s 左右，比修复前 +1s）。
- `ModuleRegistry` 的 prelude 污染条目仍在（未修）；本切片不再读它。若将来要用它，先修它的装载期条目来源。

---

## 26. S3-D 结果（2026-12-21）：实例输出进入 typed 算子

### 26.1 改动

- `hdl-core.typort` 的三个算子转换器加 `case subSignal(inst, port) => Some (eInstOut inst port)`：
  - `toCoreBitsOp[w]`（UInt/Bits 算术、位运算、比较、位选/切片/拼接/resize/移位、Cat 等）；
  - `toCoreSIntOp[w]`（SInt 移位等）；
  - `toCoreBool`（Bool 逻辑与比较）。
- `toCore` 严格赋值转换器（用于 `y := rhs` 的 width-checked 路径）保持原样：
  直接赋值 `y := u.y` 仍由 S3-C 的 `coreSubSignalOut` 兜底（先 `hTypeDecEq` 再 cast）；
  strict 路径不加 subSignal 是因为 core 里 UInt/Bool 端口信号类型是 `hBits w`/`hBool`（不是 `hUInt w`），
  由算子转换器（它已经知道 wrapper 的 `w`）造 `eInstOut` 才是正确 kind。
- 算子转换失败仍保留 legacy binary/unary 节点（不新增报错）。

### 26.2 安全性：已有 `coreDefsInstOK` 覆盖新 eInstOut

算子产生的 `eInstOut` 会出现在 defs 的 `rhs` 里。`lowerValidatedCore` 的 `coreDefsInstOK` → `coreExprFacts` 的
`eInstOut(inst, port)` arm 会检查：`coreInstFind core.insts inst` 存在、child sig 存在且 `dir == dOut`、
`hTypeDecEq sig.ty t` 为 yes（自然包含宽度对齐）。因此不需要再写一份 refs 遍历；本切片用**锻造宽度**负例验证：
`def forgedWide: UInt[16] = UInt.mk(None, subSignal("u","y"))` 强行把 8-bit 子输出包成 16-bit wrapper，
`z := forgedWide + forgedWide` 让 `toCoreBitsOp[16]` 造出 `eInstOut[hBits 16]`，`hTypeDecEq (hBits 8) (hBits 16)`
失败 → `isSomeCoreB (lowerTopTree ...) = false`（`builderBadOpWidth_ok`）。

### 26.3 例子/测试

`examples/hdl_hierarchy_builder.typort` 扩展：
- `builderOpTop`（S3-D 正例）：`sum := u.y + b`、`band := u.y & u.y`、`lt := u.y < b` → `builderOp_lowers = true`；
- Bool 路径：`builderBoolChild`（`x && y`）→ `builderBoolChild_lowers`；`builderBoolOpTop`（`v.z && x`）→ `builderBoolOp_lowers`；
- SInt 路径：`builderSIntChild`（`y := a`）→ `builderSIntChild_lowers`；`builderSIntOpTop`（`v.y >> 1`）→ `builderSIntOp_lowers`；
- 宽度型错负例 `builderBadOpWidth` → `badOpWidth_ok = false`；原 `builderOpRhs` 负例删除（S3-D 改成正例）。
- `tests/hdl_hierarchy_builder_tests.rs` 更新计数断言：输出至少 7 个 true rfl、4 个 false rfl（连同前序 proof）。
- `hdl_l13a_examples_gate` 仍 35 个示例；全部 16 个 L13a 测试通过。

### 26.4 发现并在 §27 修复的边界

`u.y + 1` 这类 **Nat 字面量**右操作数在 S3-D 时走 `Add[Nat, UInt[width]]` 的 `this + that.into`，会留下
一个宽度元变量未解（报错目标里可见 `?NNN` / `hBits ?NNN`）。S3-D 的测试因此曾用同宽 UInt 变量作右操作数。
该问题已在 §27 通过把 Nat 加减改为直接 `tcoreUBin[width] … (literal(that)) …` 修复；`u.y + 1` 现在是正例。

### 26.5 文档/提交

- 本文件 §26；commit 文案见 git 历史。

---

## 27. S4 数值算子切片（2026-12-21）：跨宽 `*`、`expand`、Nat 字面量修复；`+^-^` 调查

### 27.1 hdl-ops 改动

- **跨宽 UInt `*`**：`Mul[UInt[width1], UInt[width1+width2]] for UInt[width2]` 改为
  两侧先 `tcoreUResize` 到结果宽度 `width1+width2`，再 `tcoreUBin[width1+width2] … ubMul`。
  低 `width1+width2` 位的零扩展乘积 = 完整和宽度积。
- **`UInt.expand`**：改为 `UInt.mk(None, tcoreCatBoolBits[width] (literal(0)) this.expr)`（原 legacy `binary(0 ## this)`）。
- **Nat 字面量修复**：`Add[Nat, UInt[width]]` / `Sub[Nat, UInt[width]]` 不再是 `this + that.into`，
  改为 `tcoreUBin[width] this.expr (literal(that)) ubAdd/ubSub`。原来 `that.into` 会给 Nat→UInt 的
  `Into` 选择留一个未解宽度元变量（报错目标里 `?NNN` / `hBits ?NNN`），使 `u.y + 1` 无法 `rfl` 证明；
  现在与 `Compare/Equal/Mul[Nat,UInt]` 的 `literal(that)` 直传一致。`generator` 中 `u.y + 1` 已改回正例。

### 27.2 `+^` / `-^`：本轮没有迁入 typed core（诚实记录）

- 试过直接 `tcoreUBin[width+1] (tcoreCatBoolBits[width] (literal(0)) this.expr) … ubAdd`：
  `tcoreCatBoolBits[width]` 的 `eConcat` 类型索引是 `1 + width`，而 `UInt[width+1]` 期望 `width+1`；
  具体宽度（8→9）没问题，但参数化 `width` 下 `1+width` 不 definitionally 等于 `width+1`，`13-adder-tree` 的
  `adder_tree_step[width,len]` 在 elaboration/quote 时触发 `lvl2ix`。
- 试过把 `tcoreCatBoolBits` 的 pack 索引改成 `r+1`（并用 `add_comm r 1` cast）以及 wrapper 写法
  `(Bool.mk(None,literal(0)) ## this) + …`：前者同样让 `13-adder-tree` 的 `widenOne[width]` 路径 `lvl2ix`；
  后者在 hdl-ops 的该位置由于 Cat 定义/解析顺序报 `Bool has no field ##`。
- 结论：**`+^`/`-^` 保持 legacy**，本轮不宣称它们进入 verified typed subset；待后续用无 cast 的宽度对齐方式解决
  （或者为 carry 操作设计显式节点）。

### 27.3 新例子/测试

- 新 [examples/hdl_uint_more.typort](examples/hdl_uint_more.typort)：module `uintMore8` 输出
  `a * b`（UInt16 cross-width）、`a.expand`（UInt9）、`a + 1`、`a - 1`（UInt8）；`uintMore_lowers = rfl`。
- 新 [tests/hdl_uint_more_tests.rs](tests/hdl_uint_more_tests.rs)：L13a full-prelude 中 marker+true rfl，L13a Backend 无 ERROR。
- `hdl_hierarchy_builder.typort` 的 `builderOpTop.sum := u.y + 1` 恢复为设计原句（Nat 字面量问题已修）。
- `hdl_l13a_examples_gate` 加入 `hdl_uint_more` → **36 个示例**。
- 全套 L13a：**10 个 suite、17 个测试通过**。

### 27.4 仍然待做

- `UInt / %` 未 typed；`+^ -^`（见 §27.2）未 typed。
- `SInt` 的 P0 节点族（`eSIntNot/Neg/Bin/Cmp/Resize` 等）未实现；设计见 `docs/hdl-typed-core-sint-design.md`。
- kind cast、rotate、SInt Cat/resize 等仍 legacy；参数化 `∀w` 证明与时序核心未开始。

---

## 28. SInt P0 切片（2026-12-21）：有符号节点族与 `hdl-ops` 迁移

按 [hdl-typed-core-sint-design.md](hdl-typed-core-sint-design.md) §2–§4.1 的最小清单（先不含 Div/Rem/cast）：

### 28.1 新核心节点（`hdl-core.typort`）

- 新增 `SBinOp { sbAdd sbSub sbMul sbAnd sbOr sbXor }`、`SCmpOp { scLt scLe scGt scGe }`、
  内部 `Cmp { cLt cEq cGt }`；
- `TExpr` 增加 `hSInt w` 索引的专属节点：
  - `eSIntNot[w]`、`eSIntNeg[w]`、`eSIntBin[w](op,a,b)` → `TExpr (hSInt w)`；
  - `eSIntCmp[w](op,a,b)` → `TExpr hBool`；
  - `eSIntResize[w](a, w2)` → `TExpr (hSInt w2)`。
- 结构语义（不经过 Nat 比较/减法）：
  - `bitsCmp`（从 MSB 尾巴递归的 `Cmp`）、`bitCmp1`、`bitsMsb`、`flipMsb`、`scmpCmp`、`scmpBool`；
    有符号序 = 翻转符号位后的无符号序；
  - `signFill` + `resizeSBits`（按 w2 结构消费，w2>w 时补符号位，w2<=w 取低位）；
  - `sbinBits`（add/sub 复用 `bitsAdd/bitsSub`，位运算复用 `bitsAnd/Or/Xor`，mul 暂用 `bitsToNat` 乘法）、
    `snegBits = bitsSub zeros x`；HVal 包装 `sbinVal/scmpVal/snegVal/snotVal/sresizeVal`；
  - `sbinOpStr`/`scmpOpStr`。
- 所有 TExpr 消费面补 arm：`cirEval`、`cirVL`、`cirKey`（key 带 op 标签：`SB[...]`, `SC[...]`, `SR(a,w2)` 等）、
  `cirReads`、`coreExprFacts`（递归 a/b）、`coreEvalQuery`（新节点 denotation）。
  `cirVL` 对 `eSIntCmp` 两侧打 `$signed(...)`，`eSIntResize` 打 `$signed(...)`，避免混签比较/扩展隐患。

### 28.2 hdl-ops 迁移（SInt P0；失败保留 legacy）

新增 `tcoreSIntNot/Neg/Bin/Cmp/Resize`（全部走 `toCoreSIntOp[w]`、不做 width natDecEq）：
- `+` / `-`：SInt/SInt 与 SInt/Nat（Nat 形式改为直接 `literal(that)`，避免 `.into` 宽度元变量）；
- bitwise `not` / `&` / `|` / `^`；
- `neg`；
- 四个比较 `< <= > >=`（SInt/SInt 与 SInt/Nat 两种，全部走 `tcoreSIntCmp`）；
- `SInt.resize`（改走 `tcoreSIntResize`，不再纯重标）。

### 28.3 例子/测试

- 新 [examples/hdl_sint_ops.typort](examples/hdl_sint_ops.typort)：module `sintOps8` 覆盖
  `+ - & | ^ ~ neg < <= > >= a < 1 a.resize[16] a + 1`，`sintOps_lowers = rfl`；
- 新 [tests/hdl_sint_ops_tests.rs](tests/hdl_sint_ops_tests.rs)：L13a full-prelude + Backend 无 ERROR；
- gate 加入 → **37 个示例**；全套 L13a：**11 个 suite、18 个测试通过**。

### 28.4 本轮未做（SInt 剩余）

- `SInt *`（同宽 Nat 与跨宽 SInt/SInt）未迁 typed（仍 legacy）；
- `SInt +^/-^`、`/ %`、`SInt.slice/Cat/abs/expand`等 kind cast 均仍 legacy（见 sint design §4.2）；
- `eSIntDiv/eSIntRem/eBitsToSInt/eSIntToBits` 节点未加；`hUInt` 仍休眠 kind；
- 本 slice 的测试验证 lowering（structural validation）与消费者可编译，未新增端到端 SInt 行为 rfl 契约；
  语义 helper 照设计 probe 的已验证定义写入。

---

## 29. SInt 算术补齐（2026-12-21）：`*`、`+^/-^`、`expand`

- `SInt * Nat`：`tcoreSIntBin[width] this.expr (literal(that)) sbMul`；
- 跨宽 `SInt[width1] * SInt[width2] → SInt[width1+width2]`：两侧 `tcoreSIntResize` 到 `width1+width2` 再 `tcoreSIntBin … sbMul`；
- `SInt +^` / `-^`：两侧 `tcoreSIntResize[width, width+1]` 符号扩宽后，`tcoreSIntBin[width+1] … sbAdd/sbSub`。
  因为 `eSIntResize` 的结果索引就是显式的 `w2`（不用 `1 + width` 的 concat 索引），参数化宽度下也没有 UInt `+^` 的 defeq 问题；
- `SInt.expand`：改走 `tcoreSIntResize[width, width+1] this.expr`；
- `examples/hdl_sint_ops.typort` 增补 `a * 2`、`a * b`（SInt16）、`a +^ b`、`a -^ b`、`a.expand`（SInt9）；
  lower proof 仍通过；全部 11 suite / 18 tests / gate 37 示例通过。

残余：`SInt / %`、slice/Cat/abs、kind cast 仍 legacy；SInt 行为 rfl 契约尚未新增。

---

## 30. SInt 行为级契约（2026-12-21）：rfl 证明 builder 输出与结构语义一致

按 [hdl-typed-core-sint-design.md](hdl-typed-core-sint-design.md) §7 草案落地新的行为级合同（不只 lowering）：

- 新 [examples/hdl_sint_proof.typort](examples/hdl_sint_proof.typort)：
  - `sintArith8`：`sum := a + b`、`diff := a - b`、`band := a & b`、`bor := a | b`、`bxor := a ^ b`、
    `bnot := ~a`、`yneg := a.neg`；每个输出用 `Eq (builtOutSIntN[8] … "sum") (sbinBits sbAdd a b)` 形式的
    `rfl` 证明（7 条）；`sintArith8_lowers = rfl`；
  - `sintCmp4`：`lt/le/gt/ge := a < b` 等 4 个布尔输出，各自 `Eq (builtOutBoolP … ) (scmpBool[4] scX a b)` rfl
    （4 条）；`sintCmp4_lowers = rfl`；
  - `sintResize4to8`：`z := a.resize[8]`（符号扩展）与 `t := a.resize[3]`（截断）各一条
    `Eq … (resizeSBits a 8/3) = rfl`（2 条）；`sintResize4to8_lowers = rfl`。
  - helper：`coreOutSIntN[w]`（`coreOut[hSInt w]` 的 Vec 投影，无值→zeros）、`builtOutSIntN`/`builtOutBoolP`
    （Option 包装投影）、`coreSInt8Val`/`coreSInt4Val`（`natDecEq` 值注入）。
- 新 [tests/hdl_sint_proof_tests.rs](tests/hdl_sint_proof_tests.rs)：L13a full-prelude marker、≥5 个 Boolean 证明输出、
  ≥9 条 `Eq[Vec[Boolean]]::refl` 输出、L13a Backend 无 ERROR。
- `hdl_l13a_examples_gate` 新增该示例 → **38 个示例**；全套 L13a：**12 个 suite、19 个测试通过**。

这些 rfl 直接验证 `coreEvalQuery` 的 SInt 语义与 `sbinBits/scmpBool/resizeSBits` 一致（含 `neg = 0 - x`、
有符号比较 order、符号扩展）。乘法/移位仍只经 lowering 证明，未新增行为 rfl（乘法走 bitsToNat/nat 乘，仍受问题 A 约束）。

---

## 31. S4 显式转换与 SInt 剩余算子（2026-12-21，casts-slice）

### 31.1 新节点

- `eBitsToSInt[w](a: TExpr (hBits w)) -> TExpr (hSInt w)`、`eSIntToBits[w]` 反向。
- HVal 包装 `bitsToSIntVal` / `sIntToBitsVal`（逐位恒等，只换索引）。
- `cirVL`：`eBitsToSInt` → `$signed(...)`，`eSIntToBits` → 透传；`cirKey` 用 `B2S(...)` / `S2B(...)`；
  `cirEval`/`cirReads`/`coreExprFacts`/`coreEvalQuery` 补 arm。
- emitters：`tcoreBitsToSInt`、`tcoreSIntToBits`、`tcoreBoolToBits`、`tcoreBoolToSInt`、
  `tcoreSIntBitSel`、`tcoreSIntSlice`、`tcoreSIntAbs`、4 个 SInt Cat helper、`tcoreRotateLeft/Right`。

### 31.2 hdl-ops 迁移

- UInt/Bits `.asSInt` → `tcoreBitsToSInt`；SInt `.asBits`/`.asUInt` → `tcoreSIntToBits`；
  Bool 三个 cast → `eWord1`（`.asSInt` 再 `eBitsToSInt`）；
- SInt `msb/lsb/apply/slice`（经 eSIntToBits/eBitSel/eSlice/eBitsToSInt），4 条 SInt Cat，SInt.abs；
- Bits `rotateLeft/rotateRight` → `eShlVar/eShrVar` + `eOr`（保留文本 `(a << sh) | (a >> 5)`）。
- 因 asUInt 变 typed，原 `shiftLegacy8` 的 `sa.asUInt << 1` 不再 fallback；改为 legacy `Expr.mux` 操作数
  (`legacyMuxUInt`) 保持 fallback 例子；测试期望改为 `((sel ? a : b) << 1)`。

### 31.3 新例子/测试

- `examples/hdl_sint_extras.typort`（5 modules：casts / views / Cat / abs / rotate）：5 lowering + 19 Vec 行为 rfl；
- `tests/hdl_sint_extras_tests.rs`（3 测：full-prelude 证明、Backend 零 ERROR、参数化宽度 cast/view 回归）。

### 31.4 诚实边界（含新发现的既有 bug）

- **concat-box 重读 lvl2ix**：任何由 `eConcat` 生成的 tcore box 被 typed 算子重读（`toCoreBitsOp` → `coreBoxAt`）
  会 panic。已在独立 HEAD worktree 复现：`(widenOne a) + b`、`(widenOne a).msb`、`(x ## Bool) + y` 均 lvl2ix；
  `widenOne` 是 Bool ## UInt。这是 baseline 既有潜伏 bug，不是本 slice 引入。
  因此 `UInt +^/-^` 尝试 typed（eConcat + eResize + eUBin 等）依旧撞上 → **回退 legacy**；新增的
  `tcoreUIntCarryBin` 已删。`examples/hdl/13-adder-tree.typort` 的 `widenOne +^` 即此路径。
- `SInt.abs` 一般 neutral-msb 形式是 HVal stuck match，无法与 plain Boolean match 做 rfl，
  只做了 4 条具体真值表 rfl（正 5、`bitsNot(natToBits 5)` 负值、-1、0）。
- `Bool ## SInt` 为对齐 `1+r` ↔ `r+1` 包了一层 `eSIntResize`（具体宽度恒等；打印 `$signed($signed(...))`）。
- 既有 SInt Cat 结果链式再运算同样可能触发 concat-box lvl2ix（只证了直接输出合同）。
- 非 gate 观察：`cargo test --test emit_tests` / `hdl_completion_tests` 在 default Reference 路径有
  STATUS_STACK_OVERFLOW（不是 L13a suite；本 slice 未改这些测试）。

---

## 32. S4 参数化 ∀w 加法器（2026-12-21，param-adder）

- `examples/hdl_param_adder.typort`（新）：
  - `adderCore[w: Nat]: CombCore` 纯生成器（无 module 宏、无 builder 全局）：sigs `a,b:hBits w dIn`、`s:hBits w dOut`；
    `s ↦ eUBin[w](ubAdd, eVar a, eVar b)`（字级 ubAdd）；
  - `adderLitCore[w] a b` 把 a,b 作为 eBitsLit 烘焙进核心；`mux2Core[w]`（eMux）+`mux2Satisfies[w]`。
  - `adderSatisfies[w: Nat](env: CoreEnv): AdderSpec[w] (adderCore[w]) env` 对任意 w / 任意 CoreEnv；
    `adderLit_correct[w] a b : Eq (coreOutBits[w] (adderLitCore[w] a b) envEmpty "s") (bitsAdd a b)`；
  - `adderCore8_valid` / `adderLit8_valid`：w=8 的 lowerValidatedCore = true rfl 与 `bitsToNat (bitsAdd 13 11) = 8`。
- **neutral w 的 wake 技术**：`coreOutBits` 依赖 `natDecEq w w` 卡住，直接 rfl 不行；
  example 里证 `natDecEq_same[n] : Eq (natDecEq n n) (yes rfl)`（归纳 + `cong natDecSucc`）和
  `hTypeDecEqBitsSame(w) : Eq (hTypeDecEq (hBits w) (hBits w)) (yes rfl)`；
  再用 `coreWakeOpt/coreWakeBits` 逐字 mirror coreOutBits 的 Option/Dec match 形状，
  `adderWakeEq` rfl、`adderWakeStep` 用 cong 把 Dec 改写成 yes，yes 分支归约到 ubinVal→bitsAdd，
  `trans` 串联得定理。无 trusted/axiom。
- `tests/hdl_param_adder_tests.rs`（2 测）；gate 加入（现 41 示例）。
- 边界：生成器是字级 eUBin（非 bit-level 行波链）；neutral w 的 lowerValidatedCore 仍 rfl 不行（只证 w=8）；
  显式 a,b 定理用 literal-baked 核心（neutral w 下没法构造 env 的 hBits 分支，问题 B 残余）。

---

## 33. S4 层次契约组合的泛型 helper（2026-12-21，compose-proof）

- `examples/hdl_compose_proof.typort`：
  - `verifiedUse[spec](v: Verified[spec], env: CoreEnv): spec v.core env = v.proof env`；
  - `instLiftSpec(spec, child, inst): CoreSpec` = 在 `coreInstEnvByName parent env inst` 处的子合同；
  - `composeProof` / `composeVerified : Verified[spec] → Verified[instLiftSpec spec v.core inst]`（对任意 spec/parent/inst，
    证明 = `v.proof` 作用于 `coreInstEnvByName`，无 axiom）；
  - 2 层真实 builder 层次：composeLeaf(mux2) → composeMid(u) → composeTop(m)；leafVerified / midComposed / midVerified /
    topComposed / topVerified；`midLiftBridge`/`topLiftBridge` 是 type-valued rfl 桥（lifted spec == 具体父 coreOut 合同）；
  - 加分：`composeWhen`（`when gate { y := u.y } otherwise { y := b }`）：whenSatisfiesRfl + whenSatisfiesViaChild
    + whenVerified；`composeOp`（`sum := u.y + b`）：opSatisfiesRfl / opSatisfiesViaChild / opVerified。
- `tests/hdl_compose_proof_tests.rs`（1 测）。
- 边界：instLiftSpec 只陈述派生 env 的合同，认作父输出合同靠具体 rfl 桥（无任意父表达式的通用同余定理）；
  `coreInstEnvByName` 找不到实例会退回 env，所以 composeVerified 对不存在实例名也成立；仅具体宽度 8。

---

## 34. S4 除/余（2026-12-21，divmod-probe phase 2）

### 34.1 新节点与语义

- `eUDiv[w]`/`eURem[w]`（hBits w）与 `eSIntDiv[w]`/`eSIntRem[w]`（hSInt w）；
- 位级结构语义：`bitsIsZero`、`oneBits`、`udivmodFuel[w]`（逐次减法，fuel=`pow2Nat w`）、`udivmodBits` / `udivBits` / `uremBits`；
  `sabsBits` + `sdivBits`（向零截断）/ `sremBits`（余数随被除数）；HVal 包装 `udivVal` / `uremVal` / `sdivVal` / `sremVal`；
- 除零为 total `(0,0)`；`−8 / −1` 4-bit 回绕为 −8；
- 所有 TExpr 消费者补 arm；`cirVL`: `eUDiv/eURem` 两侧 `$unsigned(...)`，`eSIntDiv/eSIntRem` 两侧 `$signed(...)`；
  `cirKey` tag `UDiv(`/`URem(`/`SIntDiv(`/`SIntRem(`；
- hdl-ops 6 个 impl 迁移：`Div[UInt,UInt]`、`Div[Nat,UInt]`、UInt `%`、`Div[SInt,SInt]`、`Div[Nat,SInt]`、SInt `%`；
  emitters `tcoreUDiv/tcoreURem/tcoreSIntDiv/tcoreSIntRem`，失败 fallback legacy。

### 34.2 顺手修的 `natToBits` 字面量化 bug

- L13a 递归 `nat_div/nat_rem` 在整除时差一（实测 `nat_div 2 2 = 0`、`nat_rem 2 2 = 2`），
  使 `natToBits` 把 `literal(2)` 变成 0、`literal(5)` 变成 1 …；`a / 2` 会被降成 `/0`。
- 修：在 hdl-core 里新增结构递归 `natParity` / `natHalf`，`natToBits` 改走它们（不再用 `nat_div/nat_rem`）；
  0..15 round-trip 正确。`src/prelude/core/nat.typort` 本体未动，直接写 Nat `2/2` 仍可能得 0（另开 slice）。

### 34.3 例子/测试/golden

- 新 `examples/hdl_divmod_proof.typort`：`divMod4` 6 个输出（UInt/SInt `/ %` × SInt lit 等）；全 env 合同 rfl；
  另有 `cirEval`/`coreEvalQuery` 的 4-bit 常量 rfl（7/2、−7/2、除零）；
- 新 `tests/hdl_divmod_proof_tests.rs`（3 测）；gate 加入 → **42 示例**；全套 L13a：**16 suites、28 tests**；
- `src/L13_namespace/legacy_tests.rs`：同步 5 条受影响的 golden 子串（`$unsigned(...)` / `$signed(...)`）。

### 34.4 仍然限制

- 无 ∀w 证明（只有 4-bit 全值表 / 具体 rfl）；除零 total (0,0) 与 Verilog `/0 = x` 不一致（无 guard）；
- `eSIntLit` 打印洞未修（`bitsToNat` 十进制，高位为 1 的 SInt 字面量在 `$signed(...)` 内仍错；`eSIntCmp` 同）；
- `eUCmp`/`eShr` 在 `eSIntToBits/asBits` 后缺少 `$unsigned` 的既有 signedness 漏口未动；
- Nat 字面量截断约定（`UInt[4]/17` divisor 变 1 等）未加范围 guard；
- 非 L13a suite 观察：`cargo test --lib test_examples_hdl_dir`（default/Reference）STATUS_STACK_OVERFLOW（未确认是否 baseline 既有）。

---

## 35. 冻结修复之后（2026-12-22）：UInt `+^` / `-^` 进 typed core

### 35.1 前置：L13a 类型类 Nat 参数冻结已根治

commit `27963395`（`L13a: fix typeclass Nat-param freeze via closed meta types and spine templates`）修掉了
`docs/l13a-nat-param-freeze-analysis.md` 记录的 L13a 编译器问题：trait meta 旧路径是裸 `Tm::Meta(m)`（无闭 Π 型、
无 AppPruning），`Solved` 里的字典值在定义上下文 eval（width 是 Rigid(0)）。现在 trait meta 走普通 meta 同路
（`close_meta_ty` + `AppPruning`）并用 `Lvl → spine` 模板做一次性 level 代入（`subst_lvls_once`，不 force 方法体）。
细节见 `docs/l13a-nat-param-freeze-{analysis,repro,impl,verify}.md`。

**直接后果**：之前因该 bug 被挡的「读回 concat box」路径（`(widenOne a) + b`、`(widenOne a).msb`）现在正常——
我们 S4 尝试 `+^-^` 时遇到的 `lvl2ix`、以及 `hBits (1 + r)` vs `hBits (r + 1)` 的宽度算术，在修复后都通了
（concrete/generic 应用时 `natDecEq` 各自归约到同一个 numeral）。

### 35.2 hdl-ops 迁移（重试成功）

- `UInt +^` / `-^`：`tcoreUBin[width + 1] (tcoreCatBoolBits[width] (literal(0)) this.expr) (tcoreCatBoolBits[width] (literal(0)) that.expr) ubAdd/ubSub`；
  两侧都显式零扩展 1 位（语义与旧 `{1'b0, a} ± b` 的上下文零扩展等价）。
- 打印形状变化：`assign carry = ({1'b0, a} + {1'b0, b});`（旧的是 `+ b`）；
  嵌套 `({1'b0, ({1'b0, a} + {1'b0, b})} + {1'b0, ({1'b0, c} + {1'b0, d})})`。
- 同步更新 golden：`src/L13_namespace/module_tests.rs`、`class_tests.rs`、`legacy_tests.rs`
  （也包括 S4 早已改过的 SInt 形状 `assign ssum = ($signed(sa) + $signed(sb));`）。

### 35.3 例子 / 测试

- `examples/hdl_uint_more.typort` 增补 `carry := a +^ b`（UInt9）、`borrow := a -^ b`（UInt9）+ `moduleTreeVL` 打印；
- `tests/hdl_uint_more_tests.rs` 增加 typed +^/-^ 形状断言；
- `tests/l13a_nat_param_freeze_tests.rs` 的 `ADDER_TREE_GOLDEN` 更新到新输出（1030 字节）；
- 全套：16 个 L13a suites + freeze(5) + extra(6) = **28 + 5 + 6 passed**；`cargo test --lib L13a` 210 passed；
- `examples/hdl/13-adder-tree.typort` 的 gate 通过（此前被 `+^` legacy 卡住的例子现在走 typed 路径）。

### 35.4 仍待办

- `S5`（时序核心）、printer 吃 CombCore 未做；`eSIntLit` 打印洞、`eUCmp/eShr` signedness 洞等旧账未清；
- div/rem 仍只有 4-bit 全值表，无 ∀w；加法器为字级 eUBin；
- Reference-engine 的 lib golden 类测试在本机仍 stack overflow（既有，未验证修改的 Reference 行为）；

---

## 36. S4 旧账清零 + printer 设计（2026-12-22，5 个 subagent）

### 36.1 打印洞修复（`370e3e8a`）

- `cirVL eSIntLit(w,bits)` 改打带宽度 signed 字面量（如 `4'sd9` = 4-bit 1001 = −7），不再打无宽度十进制 `9`；
- `eUCmp` 两侧包 `$unsigned(...)`、`eShr`/`eShrVar` 左操作数包 `$unsigned(...)`（`cirCondVL` 的 eUCmp 去括号 arm 同步）；修掉「`asBits`/`asUInt` 后 signed wire 被当 signed 解释」的洞。选了 (b) 而不是把 `eSIntToBits` 一律 `$unsigned`：Verilator 对 `$unsigned(s)[0]` 报错，且会大面积改 golden。
- golden 同步：hdl_shift_proof_tests、hdl_typed_core_tests、hdl_typed_core_edge_tests、l13a_nat_param_freeze_extra_tests、hdl_divmod_proof_tests；新 `examples/hdl_print_fix.typort` + `tests/hdl_print_fix_tests.rs`(3)；`docs/hdl-print-fix-report.md`。
- 残余（报告 §6）：`eResize` 仍打印裸 `cirVL a` → signed 操作数在更宽上下文会符号扩展（实测 `(sa.asUInt + sb.asUInt).resize[8]` 打出来是 248 应 8）；`eShl/eShlVar/eUBin/eUNot/eMux` 经 eSIntToBits 后文本仍 signed（同宽值安全）；eBitsLit/eUIntLit 仍无宽度十进制。

### 36.2 SInt 乘法行为契约（`0fbd95d9`）

- `examples/hdl_sint_proof.typort` 增 `sintMulNat8`（`a * 2`，SInt8→SInt8）与 `sintMul8x8`（`a * b`，SInt8×SInt8→SInt16）两组 module；各 lowering 证明 + 行为 rfl：`builtOutSIntN … = sbinBits sbMul …`（跨宽用 `resizeSBits` 两侧扩到 16）；
- **直接 rfl 成功**（`sbMul` = `natToBits[w] (bitsToNat x * bitsToNat y)` 的 Nat 语义不用换结构式），prelude 零改动；
- `tests/hdl_sint_proof_tests.rs` 计数更新（true>=7, false>=2, Eq[Vec[Boolean]>=11）；`docs/hdl-sint-mul-contract.md`。
- 移位的行为 rfl 早已在 `examples/hdl_shift_proof.typort`（S3e，6 条 `sintShift8_*_ok`）——之前 §30 的「移位也未证」是笔误。

### 36.3 div/rem 的 ∀w 定理（`540972f2`）

- 新 `examples/hdl_divmod_allwidths.typort`（346 行）+ `tests/hdl_divmod_allwidths_tests.rs`(3) + `docs/hdl-divmod-allwidths.md`；
- 证：`dmwUDivLt : bitsCmp a b = cLt → udivmodBits a b = (0, a)`（∀w）；除零 total（UDiv/SDiv/SRem=0）；SInt 非负一致（sdiv/srem nonneg）等；支撑引理 `dmwPow2Succ`（pow2Nat successor form）、`dmwZeroMin`、`dmwLtNonzero`。
- 仍未证：一般商余恒等式 a = q*b + r ∧ r < b；负 SInt 语义；cEq/cGt 分支。旧 docs/hdl-divmod-design.md §7.1「没有任意 w」记载被本文取代。

### 36.4 bit-level 行波加法器（`de92fae9`）

- 新 `examples/hdl_ripple_adder.typort`（546 行）+ `tests/hdl_ripple_adder_tests.rs`(2) + `docs/hdl-ripple-adder-design.md`；
- `rippleExpr[w] a b cin` 对 w 结构递归，每列门级 full adder（eXor/eAnd/eOr/eWord1/eConcat，无 eUBin）；`rippleCore[w]` 返回 CombCore（sum hBits w, cout hBool，literal-baked 无端口）；
- 已证 ∀w：`rippleSum_correct` / `rippleCarry_correct`（= rippleGo）、`rippleGo_bitsAddWithCarry`、`rippleSum_eq_bitsAdd`（cin=false）、数值合同 `rippleArith`（bitsToNat sum + 2^w·cout = a + b + ci）。
- 限制：literal-baked（不用 CoreEnv）；`lowerValidatedCore` 只证 w=4/8 具体；交换引理镜像 evaluator shape（eval 改则 rfl 会 red）。

### 36.5 printer 吃 CombCore 的设计（`f16bfeaf`）

- 新 `docs/hdl-printer-core-design.md`（770 行）：现状盘点、候选设计（CombCore → `VExpr(t)` typed AST → render，ANF wire-per-node 隔离 context width）、保持性定理 `⟦print M⟧_V = ⟦M⟧` 的逐构造子引理草图、Verilog 子集形式语义、分阶段计划与 16 条风险。
- 现状 bug 实证：`eResize(eUBin[4](ubAdd,15,1),8)` 的 cirEval = 0，但 cirVL 打 `(15 + 1)`；源 `y := (a+b).resize[8]` 打成 `assign y = (a + b)` → Verilog 上下文 8 位算出 16（context-determined width）。printer 仍是信任基。

### 36.6 gate / 总计

- `hdl_l13a_examples_gate` 加 `hdl_print_fix` / `hdl_divmod_allwidths` / `hdl_ripple_adder` → **45 个示例**（`a77cd742`）；
- 全套：**21 个 L13a suite、47 passed**（原 18 suite 39 条 + 新 3 suite 8 条）。

---

## 37. 打印前的前置：legacy `Expr.mux` 进 core（2026-12-22）

### 37.1 为什么先做这个

printer 只对 `lowerCombCore = Some` 的 module 生效。用 L13a 逐族探针（`target/probe_lower_cover*.typort`，不入库）测覆盖率，
发现唯一非时序的盲点就是 `Bool.mux`：

| 模块形态 | lowering（修前） |
|---|---|
| `a + b` / `a < b` / `a === 3` / 字面量 | SOME |
| slice / resize / `##` / 常量/变量移位 | SOME |
| UInt `/`、SInt `*` `/` | SOME |
| `when / elsewhen / otherwise` | SOME |
| **`sel.mux(a, b)`** | **NONE** |
| 含 reg / mem | NONE（S5 未做，预期） |

根因：`Bool.mux` 返回 `MuxExpr[T]`，`Into[UInt[w]] for MuxExpr` 构造的是 **legacy** `Expr.mux`
(`hdl-ops.typort:456-468`)；而 `toCoreBool/toCoreBits/toCoreUInt/toCoreSInt` 没有 `mux` 臂 → 整个 module
`supported=false`。`when` 之所以 SOME，是因为 builder 直接折成 `eMux`，不走 `Expr.mux`。
`.mux` 出现在 `01-basics` / `05-bool` / `09-hierarchy` 和 hdl042 等核心例子，所以这条不补，printer 切片对真实模块的覆盖率会很低。

### 37.2 改动

- `hdl-core.typort`：四个基础转换器（`toCoreBool/Bits/UInt/SInt`）与两个算子操作数转换器（`toCoreBitsOp/SIntOp`）
  各加 `case mux(c, tv, fv)` 臂：条件走 `toCoreBool`、两臂走同型转换，合成 `eMux`；
- 新增扁平 helper `muxOf[t]`（两个 `Option` 合并成 `Some (eMux …)`）——内联会把 match 嵌套推到 4 层，
  prelude parser 在 ~5 层会丢 brace tracking（hdl-check-graph 注释里同款既有教训）；
- `examples/hdl_shift_proof.typort` 的 legacy-fallback 钉子改用 legacy `Expr.binary`（`legacyAddUInt`）做不可转换操作数：
  原来拿 `Expr.mux` 当“不可转换”的例子，mux 进 core 后那个 module 现在 lowering = Some（本来更好，但钉子要换素材）；
  `tests/hdl_shift_proof_tests.rs` 的 `((sel ? a : b) << 1)` 断言同步改为 `((a + b) << 1)`。

### 37.3 修后覆盖率（同探针）

`pUInt`(UInt 算术+mux+比较) SOME、`pSlice` SOME、`pSInt` SOME、`pWhen` SOME、`pTop`(层次实例) SOME、`pReg` NONE。
即**组合子集里 `.mux` 这条已不再是盲点**；剩下的 NONE 全是时序（reg/mem），属 S5 范围。

### 37.4 已知限制 / 下一步

- **逐文件语料覆盖率还拿不到**：想用 `get_global_default("ModuleRegistry", …).defs` 在 Typort 里遍历，
  但 registry 的 `.defs : Vec[ModuleDef] num` 的 `num` 是全局计数器的中性投影，match 会卡住（40s 超时；单次 match 也卡，
  不是我的递归写法问题）。要么补一个引擎侧 Vee 索引归约/`#[trusted]` walker，要么在 Rust 侧加覆盖率报告。
- 显式 `UInt.mk(None, Expr.binary(...))` 这类 legacy 节点仍正确地保持 fallback（`shiftLegacy8` 钉子靠它）。
- 验证：`hdl_l13a_examples_gate` 45 示例通过、`hdl_typed_core_tests` 5/5、`hdl_shift_proof_tests` 3/3。

---

## 38. printer 吃 CombCore：最小产品切片（2026-12-22）

### 38.1 新增 API（与旧 API 并存）

`hdl-core-sem.typort` 末尾新增 `coreVL : CombCore -> Option[String]` 与
`moduleTreeVLFromCore : ModuleTree -> String`：

- `moduleTreeVLFromCore` 先 `lowerCombCore (headModuleDef t.data)`；`Some` 且 `coreVL` 支持时走核心打印，
  否则**原样回退** `moduleTreeVL`（旧文本不变）。设计文档 §4.3 的「新 API 先行、旧 API 保留」。
- 打印采用 **ANF**：每个复合节点先落一条与其类型同宽的临时 wire `cv<k>`，再把该节点打印成一条 `assign`。
  因此每行 RHS 的宽度恒等于目标宽度，Verilog 的 context-determined width 无从改写语义（§2.2.1 的不变量）。
  这条正是现 printer 的实证 bug（`(a+b).resize[8]` 打成 `assign y = (a + b)`）的正解。
- 字面量一律带宽度（`w'd<v>`，位模式即语义，signed 不需要单独字面量）；
  `eResize` 显式打印：`w2 <= 源宽` → `(a[w2-1:0])`，`w2 > 源宽` → `{{k{1'b0}}, a}`（k = w2 - 源宽），
  不再依赖赋值上下文补零；`eShl/eShr/eShlVar/eShrVar` 一律 `$unsigned(...)`；`eUCmp/eEq/eNeq/eUBin` 两侧 `$unsigned`。
- 未覆盖构造子返回 `None` → 整个 module 回退 legacy（**绝不猜**）。
- **字符串拼接一律用 `cvCatN` helper（`string_concat` 链）**：Reference 引擎在 prelude 定义里解析不了 `String` 的 `+` 重载
  （报 `expected Nat/String` 型错误），L13a 可以；这个差异在 2026-12-22 当场撞到过两次（eSIntLit 与本次 printer block）。

### 38.2 slice 1 支持范围

- 只覆盖 `hBool` + `hBits`（含 UInt/SInt 声明退化为 hBits 的情形）：
  `eBool/eBitsLit/eVar/eNot/eAnd/eOr/eXor/eMux/eUNot/eUBin(6)/eUCmp(4)/eEq/eNeq/eBitSel/eSlice/eWord1/`
  `eConcat/eResize/eShl/eShr/eShlVar/eShrVar`。
- 不支持：层次实例（`insts` 非空直接 `None`）、`hSInt`/`hUInt` 专属节点（`eSInt*/eUIntLit/eBitsToSInt` 等）、
  div/rem、shift-by-value 的算术右移等 → 回退。

### 38.3 例子 / 测试 / gate

- 新 `examples/hdl_core_printer.typort`：`cvMux4`（比较+加法+mux）、`cvSlice4`（slice/concat/resize/字面量）走核心路径；
  `cvReg4`（寄存器）走 legacy 回退，同一文件同时展示两条路径。
- 新 `tests/hdl_core_printer_tests.rs`（3 测）：ANF 形状（`wire cv0;` / `assign cv0 = ($unsigned(a) < $unsigned(b));` /
  `assign cv4 = {cv2, cv3};` / `assign cv5 = (cv4[7:0]);` / `$unsigned(4'd5)`）、reg 段回退文本且无核心临时名、L13a 零 ERROR。
- `hdl_l13a_examples_gate` 加入该示例 → **46 个示例**。

### 38.4 SInt 进 slice（同轮补）

- 新增臂：`eSIntLit`、`eBitsToSInt`/`eSIntToBits`、`eSIntNot`/`eSIntNeg`、`eSIntBin`(6)、`eSIntCmp`(4)、
  `eSIntShl`/`eSIntShr`（常量）、`eSIntShlVar`/`eSIntShrVar`（变量）、`eSIntResize`（符号扩展/截断）。
- signedness 纪律：SInt 信号/临时一律 `wire signed [w-1:0]`，所以 `+`/`<` 天然按有符号解释，**不加 `$signed`**；
  跨 kind cast 用 `$unsigned(...)`（`eSIntToBits`）把有符号值显式降到无符号上下文。
- `eSIntResize`：截断 `(a[w2-1:0])`；扩展 `{{k{a[src-1]}}, a}`（复制符号位，绝不靠赋值上下文）。
- 实测（`cvSInt4`）：`assign cv2 = (sa + sb);`、`assign cv1 = (sa < sb);`、`assign cv0 = {{4{sa[3]}, sa}};`。
- `eUDiv/eURem/eSIntDiv/eSIntRem` 仍未进 slice（除零 guard 与商余语义要单独一轮：Verilog `/0 = x` vs core 的 0）。

### 38.5 层次（depth-1）进 slice（同轮补）

- `coreVAnf` 加 `eInstOut(inst, port)` 臂 → 打印 `<inst>_<port>`（与父侧 net 同名）。
- `coreVL` 不再对 `insts` 非空直接返回 `None`：父模块额外打印
  ① 未被显式连接的子输出对应的父侧 net（`coreVInstWires`）、② 实例行（`coreVInstArgs`，
  输入端口按连接打印、输出端口默认接 `<inst>_<port>`、无连接的输入端口省略）。
- `coreVChildMods` 递归发射子模块文本（子模块本身也走核心路径）；**depth-1**：子模块若还有实例则整体回退 legacy。
- 连接操作数保守：只有 `eVar` 与嵌套 `eInstOut` 能打印，其它表达式 → 整体回退（不猜）。
- 实测（`cvTop`）：子模块 `cvChild` 用 ANF 打印，父模块 `wire [3:0] u_sum; cvChild u (.sum(u_sum), .en(en), .b(b), .a(a)); assign y = u_sum;`。

### 38.6 div/rem 进 slice（同轮补）

- 新增 `eUDiv`/`eURem`/`eSIntDiv`/`eSIntRem` 四条臂，统一走 `coreVDivExpr`：**除零 guard**。
  核心把除零定义成 0，Verilog 给 x（4-state），所以打印成
  `((<divisor> == w'd0) ? w'd0 : (<a> <op> <b>))`。
- unsigned 用 `$unsigned(...)` 钉住两边；signed 用已声明为 `wire signed` 的操作数（Verilog 的 `/`/`%` 于是按有符号规则，
  与核心的 sdiv/srem 模型一致：商向零截断、余数随被除数）。
- 实测（`cvDivU4` / `cvDivS4`）：
  `assign cv1 = (($unsigned(b) == 4'd0) ? 4'd0 : ($unsigned(a) / $unsigned(b)));`、
  `assign cv1 = ((sb == 4'd0) ? 4'd0 : (sa / sb));`。
- 仍未做：`−2^(w−1) / −1` 的 4-bit 回绕在 Verilog 里也是回绕（两边一致），但没有单独验证；商余定理仍未与打印对齐。

### 38.7 任意深度层次 + 模块去重（同轮补）

- `coreVChildMods` 从 depth-1 改为 **worklist 广度优先**：队列元素 `(模块名, 子 core)`，每处理一个就把它自己的 `insts`
  追加到队列；`seen` 按**模块名**去重（同一子模块被实例化两次只打印一份）。
- 终止性：worklist 的递归参数是列表尾部（结构递归），但「把子实例追加进队列」这一步对检查器不可见 →
  该 def 标 `//#[trusted]`，并同步加进两处引擎 allowlist（`src/L13_namespace/elaboration.rs` 的
  `TERMINATION_ALLOWLIST` 与 `bump_spine_iter/termination.rs` 的 `ALLOWLIST`），理由写进代码注释：
  名字只发射一次（dedup）+ `lowerValidatedCore` 拒绝环状实例图 ⇒ 走查有限。这是与 `coreEvalQuery` 同一档的信任。
- 实测（`cvTop3`，三层 + 顶层再实例化一次叶子）：`cvLeaf` 只出现一次、`cvMid`/`cvTop3` 各一次，
  实例行 `cvMid m1 (.o(m1_o), .a(a));` 与 `cvLeaf l2 (.o(l2_o), .a(a));` 各自独立。
- 仍未解决：**同名不同参数化**（`myAdder[8]` 与 `myAdder[16]`）会按名字撞成一份（与 legacy `designVL` 的
  registry 走查同一已知限制）；要修得给模块名加参数签名。

### 38.8 同名不同参数化：按端口表检测并回退

- `seen` 从「模块名列表」升级为「(模块名, 端口表)」；重名时用 `coreVSigListEq` 结构比较端口（名字/方向/`HType`
  —— 宽度用 `hTypeDecEq` 判定）。
- 端口表相同 → 真的同一模块，跳过（仍去重）；**端口表不同**（`myAdder[8]` vs `myAdder[16]` 这种）→ 整个设计回退 legacy。
  理由：把 8 位的定义复用到 16 位实例上是静默错码，比回退更糟。
- 实测（`cvParamTop`）：同一设计里 `cvParamAdd.create[8]` 与 `create[16]` 并存 → 打出 legacy 文本
  （无 `cv*` 临时名），实例行 `cvParamAdd u8 (.a(a8), .b(b8), .o(o8));`。

### 38.9 已知限制 / 下一步

- 文本会变（多临时 wire、`$unsigned`、显式 resize），且**只有核心路径的 module 变**；
  产品输出目前仍是旧 `moduleTreeVL`，本次只提供并行 API（切默认输出要单独一轮 + 全部 golden 重写）。
- 层次（`insts`）与 SInt 仍在 slice 外；`eResize` 只覆盖 hBits（SInt 的 sign-extend 要 `resizeSBits` 语义）。
- 保持性定理（§3）仍未证：本切片是「更不可能出错的打印」而非「已证明的打印」，
  printer 继续标信任基，Verilator 差分测试仍是对外证据。
- 端口顺序来自 `core.sigs`（与源码相反）；新路径文本与旧路径不可逐字比较。

---

## 39. 核心打印的收口与 SeqCore 落地（2026-12-23，4 个 subagent 分批）

### 39.1 实例输入走父侧 ANF（`9d814b0c`）

- 实例输入连接不再限于裸 `eVar`/`eInstOut`：值是父 core 的 `CoreBox`，在端口 `HType` 上 `coreBoxAt` 取出后
  走父侧 `coreVAnf`，临时 wire 紧贴在实例行前打印，计数器跨实例串行。
- `coreVL` 的输出顺序变为「父 assign → 实例入参 ANF → 实例行」，仍合法 Verilog。
- 输出端口连接仍是裸 net（`.port(...)` 在输出侧是 lvalue）；兄弟实例输出仍被 lowering 提前拒绝（既有约束）。
- 验证：`cvTopExpr`（`u.a := a + b`、`u.en := t ^ sel`）与 `cvTop2Expr`（两个实例、各自表达式）；
  core printer 套件 10 测；另用 verilator lint（`--lint-only -Wno-fatal`，iverilog 在本机坏）确认零诊断。

### 39.2 SeqCore 设计与 Seq-0 实现（`81d976f3` / `38176ee1`）

- 设计 `docs/hdl-seq-core-design.md`（948 行）：现状盘点（14 个寄存器声明构造子、`regAssign(Cd)`、ClockDomain、
  `coreRecordStmt` 的拒绝点逐 arm 列表）、`SeqReg/SeqNext/SeqCore`、when→次态 `foldl` + **显式 hold fallback**、
  `bitsWrite` 部分写、语义 `seqStep/seqReset/seqOut`、`ValidSeqCore` V1–V12、**canonical 打印形态**
  （复位三目**留在 always 事件体内**，body ANF 在外）、`step/trace` 定理草图与 S1–S8 引理、21 条风险、S5-P1..P6 分期。
- 探针 `examples/hdl_seq_core_probe.typort`：11 个 case，每个 reg/mem case 三条 rfl —— `lowerTopTree = None`、
  builder `supported = false`、`moduleTreeVLFromCore` **逐字等于** legacy 文本。
- 实现 `src/prelude/hdl/hdl-seq-core.typort`（859 行 / 91 decl，追加在 `hdl-core-sem` 之后，两引擎 prelude 表同步）：
  `SeqReg/SeqReset/SeqNext/SeqCore`、`lowerSeqCore(md): Option[SeqCore]`（纯读 `md.expr`，组合语句回放同一 `coreRecordStmt`，
  V3 引用放宽到 sigs ∪ reg 名）、`seqVL`、`moduleTreeVLFromSeqCore`（SeqCore → 现有 core 打印 → legacy）。
- canonical 输出（`examples/hdl_seq_core.typort`）：
  ```
  wire [3:0] cv0;
  assign cv0 = ($unsigned(r) + $unsigned(4'd1));
  always @(posedge clk or posedge reset) begin
    r <= (reset ? 4'd3 : cv0);
  end
  ```
- Seq-0 边界（刻意）：单 Async/RisingEdge/ActiveHigh 域、hBits 寄存器且**每个都有 literal 初值**、每寄存器一条
  无条件全宽 `regAssign`、无 when/部分写/SInt/Bool/无初值/mem/assert/instance/inout/compat。
- 已知输入形状 gap（已修，切片 3）：typed 转换器现在接受 `create*Reg*` 叶子，自指体 `r := r + 1` 直接写自然形式，
  `seqStateUInt`/`seqStateSInt` 已删除；见 `docs/hdl-reg-leaf-experiment-rejected.md` 的切片 3。
- Reference 兼容坑（已修）：infix 运算符在 Reference 下比 juxtaposition 结合更紧，`… && seqCombOK S` 被解析成
  `(… && seqCombOK) S` → `expected Boolean find (S') → Boolean`；改成 `&& (seqCombOK S)` 即可。

### 39.3 printer 保持性证明扩到 39/40 构造子（`cb327126` / `bc9bb077`）

- `examples/hdl_printer_subset_proof.typort`：`VExpr(t)`（39 个构造子，含 `vInstOut`）、`emitE : TExpr t -> Option (VExpr t)`、
  ANF-sealed `veval`（每个操作数先求成 `HVal`）、24 条 L-c 规则 + 10 条 Option 级链接引理 + 23 条 `emitStep` 引理，
  主定理 `emitPreserves`：`Eq (isSome (emitE e)) true -> Eq (vevalOpt (emitE e) env) (Some (cirEval e env))`，
  **对任意 `CoreEnv`**、对全部 40 构造子做结构归纳（15→39 个已证臂，剩下的 `eUIntLit` 走 `None` 与荒谬性）。
- 关键发现：`cirEval` 的 arm 本身是 match（所有 shift）时，sealed helper 必须**逐字复制该 arm 的 binder 名与结果构造**，
  否则中性操作数下最终 `rfl` 会在两份语法不同的正规形上卡住（约 26 KB 的 can't unify）。已写进进度文档 §7。
- `eInstOut` 也被证了：`cirEval` 里 `env t (inst + "_" + port)` 与 `string_concat (string_concat inst "_") port` 定义等价。
- 仍未证/未建模（进度文档 §4）：`coreVAnf` 的压平 pass 与 String 渲染层（`render`/parse）；2-state（无 x/z）；
  `eBitSel/eSlice` 的越界前提；`$unsigned`/`$signed` 与除零 guard 属文本层不变量；`eUIntLit` 仍是唯一 `None`。
- gate：`examples/hdl_printer_subset_proof.typort` 与 `examples/hdl_seq_core.typort` 均已加入 → **49 个示例**。

### 39.4 这一轮之后的判断

- 组合打印 + 层次 + div/rem + SInt 已覆盖；Seq-0 让「带初值的单域寄存器」进核心打印。
- **默认 printer 仍不切换**：含 when/部分写/无初值/SInt 寄存器、mem、多域的模块仍回退；
  且保持性证明只到表达式层（模块层/text 层未证）。切换只有在 SeqCore 覆盖到绝大多数真实模块、
  并且我们把「未覆盖 → 回退」做成显式诊断之后才值得做。
- 下一批：寄存器叶子进 typed 转换器（`r := r + 1` 自然化）、Seq-1（when 折叠 + hold fallback）、
  Seq-2（部分写/SInt 寄存器）、以及把表达式层证明扩到模块层（DAG 唯一解引理）。
