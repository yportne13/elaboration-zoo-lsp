# HDL typed core：两个引擎边界问题实录（2026-12-20）

> 范围：S3b（raw-bit UInt 算术/比较，提交 `ee67fa82`）落地时实测、定位并规避的两个问题。
> 相关设计见 [hdl-typed-core-design.md](hdl-typed-core-design.md) §17；未提交的 L13a 工作树改动不在本文讨论范围。
>
> **测试口径更新（2026-12-20）**：自设计文档 §22 起，所有 typed-core 回归/示例 gate 统一用 **L13a** 引擎；本文中的 Reference/双引擎段落是问题发现时的历史对照记录，不再是当前测试入口。

## 问题 A：Reference 与 L13a 对 Nat 算术的归一化不一致，`rfl` 在 L13a 下失败

### A.1 现象与最小复现

S3b 最初把 UInt 加法语义直接定义成 Nat 公式：

```typort
// 语义（旧版）：
case ubAdd => natToBits[w] ((bitsToNat x) + (bitsToNat y))
// 合同（旧版）：
def arith8_sum_ok(a: Vec[Boolean] 8, b: Vec[Boolean] 8):
    Eq (builtOutBits8 arith8Built (envArith a b) "y")
       (natToBits[8] ((bitsToNat a) + (bitsToNat b))) = rfl
```

- `target/debug/typort.exe check examples/hdl_module_proof.typort`（Reference，CLI 固定 Reference；见
  `src/bin/cli.rs:729-736`）通过。
- 同一文件交给 L13a 全量 prelude runner（`L13a_hybrid::prelude::run_with_full_prelude`，即
  `cargo test --test hdl_typed_core_tests` 的 `real_module_lowers_and_proves_full_adder_contract`）失败：
  `Error("can't unify Eq[Vec[Boolean]​(8)]​(Vec[Boolean]::cons(...)) ...")`，报错项里是展开成几 KB 的
  `nat_add (nat_add ...)`, `nat_sub`, `nat_div`, `nat_rem`, `match ...` 巨项。
- 探针（用只在测试二进制里跑的 L13a runtime probe，避免每次重编译）矩阵：

| 探针 RHS | Reference | L13a |
|---|---|---|
| `natToBits[8] (bitsToNat a + bitsToNat b)`（符号） | 通过 | 失败（归一化产物不同） |
| 具体 `200/100 -> natToBits 44`（`Nat` 字面量/prim 仍参与） | 通过 | 失败（同样巨项） |
| `ubinBits[8] ubAdd a b`（旧 Nat 语义） | 通过 | 失败 |
| `ubinBits[8] ubAdd a b`（改结构性 ripple 后） | 通过 | 通过 |
| `ubinBits[8] ubAnd a b` / `ucmpBits[8] ucLt a b`（表形式） | 通过 | 通过 |

### A.2 根因（代码位置，按 `ee67fa82` 行号）

- **Reference** 在 `src/L13_namespace/cxt.rs:1151-1166` 的 `register_nat_builtins` 中，把 prelude 递归定义
  的 `nat_add` / `nat_mul` / `nat_sub` / `nat_div` / `nat_rem` **替换成原生初等函数**（`PrimFunc` + u64 快路径，
  见同文件 `nat_add` 等实现约 159 行起；注释写明 "replacing the structural recursion in
  prelude/core/nat.typort"）。
- **L13a** 的 `src/L13a_hybrid/cxt.rs:319-324` 明确写了相反决策：本层没有原生 `Val::Nat`，
  `register_nat_builtins`（同文件 351-360）只注册 `nat_to_dec` / `width_range` / `nat_is_ground`，
  算术 `nat_*` 保持 `prelude/core/nat.typort` 的递归定义（`nat_add` 对第二个参数递归，见 nat.typort:26-31）。
  注释还说明若换成基元会改变卡住 match 的形状、破坏既有证明（`docs/L13a-move-2026-12-13.md`）。
- 因而两引擎对中性/未完全 concretize 的 Nat 表达式（以及经过多层 `bitsToNat`/`natToBits` 组合的展开）
  给出**不同的归约形状**；`rfl` 是转换规则下的定义相等，因此同一 `rfl` 在 Reference 通过、L13a 不通过。
  这不是 `rfl` 本身的问题，也不是业务模块的语义分歧（两边最终值的解释一致）；是 L13a 归一化尚未对齐
  Reference 的 Nat prim 归约策略。具体是归约顺序/停顿形态不同，本文不声称已修复任何引擎的归一化器。

### A.3 处置与代价

1. **`ubAdd`/`ubSub` 改为结构性 ripple-carry**（`hdl-core.typort` 的 `bitsAddCarry` 一带）：
   沿 LSB→MSB 的 Boolean 全加器链 `p=a^b; s=p^cin; c=(a&b)|(cin&p)`，`bitsSub = add x (~y) 1`；
   进位链用无索引 `List[Boolean]` 承载（避免 Vec 长度索引求逆），最后 `listToBits[w]` 转回。
   这样 `ubAdd` 的归约只涉及 Boolean 运算与结构递归 match，两引擎路径一致。
   - 注意：`listToBits` 的 `lnil` padding、`listAddGo` 长度错配分支只为穷尽匹配；合法调用输入是等长
     `Vec[Boolean] w`，恰好消费 w 位，不会走 padding。若将来把这两个 helper 暴露给不等长输入，必须加长度前提。
2. **证明语句改为对算子语义表断言**：
   `Eq (bits y) (ubinBits[8] ubAdd a b)`、`Eq (bits an) (ubinBits[8] ubAnd a b)`、
   `Eq (bool lt) (ucmpBits[8] ucLt a b)`。展开 denotation 到算子表后按定义相等，不再要求某个引擎把
   Nat 公式和位向量公式归约成同一巨项。`arith8_sum_ok` / `arith8_and_ok` / `arith8_lt_ok` 在三引擎都过。
3. **未纳入双引擎 `rfl` 验证的残余**：`ubMul` 仍用 `natToBits w (bitsToNat x * bitsToNat y)`；
   任何新合同若 RHS 写展开的 Nat 算术公式，应按引擎分别验证或先确认归一化一致。
   这是本切片的**已知限制**，不是已验证结论。

### A.4 后续选项

- 引擎侧：让 L13a 的 Nat 算术也按相同 prim 语义/归约策略处理（会动到 termination/卡住 match 形状，需专门评估）；
- HDL 侧：把剩余 Nat 语义（`ubMul` 等）也改成结构性 Boolean 定义，减少对引擎 Nat 归一化的依赖；
- 测试侧：为每个跨引擎 `rfl` 合同保留 Reference + L13a 双跑（现有 `hdl_typed_core_tests` 已覆盖 arith8）。

## 问题 B：参数化宽度 module 中 `natDecEq width width2` 卡住，Reference 报 dangling level

### B.1 现象与最小复现

S3b 初版把 typed 操作数转换统一写成 `toCoreBits[width]`，它对宽度叶子做可判定等值：

```typort
case createInWidth(n, w2) => match natDecEq w w2 { ... }
```

最小复现（`scratch_param` 当时实测）：

```typort
module p1[w: Nat] {
    input a = UInt[w]
    input x = UInt[w]
    output y = UInt[w]
    y := a + x
}
println(moduleTreeVL(p1.create[8].tree))
```

- Reference CLI：`thread '<unnamed>' panicked at src\L13_namespace\mod.rs:1703:13: Box<dyn Any>`，
  随后 `error: internal: dangling elaboration-time variable (level 0 in a context of level 0); ...`
  （run-check 的 panic hook 捕获为诊断；不是裸 `subtract overflow`）。
- 直接后果：既有 HDL 例子 `examples/hdl/01-basics.typort` 的 `module basicDecls[w: Nat] { ... y := a + x ... }`
  在 twin/Reference examples gate（`cargo test --test l13_twin_examples_gate`）触发同一 panic，门禁失败。
  （S3c 的 `eBitSel`/`eSlice` 节点也对参数化 `apply[0]`/`msb`/`slice[3,0]` 做了同型验证，见 §B.4。）
- 对比：固定宽度 `input a = UInt[8]` 的 `mux2`/`switchMux`/`arith8` 不触发；S3b 之前该例子通过。

### B.2 根因链

1. 操作符（`+`、`<` 等）是 trait 实例方法：`impl[width: Nat] Add[UInt[width], ...] for UInt[width]`。
2. 参数化 `module` 是参数化 class；其宽度 `w` / trait 实例的 Nat 类型参数在 class 字段求值时可能是
   **被冻结的 elaboration-time 变量**（`Rigid(Lvl 0)`），而不是具体 numeral。这与既有记录
   [l13-typeclass-instance-nat-param-bug.md](l13-typeclass-instance-nat-param-bug.md) 的复现 B/C 同族：
   该文档记录 'trait 实例 Nat 类型参数未在调用点实例化'、module class 字段参数化宽度 frozen、
   以及宽度操作在 quote 时 `lvl2ix` 下溢；`nat_is_ground`（Reference cxt.rs:1139-1149）正是用来识别这类
   冻结宽度的。
3. 对中性/冻结的 `width`，`natDecEq width w2` 定义上要 `match width { zero => ...; succ(k) => ... }`，
   因而**卡住**（不返回 `yes`/`no`）；`toCoreBits` 返回一个含 neutral match 的 `Option`，该 match 被
   `tcoreUBin`/`tcoreUCmp` 的 `tcore(corePack...)` 路径嵌进 `Expr.tcore` 数据，随后 class 字段 quote 到
   封闭上下文时变量层级越界，`lvl2ix` 主动 `panic_any(DanglingLevel)` 并转成 internal 诊断。
   同理，`toCoreBits` 在 trait 实例方法里对冻结宽度做任何可判定宽度**计算/匹配**都不安全。

### B.3 修复：算子操作数转换声明并维护 wrapper 宽度不变量

- 新增（`hdl-core.typort`）：
  - `toCoreBitsOp[w] : Expr -> Option[TExpr (hBits w)]`
  - `toCoreSIntOp[w] : Expr -> Option[TExpr (hSInt w)]`
  - `toCoreOp[t]`（按 t 分派：hBool→toCoreBool；hBits→toCoreBitsOp；hSInt→toCoreSIntOp；hUInt→toCoreUInt）
- 它们只匹配白名单叶：`tcore(box)`、`literal(v)`、`create*Width` / `createSInt*Width` 等；
  对宽度叶子**直接按函数参数的 `w` 构造 `eVar`**，不读 `w2`、不调用 `natDecEq`。
- `tcoreUBin` / `tcoreUCmp` / `tcoreUNot` / `tcoreCmp`（typed 操作符发射）全部改用这些转换。
- **不变量与边界**：这些是无检查转换，只允许用于由类型化 wrapper `UInt[width]`/`Bits`/`SInt[width]`
  保证宽度的操作数（`width` 同时是 `UInt[width]` 的类型参数）。工厂（`create*Width`/`newUInt*` 等）维持
  "叶节点 width 字段 == wrapper 类型宽度" 的不变量；因此按 wrapper 宽度构造 `eVar` 不会改变语义。
  赋值 lowering 的 `coreRecordStmt` 仍走**带检查的** `toCore`/`toCoreBits`（含 `natDecEq`），
  宽度不匹配的 RHS 继续被拒绝；`toCoreBitsOp` 仅用于 typed 算子的操作数。
- 若有未来代码绕过 wrapper（直接构造 `UInt[w]` 包错误的 `create*Width` 叶）或让 typed 算子接受
  未类型化原 Expr，`toCoreBitsOp` 的假设会被破坏——届时必须在入口收窄或补检查，不能无条件复用。

### B.4 验证

- `examples/hdl/01-basics.typort`（参数化 `basicDecls[w]`）恢复正常；
- `cargo test --test hdl_typed_core_tests`：4 测全过；
- `cargo test --test l13_twin_examples_gate`：2 测全过（318s，Reference 与 Twin 对 24 个 HDL examples 判定一致）；
- 独立回归文件 `tests/hdl_typed_core_edge_tests.rs`（`edge-tests` 子 agent）：每个测试用 `current_exe()` 重新拉起自身到子进程隔离 module 宏/全局状态；
  - `parameterized_width_operators_keep_verilog_shape_on_both_engines` 覆盖 `+`、`<`、`==`、`apply`、`msb`、`slice`、
    `resize[12]`/`resize[4]`、相对目标宽度 `resize[w+4]`，两引擎无 ERROR 且 9 条 assign 旧形状保持；
  - `concrete_bit_vector_proofs_hold_on_both_engines` 用结构 `cons` 构造具体位向量，验证 `bitsAdd`（200+100=44、255+1=0）、
    `bitsSub`（借位 100-200=156、0-1=255）、`bitsBitAt`（含越界 8 返回 false）、`bitsSlice`、`concatBits`、`resizeUBits`
    在 L13a 与 Reference 两边共 15 条 `rfl` 全过。
- **相对宽度坐标残余（实测，未纳入成功断言）**：`module relSlice[w: Nat] { input a=UInt[w]; output b=Bool; output s=UInt[w];
  b := a.apply[w - 1]; s := a.slice[w - 1, 0] }` 在 `create[8]`：L13a 接受并生成 `assign b = a[7]; assign s = a[7:0];`；
  Reference 拒绝：`solve trait failed: Into[UInt[(w-1)-0+1], UInt[w]]`（无法把 `(w-1)+1` 与冻结/中性 `w` 归一化同一）。
  这是 B 根因（冻结宽度上的 Nat 计算不在两引擎/与类型等式间对齐）的直接延续，与设计文档 §18.2 的残余风险同族；
  不能把相对坐标切片标为已验证。
- `tests/hdl_typed_core_tests.rs` 增加 `parameterized_width_uint_ops_do_not_dangle`：构造参数化宽度 module
  （`a + x`、`a < x`，后续扩展到 `a.apply[0]`、`a.msb`、`a.slice[3,0]`），两引擎处理均无 error，并检查生成的 Verilog
  保留 `assign y = (a + x)`、`assign lt = (a < x)` 及切片/位选形状（8 位实例）。

### B.5 后续

- 上游根治仍是 [l13-typeclass-instance-nat-param-bug.md](l13-typeclass-instance-nat-param-bug.md) 的 trait/class Nat 参数冻结问题；
  那之后才可能安全地在算子体里用 `width` 做更多编译期计算（如 slices/concat 宽度归一化）。
- 新 typed 节点若把宽度值嵌入数据（如 `eSlice`、`eUBin`），必须避免对参数化宽度做模式匹配/可判定计算；
  具体应在实现 slice/concat 等下一个切片时逐个核查并加 gate。

## 问题 C（通过 `sint-design` 子 agent 探针发现）：`cirKey` 截断信息导致 `coreMuxBind` 错误跳过 `eMux`

### C.1 现象

`coreMuxBind`（`hdl-core.typort`）为了减少冗余 mux，会在两个分支值 `cirKey` 相等时**直接复用 then 分支**、
不再构造 `eMux(cond, then, else)`。但 S3a–S3d 的 `cirKey` 有两类不单射：

1. `eBitsLit(w, _)` / `eUIntLit(w, _)` / `eSIntLit(w, _)` 只编码宽度，**不编码位值**；
2. `eUBin(op, a, b)` / `eUCmp(op, a, b)` 只编码操作数，**不编码 operator tag**。

实测反例（存在 `target/agent-sint-litkey-probe.typort`，修前 41 行证明失败）：

```typort
module litMux {
    input sel = Bool
    output y = UInt[8]
    when sel { y := 0 } otherwise { y := 1 }
}
```

lowering 是 `Some`，但两个分支都是 `eUIntLit(8, ...)`，`cirKey` 都是 `UL:8` → `coreMuxBind` 省略 mux，
`y` 永远等于 then 分支 0；当 `sel=false` 时 denotation 得 0 而不是应得的 1。类似地
`when sel { y := a + b } otherwise { y := a & b }` 会把 `eUBin ubAdd` 与 `eUBin ubAnd` 视为相同 key，
错误折叠成 `a + b`。这不是证明表达力不足，而是**语义健全性漏洞**：错误 lowering 可被 `rfl` 接受。

### C.2 修复

- `cirKey` 新增 `bitToKeyChar` / `bitsKeyStr`（Bool/List 递归，把字面量每一位编码为 '0'/'1'）；
  `eBitsLit/eUIntLit/eSIntLit` 的 key 改为 `类型前缀:宽度:位串`，例如 `UL:8:01000000`。
- `eUBin` key 带 `ubinOpStr op`（`UB[+]` / `UB[&]` 等）；`eUCmp` key 带 `ucmpOpStr op`。
- 复核其余构造：`eBool` 已带值、`eVar` 带名、`eNot/eAnd/eOr/eXor/eEq/eNeq/eUNot/eMux` 结构完整、
  `eBitSel/eSlice` 带坐标、`eConcat` 递归、`eResize` 带目标宽度、8 个 shift 节点各自独立标签并带常量移位量或 amount key。
- 新增回归 `tests/hdl_typed_core_cirkey_tests.rs`（单测试，双引擎）：
  `litMux` 真/假两分支分别 `rfl` 证明输出为 `00000000` / `00000001`；`opMux_ok(sel,a,b)` 断言
  `if_then_else sel (bitsAdd a b) (bitsAnd a b)` 并按 `sel` 两分支 `rfl`；L13a full-prelude 与 L13a/Reference Backend 均无 error。

### C.3 规则化（今后新增 `TExpr` 构造子的必做项）

1. 任何新构造子都必须同步 `cirEval`、`coreEvalExpr`、`cirVL`、`cirCondVL`（若可能为 Bool）、`cirKey`、`cirReads`；
2. **`cirKey` 必须对构造子的所有语义相关字段单射**：包括字面量位值/宽度、op tag、常量索引/移位量、目标宽度、
   操作数与子表达式；类型索引若会区分语义（如宽度）也纳入 key；
3. 新增 mux/分支合并相关节点时加一条回归：两个只在 op 或字面量位值上不同的分支必须保留为 `eMux` 且两端分别 `rfl`；
4. 不能只依赖 y 类型检查保证去重安全——`cirKey` 相等是 lowering 去重的唯一依据。
