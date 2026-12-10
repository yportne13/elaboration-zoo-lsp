# P-00：AST 边界该挪到哪一侧（成本模型与推荐）

> lead 独立测算 · 2026-12-10 · 源码只读
> 背景：决定不再用 bridge 转 AST，改为在 L12 基础上增补、新做一份 parser。本文量化三条边界方案的代价，
> 供决策；各面的逐条证据见 P-A / P-B / P-C。

## 1 桥为什么必然丢信息（一句话）

L13a 想要 L13 的**表面**（parser + 宏 + class/module 脱糖）和 L12 的**语义**（elaborator）。
两套 AST 不同，AST 边界必须落在某处。当前落在**中间**（bridge.rs），而 L13 的**归一化**
（impl 的 retain/sort_by_key、supertrait 方法合并、assoc default、static 处理、命名空间键）
**在 L13 的 elaborator 里**——桥跨过去时把它留在了对岸，于是桥只能诚实地报损失。

⇒ 三条方案 = 边界三种落法：

| 方案 | 边界 | 要做的事 | 归一化由谁做 |
|---|---|---|---|
| **O1** 新 parser（用户提议） | L13 parser → **L12 AST** | 把 7245 行 parser 副本改产出 L12 AST；AST 增补；脱糖保留；归一化搬到 parser | parser（要带 trait 表） |
| **O2** 挪边界进 elaborator | **s13 AST** → L12 elaborator | 让 L13a 的 elaborator 直接吃 s13 AST | elaborator（**可逐字移植 L13 的代码**） |
| **O3** 留在桥里补归一化 | 现状 | 桥补 trait 表 + retain/sort | bridge（仍是一张损失表） |

## 2 站点计数（改动的粗略体量）

| 指标 | 数量 | 说明 |
|---|---|---|
| L13 parser 构造 Raw::* | **357** | O1 要逐个改产出类型（机械，编译器可导） |
| L12 非 parser 消费 Raw::* | **166** | O2 要把这些消费点改成吃 s13 Raw（machine.rs 67、elaboration.rs 65） |
| L13a 非 parser 消费 Raw::* | **132** | = elaboration.rs 105 + raw_pretty 13 + surface 14 ← **O2 的真实工作面** |
| bridge.rs 引用 s13::* | **110** | O1/O2 成功后整文件（884 行）删除 |
| L13 parser 总行数 | **7245** | O1 的工作母体（L13a 里已是同构副本 7255 行） |

⇒ **O2 的工作面（约 132 处 + Decl 臂）比 O1（约 357 处 + AST 增补 + 归一化搬迁）小 2~3 倍**，
而且 O2 能把 L13 的归一化**逐字复制**（那段代码本来就是对着 s13 AST 写的）。

## 3 各方案必须单独解决的硬点

### O1（新 parser 在 L12 上增补）

1. **AST 增补（不可脱糖）**：Raw::Nat（原生长字面量，脱糖成 succ^n zero 会毁性能）、
   Sum.is_inductive、SumCase.is_trait、Obj 的可选字段、U/Hole 的 span、
   Pattern 的 Either（名参）、TraitDecl 的 supertraits/assoc_defaults/默认体、ImplDecl 的 static 标记。
2. **归一化搬进 parser**：class 的 trait impl 要 retain/sort，需要 **trait 方法序** —— parser 必须维护一张
   trait 名 → 方法序 的表（同文件或前序文件声明的 trait 足够，语言禁前向引用）。
3. **package/import**：L12 的 Decls 键是裸 SmolStr，没有命名空间。parser 侧可做**限定名改写**
   （按 import 把引用重写成 pkg.name），但这是**跨文件预处理**而不是纯语法：必须先建导入表再解析。
4. **Raw::Tm（class Phase B 复用已检查项）**：这是 L13 的性能优化（避免字段二次精化）。
   O1 若保留该机制，L12 AST 要能装 Tm/Val（L13a 自己的类型，可行）；不保留则 class 字段被精化两次。

### O2（边界挪进 elaborator）

1. **Raw::Tm 不可复用**：它持有的是 **L13 的** Rc<Tm>/Rc<Val>（arena 血统），与 L13a 自己的 Tm/Val
   不同型 ⇒ class Phase B 的复用已检查项必须重做（或退回二次精化，正确性不变、慢一点）。
2. **elaborator 要吃 s13 的 Decl 臂**：Package/Import/Derive/Class 在 L13 里由 elaborator 处理，
   移植那部分即可顺带把命名空间语义带过来 —— 这是 O2 相对 O1 的**额外收益**：package/import 不再需要
   parser 侧改写，而是走 L13 的成熟路径。
3. 需要 surface / inlay / raw_pretty 等观察面同步（14 + 13 处）。

## 4 推荐

**推荐 O2**（把边界挪进 elaborator，让 L13a 的 elaborator 直接消费 s13 AST）：

- 工作面小：132 处 vs 357 处；
- 归一化**逐字移植**（L13 的 elaboration.rs:2238-2244 / 2316-2324 本来就是 s13 口径），
  不必重新推导，也不会像桥那样只能报损失；
- package/import 走 L13 成熟路径，省掉 parser 侧的跨文件导入表；
- 删除 bridge.rs（884 行）+ L13a_hybrid/ast.rs，损失表与语义损失概念**整体消失**。

若坚持 O1（新 parser 产出 L12 AST），代价清单就是 §3-O1 的四项，其中 1、2、3 不可省
（AST 增补 / 归一化搬进 parser / 跨文件导入改写），估算为 O2 的 2~3 倍，且会把同一套归一化逻辑写第二遍。

## 5 方案共同验证闸门（不管选哪个都必须过）

1. examples 五个：alu 必须 Ok（当前因桥误报而 Err）；adder_proof / theorem_proving / typeclass_complex 保持 Ok；
   hdl_ops 是独立缺陷（HDL 内建字段），不作为本改动的验收项。
2. 594 例语料：np=ok 的 37 个真实缺口里，属于解析/桥的 26 个必须下降；语义面 9 个允许保留但要逐条列出。
3. cargo test --features l13a --lib 与 --features twins,l13a --lib 全绿；tests/l13a_prefix_example.rs 保持绿。
4. 编译后 bridge.rs 若删除，BridgeReport 的消费者（l13a CLI 的 bridge= 记账、parse_and_drop_gate）要一并改。

## 6 决定性证据：class 的 Phase A 需要类型检查器（推翻 O1 的「归一化搬进 parser」）

parser-a 查明（`P-A-decl-surface.md`）：

| 事实 | 位置 | 含义 |
|---|---|---|
| parser 只产出 `Decl::Class`，**普通 class 明确不在 parser 展开** | `L13 parser mod.rs:3390-3393`、`3711-3716` | parser 打完就交棒 |
| **Phase A** 在 struct 存在**之前**用**类型检查**推断无标注字段类型 | `L13 elaboration.rs:2690-2834` | 需要 elaborator 的 `check`/`eval`，parser 无法独立完成 |
| 只有 **Phase B** 才调 `expand_class_decls` 产出 struct/create/inherent impl/trait impl | `elaboration.rs:2823-2833` | 脱糖的产物反而是 elaborator 生成的 |

⇒ **O1（新 parser 产出 L12 AST）在 `class` 上不可行**：parser 必须回调类型检查器才能知道字段类型，
这正是 O2 的形状（parser 产出 `Decl::Class`，elaborator 两阶段展开）。

parser-a 的其余结论（同样支撑 O2）：

- `Derive` 是 **A 类**（parser 出口全量展开：`mod.rs:461-467/510-518 → expand_derives:3225-3327`），且 elaborator/run 对残余 `Decl::Derive` **直接 panic**（`elaboration.rs:2687-2688`、`mod.rs:4805-4807`）⇒ 这条**必须**在 parser 做，与边界选择无关。
- `def` 的 `where T: Trait` 是解析期脱糖（`p_def:1968-2013` → 尾部隐式参数），产物全是 L12 已有构造 ⇒ A 类。
- `TraitDecl` 三件套 + `from_class` 是 **C 类**：supertraits 的传递合并与环检测（`2501-2553`）、assoc_defaults 尾部补（`2270-2305`）、默认体填充 + trait 序 sort（`2245-2268/2316-2324`）、from_class 的 retain/sort（`2238-2242/2316-2324`）全部在 elaborator；而 **L12 的 `trait_definition` 只有三元组**（`mod.rs:859-866`），五个槽位全无 —— `alu` 的误报根因即此。

声明面 15 个构造的分类（C ⊃ B ⊃ A）：**A=5、C=10、纯 B=0**。

**纯 B=0 这条最要紧**：声明面没有任何一项能只靠「新 parser」或只靠「给 AST 加字段」解决——
每一项要么 parser 内可做、要么必须进语义层。**加字段只是载体**，语义必须有人接。

体量（parser-a 估计）：parser 侧 ≈930 行（`derive.rs` 1412 行可整文件搬）；L12 elaborator 侧 ≈890 行；
AST 必增 9 项 + 1 条件项；`L12 Decl::` 触点 47 处（twin `machine.rs` 需同步）。

## 7 parser-c 的证据：宏引擎是「复制」不是「增补」，但**缺中缀表达式语法**（致命前置）

### 7.1 宏引擎：几乎逐行相同（不构成成本）

`macros.rs` L12 365 行 vs L13 381 行，逐行对比差异只有 3 类：`SmolStr`→`String`、
`Name` 臂的深度守卫（L13 `91-103`，约 21 行 / 1 站点）、可见性。fragment 种类、`#[macro_export]`、
`$body:Expr` **L12 全都有**（L12 `1369-1377/1407`、`macros:82-148`）。且 L12 用 `splice_transcriber`
直接拼 token（`219-290`），L13 改成整串重词法（`334/1840`）——**L12 反而更省**。

⇒ 宏这块**没有增补成本**，是复制关系。

### 7.2 `module` 根本不在 parser 里

`module` 是 **prelude 的 `macro_rules!`**（`hdl-macros.typort:769-913`，3 臂），展开成 `class … impl Module`。
`p_class` 只产出 `Decl::Class`（`3336-3396`），而展开（`3453-3596`）需要 Phase A 推断（elab `2745-2792`）
+ trait 方法表（`2238-2242 / 2316-2324`）⇒ **class 展开是 C 类，AST 只是载体（B）**。
`alu` 的误报就是 `from_class` 这点信息在这里丢了（`bridge.rs 362-365` + 门控 `2850-2854`）。

### 7.3 `calc` / `when` / `switch` 对 parser 的额外要求

- `calc` 需要 **`by` 关键字**（L12 的宏关键字表 `109-124` 没有，L13 有 4 处站点），
  并依赖「同缩进断行」这条承重设计（L13 `1460-1466` + 词法缩进 `294-312`）；
- `when`/`switch` 的宏把 `$({$body})*` 交出来，parser 侧必须有 **`{e} → e` 的 `p_concat` 原子**
（L13 `928-948`），而 L12 的 `p_atom1` **没有 `{` 原子**。

### 7.4 **致命前置：L12 完全不解析中缀运算符**（已核实）

| 指标 | L12 parser | L13 parser |
|---|---|---|
| `Op` / `expr_bp` / `binding_power` / `infix` 命中 | **0** | **29** |
| 表达式语法 | 只有应用/原子 | `expr_bp`（`968-1260`）+ 前缀/后缀/中缀 binding power 三张表（`1262-1314`） |

运算符在 L13 的 parser 内**就地脱糖**（`infix_binding_power` → `Raw::app(lhs, Raw::Var(op))`，见 `1132-1136`），
所以两套 AST 的 `Raw` 里都**没有** Op 变体 —— 差异纯粹在**语法层**。

⇒ **O1 的真实代价必须再加上「把整个运算符表达式语法搬进 L12 parser」**（约 344 行 + 与语句块/宏的交界），
而这块语法在 L13a 的 `parser/` 副本里**已经是现成的**。这是 O2 相对 O1 的又一条压倒性优势：
**O2 的 parser 侧工作量 = 0**（parser 保持 L13 的），代价只在 elaborator 的 `Raw` 消费点（132 处）。

### 7.5 parser-c 的分面判定与体量

本面 12 项：**A=8、B=2（class 载体 / derive 产物）、C=1（class 展开）**，另 1 项（`module`）不是 parser 构造。
真成本：`derive` 1515 行搬迁、`class` 410 行 + 146 行 C-硬、语句块 196 行、跨文件宏表约 80 行新增
（+ 4 元状态穿线 6 处），**外加 7.4 的运算符语法**（若不选 O2）。
