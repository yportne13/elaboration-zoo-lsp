# P-01：三面合成 —— 方案定论与分阶段落地

> lead 合成 · 2026-12-10 · 证据见 P-A（声明面）、P-B（表达式/模式/词法面）、P-C（宏/脱糖面）

## 1 三面汇总（每个构造 → A/B/C，带位置证据）

| 面 | 构造 | 判定 | 关键证据 |
|---|---|---|---|
| 声明 | `Derive` | **A** | parser 出口全量展开 `expand_derives`（mod.rs 461-467/510-518 → 3225-3327）；elaborator/run 对残余 `Decl::Derive` **panic**（elaboration.rs 2687-2688） |
| 声明 | `def` 的 `where T: Trait` | **A** | 解析期脱糖成尾部隐式参数（p_def 1968-2013），产物全是 L12 已有构造 |
| 声明 | `class` | **C**（外壳 B） | parser 只产 `Decl::Class`（3390-3393、3711-3716）；**Phase A 需要类型检查**推断无标注字段类型（elab 2690-2834），Phase B 才 `expand_class_decls`（2823-2833） |
| 声明 | `TraitDecl` 三件套（supertraits / assoc_defaults / 默认体） | **C** | supertraits 传递合并 + 环检测（2501-2553）、assoc_defaults（2270-2305）、默认体填充（2245-2268/2316-2324）；**L12 的 trait_definition 只有三元组**（mod.rs 859-866） |
| 声明 | `impl` 的 static 位 / `from_class` | **C** | from_class 的 retain/sort（2238-2242/2316-2324）；`alu` 误报根因（bridge 362-365 + 门控 2850-2854） |
| 宏/脱糖 | 宏引擎本身 | 复制 | L12 365 行 vs L13 381 行，差异仅 SmolStr→String、Name 臂深度守卫、可见性；fragment 种类 / `#[macro_export]` / `$body:Expr` **L12 全有** |
| 宏/脱糖 | `module` | **非 parser 构造** | 是 prelude `macro_rules!`（hdl-macros 769-913）展开成 `class … impl Module` |
| 宏/脱糖 | `calc` / `when` / `switch` | A + 前置 | `calc` 要 `by` 关键字（L12 宏表 109-124 无）；`when/switch` 要 `{e}→e` 的 `p_concat` 原子（L13 928-948），L12 `p_atom1` 无 `{` 原子 |
| 表达式 | 中缀运算符 `expr_bp` | **A**（脱糖到 Obj/App） | L13 `968-1242`（≈275 行）+ 三张 binding-power 表（1262-1314）；语义前提 `trait_wrap` 已在 L12（elaboration 792/1020） |
| 表达式 | `Raw::Nat` | **A**（脱糖） | L12 `Raw::Nat`/`Val::Nat` **双 0**；bridge 502-529 已把字面量脱糖成 `Nat.zero`/`Nat.succ` 链并论证不被局部 binder 捕获；**语料里无 ≥4 位字面量 ⇒ 代价≈0** |
| 表达式 | `Raw::Tm`（class Phase B） | 仅 elaborator 可造 | parser 零构造；它持有 L13 的 `Rc<Tm>/Rc<Val>`，与 L13a 自己类型不同 ⇒ 需重做 |
| 模式 | `Pattern` 名参 `[name=x]` | **C-硬** | L12 的名参机器**本来**全有（App/Lam：elaboration 70-74/1125、parser 632-636/666-667），唯一缺口是 `Pattern` 只带 `Icit`；名字要经构造子 Π telescope 解引用（L13 insert_until_go 580-604），且 `PatternDetail` 需要 `(var, param_name)` 回写 `Either::Name`（L13 426-435/805-843），**L12 的 PatternDetail 无名字槽**（mod 245-249） |
| 词法 | `lex.rs` | **必须整份继承 L13** | 4 条硬耦合：`EndLine` 带缩进 + `MacroState` 四元组；`:=` 在 L13 是 `Op`、L12 是 `AssignEq`（宏匹配按 kind+text 精确比较）；`.`/`,` 独立 token；Eof+BOM。L13a 的 `lex.rs` 与 L13 **sha256 一致** |

## 2 三条硬结论

1. **纯 B = 0**（声明面）／**AST 净增补 0 个新变体**（表达式面）。给 AST 加字段只是**载体**；语义必须有人接。
2. **`class` 必须在 elaborator 里完成**（Phase A 用类型检查器推断字段类型），parser 只能交棒。
3. **L12 的 parser 缺整段表达式语法**（`Op`/`expr_bp`/`binding_power` = 0 命中），而**词法又必须整份用 L13 的**。

## 3 方案定论

### 3.1 O1（新 parser 产出 L12 AST）被三条证据同时否定

- 它必须**继承 L13 的整个 lexer**（L12 lexer 不可增补：4 条硬耦合）；
- 它必须**搬进 L13 的整段表达式语法**（`expr_bp` ≈275 行 + 三张表）与语句块（196 行）、`{` 原子；
- 它**仍然做不了 `class`**（Phase A 要类型检查器）⇒ 归一化无论如何要落在 elaborator。

⇒ O1 的真实形态 = **把 L13 的 parser 副本重新产出 L12 AST（357 处构造点）+ 仍然要把语义搬去 elaborator**。
也就是说 O1 = O2 **再加上**一次全 parser 的 retarget，是严格更贵的那种。

### 3.2 采纳 **O2**：边界挪进 elaborator（parser 产出 `s13` AST，elaborator 直接消费）

- **parser 侧零改动**（L13a 的 `parser/` 副本本来就是 `s13` 产出，且 lex.rs 与 L13 sha256 一致）；
- 工作面 = elaborator 侧 **132 处** `Raw` 消费点（elaboration 105 + raw_pretty 13 + surface 14）+ `Decl` 臂；
- **归一化可逐字移植** L13 的 `elaboration.rs:2238-2244 / 2316-2324`（本来就是 s13 口径）；
- `package`/`import` 走 L13 的成熟路径，不需要 parser 侧跨文件导入表；
- 删除 `bridge.rs`（884 行，`s13::` 引用 110 处）与 `L13a_hybrid/ast.rs`，**语义损失概念整体消失**。

## 4 分阶段落地（每阶段都有可验证判词）

| 阶段 | 内容 | 验收判词 |
|---|---|---|
| **S1** | elaborator 吃 `s13::Decl` 臂：`Def`/`Println`/`Enum{is_trait}` 先通 | `prefix_19` 仍 Ok；`cargo test --features l13a --lib` 全绿 |
| **S2** | `Raw` 消费点改吃 `s13::Raw`（132 处）：`Nat` 走 bridge 同款脱糖、`U/Hole` span、`Obj` 的 `Option` | 同上 + `examples/theorem_proving` Ok |
| **S3** | `TraitDecl` 三件套 + `from_class` 归一化（移植 L13 2238-2244/2316-2324） | **`examples/alu.typort` 判 Ok**（当前 Err 就是这条） |
| **S4** | `class` Phase A/B（移植 L13 2690-2833）+ `Pattern` 名参（`PatternDetail` 加名字槽，C-硬） | `examples/hdl_ops` 的错误从桥变成真类型错误或 Ok；`named-arg` 损失类消失 |
| **S5** | 删除 `bridge.rs` + `ast.rs`；改 `BridgeReport` 消费者（CLI `bridge=` 记账、`parse_and_drop_gate`）；`l13a matrix` 记账口径同步 | 全量测试 + 594 例矩阵：解析/桥类 26 个缺口须下降 |

> 阶段划分依据：S1/S2 是纯类型层搬运（编译器可导、零语义风险）；S3 是这次 `alu` 的直接修复；
> S4 才是真正的新机制（class 两阶段 + PatternDetail 名字槽）；S5 是收尾删除。任何一阶段失败都可以停在上一阶段，
> 不会出现「两种 AST 并存且都不完整」的中间态——因为 parser 产出始终是 `s13`，桥在 S5 之前仍可作为对照。

## 5 风险与诚实清单

1. **`Raw::Tm` 必须重做**：它持有 L13 的 `Rc<Tm>/Rc<Val>`，与 L13a 的 `Tm`/`Val` 不同型。退路是 class Phase B 对字段二次精化（正确性不变、慢一点），与 S4 一起评估。
2. **`PatternDetail` 加名字槽是 C-硬**：它影响模式编译器（`pattern_match.rs`）、`bind_count`/槽位布局与 `unify` 的分支比较；必须与 L13 的同名字段逐项对齐，并跑 `l13a_compose_regression`（闭合假定理守卫）与 twins parity。
3. **性能**：S1/S2 是类型层改动，不改求值路径；S3 的归一化会减少判等失败（`alu` 类误报消失），但会让 class 派生 impl 多一遍 retain/sort（O(方法数)/decl，可忽略）。
4. **不得回退既有修复**：`tests/l13a_prefix_example.rs`（§19 的红灯测试）必须在每个阶段保持绿；`--features twins,l13a --lib` 的 1334 项必须保持全绿（`L13_namespace/bump_spine_iter/machine.rs` 若跟着改要成对）。
