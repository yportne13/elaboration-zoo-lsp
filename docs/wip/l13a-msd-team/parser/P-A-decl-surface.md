# P-A 声明面：每个构造的归属层与 L12 增补清单

> parser-a · 2026-12-10 · 源码只读（src/ 未改）
> 目的：为「不再经 bridge 转 AST，改在 L12 上增补、新做一份 parser」逐条取证。
> 判定口径（取**最高层**，C ⊃ B ⊃ A）：
> **A** = parser 内即可脱糖成**现有** L12 AST，语义层不认识该构造；
> **B** = 必须新增/改 L12 AST 字段或变体（但语义层可不动）；
> **C** = B 之外还必须在 L12 **语义层**新增机制：parser 无论怎么写都做不完。
> C 再分两档：**C-硬** = 需要类型/值（parser 没有 Tm/Val/元变量）；**C-软** = 需要跨文件声明域或名称解析表（单文件 parser 看不到）。
>
> 一句话结论：声明面 15 行构造里 **A=5、C=10、纯 B=0**。每一个新增的声明 AST 字段都只是**载体**——单独加字段永远不够；其中 `class` 是 C-硬（Phase A 就是类型检查），其余是 C-软（需要 trait 表/命名空间表这类跨声明、跨文件状态）。

## 1 汇总表（产生点 / L13 语义落点 / L12 现状 / 判定）

| # | 构造 | L13 parser 产生点 | L13 语义落点（哪一层） | L12 现状 | 判定 |
|---|---|---|---|---|---|
| 1 | `Def`（含 `where` 脱糖） | p_def 1945-2013 | parser 内脱糖（where→隐式参数 1968-2013） | 同构（syntax 97-102） | **A** |
| 2 | `Println` | 2252-2256 | parser | 同构（syntax 103） | **A** |
| 3 | 普通 `enum` / `struct` | p_enum 2258-2291 / p_struct 2293-2325 | parser 内脱糖（struct→单构造子 `Name.mk` 2313-2324） | 同构（1000-1007） | **A** |
| 4 | `Derive` | p_derive_attr 3069-3084 + 3824-3830 | parser 出口统一展开（461-467/510-518 → expand_derives 3225-3327） | 无 `Decl::Derive`、p_decl_plain 1532-1543 无属性分支 | **A**（机制） |
| 5 | `Enum{is_trait}` | **parser 恒 false**（2285、2314） | elaborator 内部置 true（2573-2574） | L12 `Enum` 无该字段（104-108） | **A**（parser 侧不该有） |
| 6 | `Package` | p_package 3020-3035 | **elaborator** 2598-2605 设 `namespace_prefix` | 无 package/namespace（mod.rs:8） | **C-软** |
| 7 | `Import` | p_import 3037-3067 | **elaborator** 2607-2685 建 `import_map` | 无 import_map（grep 0） | **C-软** |
| 8 | `TraitDecl.supertraits` | 2413-2414 | **elaborator** 2501-2553（解析/合并/环检测） | 无字段、无槽位（syntax 110-114；mod.rs 859-866） | **C-软** |
| 9 | `TraitDecl.assoc_defaults` | 2419-2434（`type Elem (=T)` 脱糖 + 列表） | **elaborator** 2270-2305（impl 处补默认）+ 2564-2567 | 无字段/无表（grep 0） | **C-软** |
| 10 | `TraitDecl` 方法默认体 | 2400-2405（可选 `= body`） | **elaborator** 2245-2268 补缺失 + 2316-2324 排序 | 方法只有签名（113）；impl 按声明序 682-702 | **C-软** |
| 11 | `ImplDecl.inherent` | 2467-2519（无 `for` → inherent） | **elaborator** 2028-2141（`Type.method` 命名空间登记） | 有 `need_create` 但语义相反（parser 1068-1090；elab 607-629） | **C** |
| 12 | `ImplDecl` static 方法 | 2452-2464（`static`） | **elaborator** 2033-2034/2051-2057/2111-2128 | lexer 无 `static`（关键字表 109-124）；`Vec<Decl>` 无 bool（124） | **C**（载体 B） |
| 13 | `ImplDecl.from_class` | **parser 不产生**；只在 3591 由 class 展开设置 | **elaborator** 2238-2242 retain + 2316-2324 sort | grep 0 | **C** |
| 14 | `Class{items, traits}` | p_class 3336-3396（只产 `Decl::Class`） | **elaborator 两阶段** 2690-2835 | 无 class | **C-硬** |
| 15 | impl 体 `type X = T` | 2452-2464 + 2497-2502（追加为 trait 实参） | 与 #9 的尾部补默认耦合 2270-2305 | p_impl 只收 p_def（1058/1072） | **C-软** |

## 2 A 类逐条判据

**#1 Def / #2 Println。** L13 与 L12 的 `Decl::Def` 字段逐一相同（L13 syntax 300-305 vs L12 97-102），`Println` 亦然（306 / 103）。L13 的 `def` 语法增量三项：(a) `where T: Trait`——p_def 1946-1960 解析、1968-2013 **在 parser 内**脱糖成尾部隐式参数（名字 `_{trait}_{ty}` 1983、约束 `Raw::App(..., Icit::Impl)` 1986-2013；trait 方法体里的 `where` 同法 2347-2398）；(b) 算子名 `def +`（1955 的 `Ident or_far Op`，L12 926 只收 Ident）——名字槽同型，但中缀回写要 `symbol_table`（L13 elaboration 2068-2080/2348-2362，L12 无，属语义层 C-软）；(c) 花括号语句体 `{ ... }`（p_block_body 1962-1966，属 P-B 语句面）。判据：三者都不改 `Decl::Def`/`Decl::Println` 的 AST 形状，(a) 是纯脱糖，(b)(c) 的语义落在别的面；`Raw::Hole` 带 span（L13 2254/102）是 P-B 的 Raw 差异，不是 Decl 差异。

**#3 普通 enum/struct。** `struct X {f: T}` 在 parser 内变成单构造子 `X.mk` 的 `Decl::Enum`（2313-2324，字段全 `Icit::Expl`），与 L12 p_struct 1000-1007 同构；GADT 索引构造子的 `-> T` 也已在两边 AST（L13 2274-2279 / L12 syntax 107）。判据：纯语法重排。

**#4 Derive。** L13 的 parser 出口就把它消掉了：`parser` 461-467 与 `parser_with_macros` 510-518 都调 `expand_derives`（3225-3327），而 elaborator 与 run 对残余 `Decl::Derive` **直接 panic**（elaboration.rs 2687-2688、mod.rs 4805-4807）。判据：L13 自己已把 Derive 判为「解析期构造」；L12 侧缺的不是词法（两边 `op()` 的 `!..='\''` 字符区间都含 `#`，L13 lex 266-274 / L12 lex 251-260），而是 p_decl_plain 1532-1543 没有属性分支、AST 没有 `Decl::Derive`。两点依赖：生成物用到 `inherent` 与 `(Decl,bool)`（derive.rs 612-623、954-967、606-611）→ 落到 #11/#12；`#[derive] class` 走 legacy 展开（3268-3276 → expand_classes_legacy 3717-3732），产出的 trait impl 仍带 `from_class: true`（3591）→ 落到 #13；HDL 派生用 `Raw::Nat`（986-988）→ 属 P-B 表达式面。

**#5 Enum{is_trait}。** L13 parser 的两个产生点都写死 `is_trait: false`（p_enum 2285、p_struct 2314）；true 只由 elaborator 在 trait 脱糖时构造（2573-2574）。它的两个消费点都在语义/显示层：跳过构造子良构性检查（2003-2010）与 pretty 区分 `trait`/`struct`（mod.rs 2351-2417）。判据：这不是用户语法，parser 侧不需要该字段；若同步 L13 的 `check_ctor_wf`（L13 有，L12 enum 臂 371-536 没有），才需要 `Decl::Enum.is_trait` 作内部标志，且 `Tm::Sum/Val::Sum` 的 is_trait（mod.rs 2351/3539）也要补——那是核心 AST，不是 parser。

## 3 C 类逐条判据

**#6 Package。** 语义在 elaborator：2598-2605 把 `cxt.namespace_prefix` 设成包名并把包注册进 `namespaces`（cxt.rs 333-334）；随后每个 decl 进 `infer` 时被 `prefix_decl_name`（54-108）改写**声明名**，而**引用**侧靠查找顺序 3133-3150（exact > import_map > namespace_prefix > 后缀回退）、3302-3310 解决。L12 的 Cxt 没有这两个字段，mod.rs:8 明说 namespace 不在继承面内。判据：只要文件里有同包内互相引用（`def f = g`），改写名字就必须同时改写引用或让查找端识别前缀——这是名称解析层，不是语法；parser 虽能看到整文件，但看不到 prelude 的键与前序文件的包。

**#7 Import。** 语义 2607-2685：wildcard 要**枚举现有关键集合** `cxt.decl`（2629-2642，形状 `pkg.` 前缀匹配），单名 import 被显式拒绝（2615-2622），别名冲突在写入时报错（2672-2684），别名表落在 `Infer::import_map`（2025）并只在查找端生效（3135-3142）。判据：目标键集合只有在「已装载范围」（含 prelude）里才存在；单文件 parser 不可能做，做成 loader 预处理也是新名称解析层。

**#8 supertraits。** parser 只把名字列表交出去（2413-2414）；语义 2501-2553 才做三件事：按 `namespace_prefix` 解析限定名（2506-2517）、DFS 传递合并 + 环检测（2518-2553）、把方法并入记录 enum 的构造子字段（2579-2591），并把 resolved supertraits 存进 `trait_definition` 的第 3 槽（1982 五元组）。L12 的 `Decl::TraitDecl` 只有 `methods`（syntax 110-114），`trait_definition` 是三元组（mod.rs 859-866），既无环检测也无方法合并。判据：合并对象是**别的 trait 的方法表**（可能来自 prelude），parser 无此表。

**#9 assoc_defaults。** parser 侧的脱糖是真的：`type Elem (= 默认)` → 追加 `[Elem: outParam(Type 0)]` 隐式参 + 记一条 `assoc_defaults`（2419-2434）。但消费在 impl：2270-2305 按「缺的关联类型在尾部、按声明顺序补默认值」填空，默认表在 2564-2567 建立；impl 里的 `type X = T` 还被 parser 直接追加成**位置性** trait 实参（2497-2502）。判据：要不要补、补第几个，取决于 trait 参数表与 impl 实参个数；parser 只能产字段，不能决定补。

**#10 默认体。** parser 只是可选地多解析一个 `= body`（2400-2405）；语义在 impl：2245-2268 用 trait 方法表补缺失方法（无默认体则报错 2261-2266），2316-2324 按 trait 方法序 `sort_by_key` 对齐记录字段（不排序会把方法绑到错字段）。L12 的 trait 方法无体（113），impl 按声明序构造记录（682-702），既无补也无序。**L13a 已实证**：ast.rs 109-115 给方法加 `Option<Raw>`，elaboration.rs 653-704 实现「按 trait 序补默认」——即便这样仍缺 `sort_by_key`（L13a 里 0 命中）。判据：同一 trait 的不同 impl 缺不同方法，parser 无法预判（除非拿 loader 的 trait 表做源级改写，仍是新预处理层）。

**#11 inherent impl。** 语法 L12 **已有**（无 `for` 的 `impl T { ... }` → `need_create: true` + 合成 trait 名，parser 1068-1090），但语义相反：L12 走 607-629——先合成 `TraitDecl`，再把它登记成 trait **记录实例**（`$inherent$T` + 一串 Debug 名，见 664）；L13 走 2028-2141——把每个实例方法以 `Type.method` 登记成 def（首参 `this` 2085-2098）、static 走 2111-2128、并从实例分派里排除（2051-2057）、逐方法错误隔离（2061-2141）。L12 全章没有 `Type.method` 命名空间（无 namespace，mod.rs:8）。判据：`x.m` 能分派到 `Type.m` 是登记 + 查找机制；parser 只能把「这是 inherent」这个 bool 交出去。

**#12 static def。** parser 只在 impl 体与 class 体识别 `static`（p_impl_body_item 2452-2464、p_class_body_item 3338-3339）；语义全在 2033-2034/2051-2057/2111-2128（不挂 `this`、只允许 `Type.m` 限定访问、不进实例分派）。L12 lexer 关键字表 14 项里没有 `static`（109-124），`ImplDecl.methods` 是 `Vec<Decl>`（124）无布尔位——bridge 正是把它记成语义损失（bridge.rs 373-378）。判据：bool 只是载体（B）；语料中 `static def` 只出现在 class 体（class_tests.rs 226-227、mod.rs 8806），class 为 C-硬，故判 C。

**#13 from_class。** 它不是用户语法：唯一赋值点 3591 在 `expand_class_decls` 内，而该函数的调度权在 elaborator（2823-2825）。它的作用是门控两条归一化：2238-2242 `retain`（丢掉 trait 没声明的方法与 static）、2316-2324 `sort_by_key`（按 trait 字段序重排），以及 2339-2377 让 class 方法引用已登记的 `Type.method` 而不重精化。L12 grep 0 命中，L12 也无 trait 方法序可依。判据：`from_class` 一旦丢了（bridge.rs 362-365）就只剩位置序，判定门控随即 Err（mod.rs 2850-2854）——这就是当前 alu 的误报根因；恢复它需要 trait 表，属语义层。

**#14 class。** parser 只产 `Decl::Class`（p_class 3390-3393；p_decl 3826-3832 都不展开），**普通 class 已不在 parser 展开**（3711-3716 的注释与 `expand_classes_legacy` 仅被 derive 调用 3268-3276）。语义是两阶段：Phase A（2690-2834）在 struct 不存在时逐项检查字段值、把无标注字段的类型**从值推断出来**（2735-2805，含 `bn: BindingName` 隐式绑定 2708-2712），Phase B（2823-2833）才调 `expand_class_decls`（3453-3596：struct 3485-3495、`Name.create` 3497-3564、固有 impl 3566-3580、header 每个 trait 的 impl 3582-3593）。判据：Phase A 需要 Tm/Val/元变量与上下文，parser 没有 → **C-硬**；因此 AST 必须有 `Decl::Class`+`ClassItem` 作为载体，`from_class` 也必须存在。

**#15 impl 体的 `type X = T`。** 2452-2464 解析、2497-2502 追加进 `trait_params`（位置性，不按名匹配），与 #9 的「缺省补尾部」互相依赖（2292 注释明说「缺的关联类型是尾部、按序补」）。L12 的 p_impl 只收 p_def（1058/1072）。判据：同 #9。

## 4 若在 L12 AST 上增补：必须新增的字段/变体（为什么不能脱糖）

| 项 | 类型 | 为什么不能脱糖 | 证据 |
|---|---|---|---|
| `Decl::Package` | `{ path: Vec<Span<SmolStr>> }` | 前缀是**模式**而非名字：改写声明名之外还要让引用侧识别前缀；parser 看不到 prelude/前序文件键 | 3020-3035；elab 1469-1477、2598-2605、3133-3150 |
| `Decl::Import` | `{ prefix: Vec<SmolStr>, names: Vec<SmolStr>, wildcard: bool }` | 三种形态的合法性/别名表依赖现存声明键集合 | 3037-3067；2607-2685 |
| `Decl::Class` + `ClassItem` | `{ name, params, items: Vec<ClassItem>, traits: Vec<(Span<SmolStr>, Vec<Raw>)> }`；`Field(Span,Raw,Raw)/Method(Decl,bool)/Stmt(Raw)` | Phase A 要在 struct 存在前做类型检查；items 的顺序就是绑定顺序 | 3336-3396；syntax 342-356；2690-2834 |
| `TraitDecl.supertraits` | `Vec<Span<SmolStr>>` | 解析、传递合并、环检测都在 elaborator | 2413-2414；2501-2553 |
| `TraitDecl.assoc_defaults` | `Vec<(SmolStr, Option<Raw>)>` | 默认值在 impl 处按尾部顺序消费 | 2419-2434；2270-2305 |
| `TraitDecl.methods` 元素加默认体 | `(Span, Vec<...>, Raw, Option<Raw>)` | 补哪些方法取决于 impl；L13a 已实证 | L13 2400-2405；L13a ast.rs 109-115 / elab 653-704 |
| `ImplDecl.methods` 加 static 位 | `Vec<(Decl, bool)>` | 语义是「不挂 this、仅限定访问、不进分派」，L12 数组无位可放 | 2452-2464；2033-2128；bridge.rs 373-378 |
| `ImplDecl.inherent` | `bool`（与 L12 `need_create` 分开） | L12 的 `need_create` 走「合成 trait + 记录实例」，语义与 L13 固有 impl 相反，不能复用 | 2467-2519；L12 1068-1090/607-629；L13 2028-2141 |
| `ImplDecl.from_class` | `bool` | 只在语义层 class 展开时产生，门控 retain/sort | 3591；2238-2242/2316-2324 |
| 条件：`Decl::Enum.is_trait` | `bool` | 仅当移植 `check_ctor_wf` 时需要；parser 恒 false | 2285/2314；2573-2574；2003-2010 |

不改 AST、但语义层要补的两项：`def +` 的中缀回写（L13 `symbol_table` 2068-2080/2348-2362，L12 无）；impl 体内 `type X = T` 的位置性（2497-2502，随 #9）。

跨面但与本面绑定：`Raw::Tm(Rc<Tm>, Rc<Val>)`（class Phase B 复用已检查项，syntax 113-118；parser 从不产生）属 P-B；`Raw::Nat`（derive.rs 986-988 需要）属 P-B。`DeclTm` 也需补 `Package/Import/Class` 三臂（L13 mod.rs 644-648；L12 只有 5 臂 mod.rs 200-208）。

## 5 体量（声明面）

- **parser 侧**约 930 行：package/import 3020-3067（48）＋ derive 属性 3069-3084（16）＋ `expand_derives` 3225-3327（103）＋ class 3336-3732（约 397，其中 AST→AST 的 3510-3708 可整段搬）＋ trait/impl 2328-2519（192）＋ p_decl 3734-3838（105）＋ p_def 的 where/算子名/花括号体增量 1945-2013（约 68；L12 同名函数 923-942 为 20 行）。另 `derive.rs` 1412 行可整文件搬（只依赖 Decl/Raw/BundleSet）。
- **L12 elaborator 侧**约 890 行：ImplDecl 臂 2025-2499（475）＋ TraitDecl 2501-2596（96）＋ Package/Import 2598-2685（88）＋ Class 2690-2835（146）＋ `prefix_decl_name` 54-108（55）＋ 查找钩子 3133-3150/3302-3310（约 30）。L13a 已有默认体填充（653-704）可省一段。
- **AST 触点**：L12 的 `Decl::` 匹配 47 处（elaboration 10、machine 13、surface 5、syntax 4、mod 5、parser 10），新增变体要逐一过；twin `bump_spine_iter/machine.rs`（2027/2088/2123 已有对应臂）按 AGENTS.md 必须同步。
- 结论：声明面**没有一项**是「只加 AST 字段就够」的（纯 B=0）。5 项 A 可由新 parser 独立完成；10 项 C 必须在 L12 语义层重建（#14 class 是 C-硬，任何 parser 方案都躲不开 Phase A）。与 P-00 §3-O1 的差异点：O1 设想「归一化搬进 parser（带 trait 表）」——trait 表归一化至少需要 loader 级预处理，而 class Phase A 只能进 elaborator。
