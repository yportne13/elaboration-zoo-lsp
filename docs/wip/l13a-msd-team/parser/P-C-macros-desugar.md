# P-C 宏与脱糖面：宏引擎、derive、class/module、prelude 宏

> parser-c · 2026-12-10 · 源码只读（src/ 未改）
> 目的：为「不再经 bridge 转 AST，改在 L12 上增补、新做一份 parser」逐条取证。
> 判定口径同 P-A（取**最高层**，C ⊃ B ⊃ A）：
> **A** = parser 内即可脱糖成**现有** L12 AST；**B** = 必须新增/改 L12 AST 字段或变体（语义层可不动）；
> **C** = 还必须 L12 **语义层**新增机制（**C-硬** = 需要 Tm/Val/元变量；**C-软** = 需要跨文件声明域/名称表）。
>
> 一句话结论：**宏引擎本身是 A，且是「复制」不是「增补」——L13 相对 L12 净差 16 行**。
> 真正的工作量在宏**基础设施**（跨文件宏表，A，约 80 行）与**脱糖消费者**：
> derive 1412 行（机制 A + 产物 B）、class/module 约 400 行 parser 侧（载体 B + 展开 C-硬）、
> 语句块 196 行（A）。prelude 宏（calc / when / switch / for / module）全是**数据**，可整份复用，
> 但它们把 5 条 parser 能力变成硬前置——其中「中缀表达式」在 L12 里**完全不存在**（属 P-B 面，本面只标前置）。

## 0 汇总表

| # | 构造 | L13 产生/消费点 | L12 现状 | 判定 |
|---|---|---|---|---|
| 1 | macro_rules 引擎（matcher/transcriber） | macros.rs 11-380 / L12 macros.rs 17-365 | **已有，逐行同构** | **A**（净差 16 行） |
| 2 | 命名片段 $x: Expr | macros.rs 82-148 | **已有**（MacroFragment::Name） | **A** |
| 3 | #[macro_export] | p_macro_export_attr 2962-2968；哨兵 2997-2999 | **已有**（1369-1377 / 哨兵 1407），**无人消费** | **A** |
| 4 | 跨文件宏表（exports 累积） | parser_with_macros 472-529；过滤 506-509 | **无**（只有 parser 353 / parser_with_span 378） | **A**（约 80 行） |
| 5 | $(...)* 中的 $body: Expr 重复 | hdl-macros 554-631 | 引擎支持，但缺匹配期深度守卫 | **A**（+守卫） |
| 6 | derive.rs 展开 | derive.rs 9/30-43；expand_derives 3225-3327 | 无 derive 关键字、无 AST 变体 | **A**（机制）/ **B**（产物） |
| 7 | class 解析 | p_class_body_item + p_class 3336-3396 | 无 ClassKeyword、无 Decl::Class | **B**（载体） |
| 8 | class 展开（struct/create/impl） | expand_class_decls 3453-3596 | 无 | **C-硬**（Phase A 就是类型检查） |
| 9 | module 语法 | hdl-macros 769-913（**prelude 宏，不是关键字**） | —（无 prelude） | **A**（数据；parser 只需支持其展开面） |
| 10 | calc | core/calc.typort 40-65 | 无 by 关键字 | **A**（+1 词法，4 站点） |
| 11 | when / switch / for | hdl-macros 287-324 / 554-578 / 597-631 / 639-641 | 引擎够；缺 {e}→e 的 atom | **A** |
| 12 | { stmt* } 语句块 → let 链 | p_expr_block_stmt 2054-2109 / p_def_stmt_block 2113-2235 | **无 braced body** | **A**（约 196 行） |

## 1 macros.rs 逐项对比：L13 只多了 1 个守卫

逐行 Compare-Object（L12 365 行 vs L13 381 行，read 计行）只有三类差异，**没有任何新 fragment 种类**：

| 差异 | L12 | L13 | 判据 |
|---|---|---|---|
| 字符串类型 | SmolStr（1/13/20-23/227/243） | String（1/13/16/243） | 纯类型替换，约 10 行 |
| MacroFragment 变体 | Ident/Raw/Param/Name（223-241，Expr/Ty/Pat 全注释掉 228-240） | **同**（239-257） | $x: Expr 走 Name（2600-2605 的 _ => Name(span)），不是新 fragment |
| Name 臂深度守卫 | **无**（89-130 直接 state.1.get） | 91-103 MacroDepthGuard::enter() | 唯一实质新增，**约 21 行 / 1 站点** |

- L13 的守卫理由写在 84-90：命名片段在**匹配期**就递归进被引用宏的规则表，早于 re-parse；macro_rules m { ($x: m) => { $x } } 两行源码即可爆栈。L12 的守卫只在 p_decl（1478-1490）与 p_raw（866-870）的 re-parse 侧，**匹配期无守卫** ⇒ 这是**必须抄的一条 bugfix**，不是能力差异。
- **反向差异**：L12 用 splice_transcriber 直接拼 token（L12 mod.rs 219-290，p_raw 848 调用）；L13 改成「序列化成串 → 整串重词法 → span_map 回查」（L13 334 owned_tokens_to_string_mapped，1840/2189 调用）。L13 注释（1834-1839）说这是为修 span 混用 bug，L12 已用另一条路修掉（839-848 注释）⇒ **这一点上 L12 并不落后**，新 parser 没有理由回退。
- get_used_metavars 仅 pub(super)→private（331 / 347），无影响。
- ⇒ **判定 A**：把 L13 macros.rs 的两处改动（守卫 21 行 + String 化）打到 L12 上即可，**不需要任何 AST 改动**。

## 2 宏基础设施（macros.rs 之外）：这才是 L13 宏面的真增量

1. **跨文件宏表是 A，但非小事**。L13 的 MacroState = (错误流, HashMap<String,Vec<MacroRule>>, 展开记录, u32)（mod.rs 239）；L12 是三元组且规则表套 Rc（L12 mod.rs 106）。L13 出口 parser_with_macros（472-529）返回 exports，口径是 506-509 的「非 __exported__ 前缀 **且** 存在 __exported__<name> 哨兵」，哨兵由 p_macro_def 2997-2999 写入。L12 写哨兵（1407）但**零读者**（L12 内 grep __exported__ 仅 1 命中，即该写入点）⇒ L12 的 #[macro_export] 是个死属性。判据：宏表是 **parser 私有状态**，AST 里没有「宏」这个构造 ⇒ **A**。
2. **装载器是第二段**：parse_prelude_files（L13 mod.rs 5044-5072）逐文件把 exports 累积进下一文件的 global_macros；prelude/core/calc.typort 与 hdl/hdl-macros.typort 就在这张表里（4976/5014）。L12 全章无 prelude（grep prelude|include_str 于 L12/mod.rs = 0）。
3. **state.3 缩进锚点**：4 元状态第 4 位 =「最近被消费的换行所记录的下一行缩进列」（230-238 注释；kw 567-569 推进）。全 parser 只有 6 处穿线（568/1456/1472/1884/2225/3797），却支撑 p_spine 的续行判据（spine_continuation 1436-1450、p_spine 1469-1489）。词法侧要配套：endline 携带缩进（313-336）、endline_indent（290-292）、re-lex 不得多加空格（308-312）。⇒ **A**；但 L12 的 p_spine（645-654）是「换行即断、无续行」，新 parser 若要续行必须同时搬锚点。
4. **by 是关键字**（见 §5）；class/static/where/package/import 也是（lex.rs 112-133 共 20 项 vs L12 109-124 共 14 项）。其中 class/static 属 §4，by 属 §5。
5. **错误恢复**（skip_until_decl 124-160、many0_sep_skip 403-459、recover 494-502）是 LSP 韧性设施，非宏面；只提醒一句：L12 是 p_top.many1_sep(kw(EndLine).many1())（402），无恢复。

## 3 derive.rs（1412 行）：展开成 Decl，只依赖 AST

- **展开成什么**：pub type DeriveMacro = fn(&Decl, &BundleSet) -> Vec<Decl>（derive.rs 9）⇒ 产物是 **s13::Decl，不是 Raw**。4 个注册项：Show/Bundle/HdlEnum（18-24）。体量：Show 46 行（926-971）、Bundle 约 344 行（583-926，含 dir spec 688-790 与 IMasterSlave 790-926）、HdlEnum 434 行（978-1412）、公共构型 12 行（18-43）。
- **依赖 parser 的什么**：只依赖 super::syntax::{Decl, Either, Icit, Pattern, Raw} + Span/ToSpan/empty_span（5-7）。**不依赖** lexer、MacroState、组合子、TokenNode ⇒ 这是一段**纯 AST→AST**，可整份搬走。
- **它用到的 AST 构造**（grep 计数，这就是 B 的由来）：Raw::Var 36、Obj 20、LiteralIntro 17、App 15、app 8、Match 5、Hole 4、Let 3、**Nat 1**（987）；Pattern::Con 9；Decl::Def 10 / Decl::ImplDecl 4 / Decl::Enum 3。
  ⇒ 落到 L12 AST 上的 5 个缺口：**Raw::Nat**（L12 无 Nat：p_atom1 605-607 只有 Type N → Raw::U；词法有 Num 但无裸数字项）、**Raw::Obj(_, Option<Span>)**（L12 是 Obj(Box<Raw>, Span)，78）、**Raw::Hole(Span)**（L12 无参，84）、**Decl::Enum{is_trait}**（1375 解构）、**ImplDecl{inherent}**（621-622/637-638/965-966；L12 用 need_create，语义相反，P-A #11）。
  methods: Vec<(Decl,bool)> 的 bool 在 derive 里**恒 false**（606-611/631-636/959-964）⇒ 对 derive 非必需，但对 class 的 static 过滤必需（§4）。
- **不是 derive 的 derive**：impl IMasterSlave for X 的整段改写也在这条链里（3290-3310 → derive_imasterslave 790-926），且需要**先扫全文件的 #[derive(Bundle)] struct**（3230-3261 收集、3263-3325 产出）⇒ **两遍扫描**，不能在 p_decl 里就地展开。
- **最小依赖集（若新 parser 自己展开 derive）**：① Decl/Raw/Pattern 三型 + Span/ToSpan/empty_span（derive.rs 5-7）；② 文件级 BundleSet（16，来自第一遍）；③ raw_ctor_name（parser/mod.rs 3088-3094，7 行）；④ 一个「延后到文件出口」的载体——要么 Decl::Derive（3824-3830 产生、461-467/510-518 消费），要么 parser 私有 pending 表。**不需要**任何 parser 内部结构。
- ⇒ **判定：机制 A（解析期可消），产物 B**。判据：L13 elaborator 对残余 Decl::Derive 直接 panic（elaboration.rs 2687-2688），作者自己把它当解析期构造；而产物把上面 5 个 AST 缺口全部拖进来。体量：**1412 + 103（expand_derives 3225-3327）= 约 1515 行搬迁**，改动集中在 5 个构造子的签名。

## 4 class/module 脱糖：module 根本不在 parser 里

**链路三层，前两层都不是 parser 自己决定的：**

1. **module = prelude 数据**：macro_rules module（hdl-macros **769-913**，3 臂：Verilog-compat 788、带时钟域 823、无时钟域 855）把 module m[w] input a = UInt[w] ... { ... } 转写成 class $name [$cd: ClockDomain] $({$args})* impl Module { ... }（824 / 856）。⇒ **parser 没有 ModuleKeyword**（grep lex.rs = 0）。
2. **class = 关键字**（lex.rs 24/79/131）：p_class_body_item + p_class（3336-3396）**只产 Decl::Class{name, params, items, traits}**（3390-3393）；items 由 p_class_body_item（3336-3367）分派 Field / Method(static) / Stmt。**普通 class 已不在 parser 展开**（3711-3716 注释；expand_classes_legacy 只被 derive 调 3268-3276）。
3. **展开 = expand_class_decls（3453-3596）**，四种 decl 形状：
   - struct：Decl::Enum{is_trait:false, cases:[("Name.mk", 字段×Icit::Expl)]}（3485-3495），字段表取自 struct_field_types 且**同名 last-wins**（3463-3476，注释明说是为迁就 module 宏的双次声明）；
   - def Name.create[params, bn: BindingName]：let 链 + Name.mk 应用（3497-3564；只有 impl Module 的 class 才加 bn 隐参 3551-3558）；
   - inherent impl：trait_name = "$trait_name$Name" + inherent:true（3566-3580）；
   - header 每个 impl Trait：inherent:false + **from_class:true**（3582-3593）。

**parser 阶段做不完的部分（逐条判据）：**

| # | 做不完的事 | 需要的输入 | 证据 |
|---|---|---|---|
| a | 无标注字段的**字段类型** | 值的推断结果（meta 求解 + quote→Raw 回转） | elab 2745-2792；tm_to_raw_type 2884-2909；legacy 路径只能留 Raw::Hole（3721-3725） |
| b | trait impl 的**方法 retain** | trait 的方法表（可能来自另一文件/prelude） | 2238-2242 |
| c | 记录字段**排序** | trait 方法的声明序 | 2316-2324（不排序 = 方法绑到错槽，2026-10-11 R5） |
| d | static 方法不实现 trait 方法 | 同上 + (Decl,bool) | 2239 |
| e | create/method 体**复用已检查项** | Rc<Tm>/Rc<Val> + tm_is_closed | parser 3503-3509 / 3621-3644；tm_is_closed mod.rs 1719-1750 |

- b/c/d **不是**「parser 多扫一遍就能做」：alu 的误报根因正是 from_class 语义在桥里丢了（bridge.rs **362-365** 的 report.loss("impl-from-class")，判定门控 mod.rs 2850-2854 据此 Err），而 trait Module 只有 1 个方法（hdl-core.typort:438）——**不是方法表算不出来，是没有任何一层负责算它**。
- ⇒ 判定：**Decl::Class + ClassItem 载体 = B**（P-A #14 已判 C-硬，我同意，此处只补链路）；其中 a/e 是**纯 C-硬**（要 Tm/Val），b/c/d 是**C-软**（要跨文件 trait 表）。若走 O1（新 parser 产 L12 AST），b/c/d 会被迫在 parser 侧自建 trait 表——P-00 §3-O1 第 2 条已标为不可省。
- 体量：parser 侧 **p_class 区 61 行（3336-3396）+ 展开 335 行（3398-3732）+ AST 15 行（syntax 342-356）= 约 410 行**；但其中「展开」的**真实语义**是 elab 2690-2835 那 146 行（Phase A/B），搬不走 ⇒ 若 O1 照抄 expand_classes_legacy，等于固化「字段留 Hole、无 retain/sort」的旧行为，正是当前 alu 误报的同一类语义损失。

## 5 prelude 宏：全是 macro_rules 数据，但把 5 条 parser 能力变成硬前置

| 宏 | 定义 | 展开成什么 | parser 需求 | 判定 |
|---|---|---|---|---|
| calc | core/calc.typort 40-65（2 臂：48 花括号多行 / 59 单行） | let _c: Eq (x) (y) = p; + let _: Eq (x2) (z) = q; + let _c = trans _c q; … 末尾 _c（49-53 / 60-64） | **by 关键字** + raw 三处 + 双侧嵌套重复 + 同缩进断行 | **A**（+1 词法，4 站点） |
| when（表达式位） | hdl-macros 287-324（3 臂） | whenBegin(c.expr) / $({$body})* / whenElseBegin / whenOtherwiseBegin(unit) / whenEnd(unit) / unit | raw + $( $body: Expr )* + {e}→e atom | **A** |
| when（语句位，在 Expr 内） | hdl-macros 554-578（同 3 臂，尾值不同） | 同上，无 unit 尾 | 同上 | **A** |
| switch | hdl-macros 597 / 606 / 619 / 626（**4 臂**） | 一条 when 链：($sel === $val).expr + 逐 is 的 whenElseBegin + default → whenOtherwiseBegin（598-604 / 607-612 / 620-623 / 627-631） | $sel:raw + $( $body: Expr )* + {e}→e atom + === 中缀 | **A** |
| for | hdl-macros 639-641 | let __hloop: Unit = rangeFor($it, $i => $($body)* unit) | $i:ident + $it:raw（**裸** $($body)*，注释 637-638 明说不能用 $({$body})*） | **A** |
| Expr（语句分派表） | hdl-macros 366-645（**52 臂**） | 每语句 → 一条/多条 let；信号臂转 new* 工厂（379-503）；尾臂 raw 直通 ($x: raw) => { let _ = $x; }（644） | 52 臂全是 $x:ident / $width:raw / $y:raw，引擎够 | **A** |

**L12 缺的 5 条（缺哪一条都要点名）：**

1. **by 关键字**（L12 关键字表 109-124 无 by；ByKeyword 在 L13 lex.rs 25 / 80 / 132 与 matcher 字面量 2660，共 4 站点）。calc.typort 32-37 明说这是**设计必需**：by 若只是 Ident，$y: raw 会把它连同证明吞成实参（b by p1 读成应用），a = b by p1 永远匹配不上。⇒ **A**，纯词法新增，parser 无法绕过。
2. **跨文件宏表**（§2.1/2.2）：Expr/when/switch/module 全靠 #[macro_export] + 装载顺序（op → eq → nat → calc → bool，bool.typort:140 注释）才在表里。
3. **命名片段深度守卫**（§1）：switch 是 $( $body: Expr )*，最深的递归路径正是匹配期的 Name 臂；L12 无守卫 ⇒ 用户两行即可爆栈（L13 87-90 记录的原 bug）。
4. **{e} → e 的 atom**。when/switch 的转写器把每个体包成 $({$body})*（556/560/566/574/576/599-602/608-611/621/628-630），这些花括号到 parser 手上必须**解析成原语句**。L13 靠 p_concat（928-948）的「单元素即退化」路径吃下（924-927 注释：{a} 是合法 Verilog 且 yield a；911-920 注释：必须**干净失败**，否则 calc { ... } 会被咬掉一半）。L12 的 p_atom1（602-613）**没有 { 原子** ⇒ 转写结果落地即语法错。
5. **中缀表达式（属 P-B，但在此处是死前置）**。转写结果里到处是 1 + ($hi) - ($lo)（801）、0 + 1（799/831/863）、($sel === $val)（598）、以及 := 赋值。L13 有 Pratt 解析器 expr_bp（968-1260）+ 三张 binding-power 表（1262-1314），且 := 走通用 Op（OP 表 135-151 已剔除 :=；infix_binding_power 1296-1297 对含 : 的算子一律 (2,1)）。L12 parser 对 Op **零消费**（grep smolstr(Op) 于 L12/mod.rs 仅 1193，在宏 matcher 内）⇒ 连 a + b 都解析不了。

**关于 calc 的「同缩进断行」**：L13 把它写成承重墙（1460-1466）——$y: raw 经 p_raw → p_spine 定界，calc 步骤行常以 ( 起头且与上一行同缩进；若续行判据退化成「无条件跳行」，步骤会被折成实参，「by / = 的匹配期待落空，整个 calc 推理机制报废」。该规则又依赖词法携带缩进（lex.rs 294-312）与 re-lex 不加空格（308-312）⇒ 新 parser **要么整套搬（锚点 + 判据 + 词法），要么维持 L12 的「换行即断」**；两者都不能事后补。

## 6 结论：宏/脱糖面的增补清单与体量

| 项 | 判定 | 体量（行 / 站点） | 备注 |
|---|---|---|---|
| macros.rs 引擎 | **A** | 净 **+16 行**，1 站点（Name 臂 91-103） | 直接取 L12 的（还保留更省的 splice） |
| 跨文件 exports | **A** | **约 80 行**：parser_with_macros 58（472-529）+ 哨兵 3 + 过滤 4 + 装载累积 ≤30（L13 mod.rs 5044-5072） | 另需 4 元状态穿线 **6 处**（568/1456/1472/1884/2225/3797） |
| derive.rs + expand_derives | **A**（机制）/ **B**（产物） | **约 1515 行**搬迁（1412 + 103）；4 个 registry + 1 个非 derive 改写 | 改动集中在 5 个构造子（Nat / Obj 的 Option / Hole 的 span / Enum.is_trait / ImplDecl.inherent） |
| class parser 侧 | **B** | **约 410 行**（p_class 61 + 展开 335 + AST 15） | 其中真实语义（elab 2690-2835，146 行）是 **C-硬**，搬不走 |
| { stmt* } 语句块 → let 链 | **A** | **约 196 行**（2054-2249）+ re-lex 映射（334-380） | def f(): T = { ... } 与 braced match 臂 |
| prelude 宏数据 | **A** | **0 行代码**（calc.typort 65 行文件 + hdl-macros 913 行） | 前置：§5 的 5 条全到位才可用 |
| 术语新增（by / class / static） | A / B 载体 | by 4 站点；class 3；static 3 | 与 P-A 的 static/inherent 判定对接 |

**不可省的 3 条（按代价排序）**：

1. **中缀表达式**（P-B 面，约 300+ 行）：不搬 expr_bp 与三张 binding-power 表，**任何** HDL 宏产物都落不了地（§5 第 5 条）。这是本面之外、但压在所有人头上的前置。
2. **跨文件宏表 + 装载器**（约 80 行）：不搬，prelude 一个宏都用不上，module 语法整个消失（examples 里 122 个 module 声明等着）。
3. **{e}→e 原子（p_concat 21 行）+ by 关键字（4 站点）**：都很小，但缺任一条，when / switch / calc 立刻失效。

**不要做的事**（与任务约束一致）：不设「derive 特判」、不设「class 在 parser 里再展开一次」、不把 trait 表塞进 bridge。expand_classes_legacy（3717-3732）已被 L13 自己标为 legacy（3711-3716）；O1 若照抄它，等于把「字段留 Hole + 无 retain/sort」的旧行为固化——那正是当前 alu 误报的同一类语义损失。

**一句话给决策**：本面 12 项里 **A=8、B=2（class 载体、derive 产物）、C=1（class 展开）**，另 1 项（module）根本不是 parser 构造。
「宏引擎」三个字在本面**不是成本项**（净差 16 行）；成本项是「宏的**消费者**」：derive 1515 行搬迁、class 410 行 + 146 行 C-硬、语句块 196 行，
以及 5 条前置里最贵的那条（中缀表达式，属 P-B）。若把 prelude 宏数据直接复用，本面**新增代码约 80 行 + 适配 5 个构造子**，其余是搬迁。

## 7 与其它面交叠

- **P-A**：#11 inherent、#12 static、#13 from_class、#14 class —— 本面 §4 只补「链路 + 做不完的 5 项」，判定不重复。
- **P-B**：Raw::Nat（derive 987 需要）、Obj 的 Option、Hole/U 的 span、Raw::Tm、Pattern 的 Either、expr_bp / p_concat —— 本面把它们**全部**标成前置；尤其 Nat 与中缀表达式，缺了连 §5 的第 4、5 条都过不去。
- **体量口径**：L13 parser 7245 行中，可归属本面的约 **2400 行**（macros 382 + derive 1412 + class 410 + 语句块 196）≈ **33%** 的 parser 工作面；其中真正「新写」的只有跨文件宏表约 80 行与 by/class 词法，其余是**搬迁 + 5 个构造子签名的适配**。

