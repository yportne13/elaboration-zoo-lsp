# P-B 表达式/模式/词法面：`Raw` / `Pattern` / `lex.rs` 逐条判定

> parser-b · 2026-12-10 · 源码只读（`src/` 未改）
> 目的：为「不再经 bridge 转 AST，改在 L12 上增补、新做一份 parser」逐条取证。
> 判定口径同 P-A（取**最高层**，C ⊃ B ⊃ A）：**A** = parser 内即可脱糖成**现有** L12 AST；**B** = 必须新增/改 L12 AST 字段或变体（语义层可不动）；**C** = 还必须 L12 语义层新增机制（**C-硬** = 需要 Tm/Val/元变量/类型，**C-软** = 需要跨声明表）。
> 一句话结论：我这一面 7 个 `Raw` 差异里，**parser 真正产生/消费的只有 Nat/Obj/Hole/U 四个**，
> 判 **6 个 A + 1 个（Hole 的 span）"要位置就 C"**；`Sum`/`SumCase` 在 parser 里**零构造点**（`Tm` 仅预检查路径可造，parser 传 `None`）；
> `Pattern` 名参是 **C-硬**（AST 增补 B 只是门票）；**lexer 必须整份继承 L13**（4 条硬耦合）。
> 体量：本面 AST 净增补 0 个新变体；Pattern 面约 33 处 `Pattern::` 站点 + PatternDetail 3 处 + 走查回写 2 处。

## 0 汇总表

| # | 构造 | L13 parser 产生/消费点 | L12 现状 | 判定（判据一句话） |
|---|---|---|---|---|
| 1 | `Raw::Nat(Span<u64>)` | 产 872（另 1188/1189、derive.rs:987） | 无变体、无 `Val::Nat`（grep 0） | **A**：值=u64 可合成/回读（cxt.rs:49、elaboration.rs:407-430）；L12 带过去**无人消费**，B 单独无效 |
| 2 | `Raw::Tm(Rc<Tm>,Rc<Val>)` | **零构造**（只在 prechecked 路径，且 prechecked 只由 elaborator 传） | 无变体 | **A**（可删）；保留 Phase-B 复用属语义层 **C** |
| 3 | `Raw::Sum(...,bool)` | **零构造**（唯一出现是解构 1394） | 无此位 | **A**：位由 elaborator 从 `Decl::Enum{is_trait}` 塞（1861-1865→1942-1948） |
| 4 | `Raw::SumCase{is_trait}` | **零构造**（1399/3199 均为解构） | 无此位 | **A**：同上（1969-1982） |
| 5 | `Raw::U(u32,Span)` | 产 831 | `U(u32)` | **A**：消费点不读 span（3594 `Raw::U(x, _)`），只进 `to_span` 诊断 |
| 6 | `Raw::Hole(Span)` | 产 833/870/880 等 | `Hole` | **A**（丢 span）／要位置则 **C**：L12 meta 记录无 span 槽（mod.rs:191-193、992） |
| 7 | `Raw::Obj(_,Option<Span>)` | 产 954（`Cut` 恢复） | `Obj(_,Span)` | **A**：`None`→空名，elaborator 先归一空名（3246/3270）；合法语法写不出空成员名 |
| 8 | 其余同形：Var/App/Lam/Pi/Let/Match/LiteralIntro | §1.4 | 同形（`Either` 两版都有，L12 syntax.rs:10-14） | **A** |
| 9 | 中缀/前缀/三元/位选/成员链（P-C 让给我） | `expr_bp` 968-1242、1262-1306 | **无中缀**（grep 0），但有 `trait_wrap`（elaboration.rs:792/1020） | **A**：全部脱糖到 `Raw::Obj/App/Let` |
| 10 | `Pattern` 名参（`C[i=x]`） | `p_pattern` 1734-1744 | Pattern 只有 `Icit`（syntax.rs:16-20） | **C-硬**：名字要在构造子 Π telescope 里解引用，parser 无类型 |
| 11 | `Pattern::Any(Span<bool>,..)` | 产 1759/1762 | `Span<()>` | **A**：bool 恒 true 且无人读（bridge.rs:588 自证） |
| 12 | `lex.rs` | 456 行 | 362 行 | **整份继承 L13**（§4，不属 A/B/C） |

## 1 `Raw` 逐变体

### 1.1 两版并排（L13 `syntax.rs:93-119` vs L12 `syntax.rs:75-93`）

| 变体 | L13 | L12 | 语法面差异 |
|---|---|---|---|
| Var/Let/Pi/LiteralIntro | 95/101/100/103 | 77/83/82/85 | 无 |
| Obj | `Obj(Box<Raw>, Option<Span<SmolStr>>)` 96 | `Obj(Box<Raw>, Span<SmolStr>)` 78 | **Option** |
| Lam/App | `Lam(Span,Either,Box)` 97 / `App(Box,Box,Either)` 98 | 79 / 80 | 无（`Either` 两版都有） |
| U | `U(u32, Span<()>)` 99 | `U(u32)` 81 | **span** |
| Hole | `Hole(Span<()>)` 102 | `Hole` 84 | **span** |
| **Nat** | `Nat(Span<u64>)` 104 | — | **新增变体** |
| Match | `Match(Box,Vec<(Pattern,Raw)>)` 105 | 86 | 仅 Pattern 载荷（§2） |
| **Sum** | `Sum(name,params,ctors,u32,bool)` 106 | 87（无 bool） | **bool** |
| **SumCase** | `{is_trait,typ,case_name,datas}` 107-112 | 88-92（无 is_trait） | **is_trait** |
| **Tm** | `Tm(Rc<Tm>,Rc<Val>)` 118 | — | **新增变体，且打破 derive** |

派生差异：L12 `#[derive(Clone,Debug,PartialEq,Eq,Hash)]`（75）；L13 只 derive `Clone,Debug`，`PartialEq/Eq/Hash`
手写（124-171），因为 `Tm` 无结构相等、按 `Rc::ptr_eq` 比（143）。⇒ 给 L12 加 `Tm` 必须同时手写这三件套；
只加 Nat/span 则 derive 仍成立。

### 1.2 增补的影响面（先定位消费点）

`Raw::*` 文本出现数（与 lead 同口径复测，**总数与给定数字逐一吻合**）：

| 文件集 | Var | Obj | Lam | App | U | Pi | Let | Hole | Lit | Nat | Match | Sum | SumCase | Tm | 合计 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| L12 非 parser（machine 67 / elaboration 65 / surface 14 / raw_pretty 13 / 余 7） | 47 | 8 | 21 | 22 | 9 | 14 | 8 | 14 | 4 | 0 | 6 | 6 | 7 | 0 | **166** |
| L13a 非 parser 三件套（elaboration 105 / raw_pretty 13 / surface 14） | 30 | 9 | 14 | 17 | 8 | 11 | 7 | 11 | 5 | **0** | 7 | 7 | 6 | **0** | **132** |

两个直接结论：① 任何 `Raw` 变体/字段增补都要在这 166（L12）或 132（L13a）个站点里过一遍；
② **L13a 现有消费面对 Nat 与 Tm 的站点是 0** —— 这正是「它们不是 parser 必需」的实证。

### 1.3 逐条取证

**1）`Nat(Span<u64>)` — 判 A（解析期出口脱糖）。**
- L13：parser 产（872；sized-literal 1188-1189；derive.rs:987），elaborator 消费成 `Val::Nat(count)`
  （`cxt.rs:44-51` 明写「O(1) 而非 n 层链」；elaboration.rs:3672-3678）⇒ **原生值是语义层能力**。
- L12：`Raw::Nat` 0、`Val::Nat` 0 ⇒ 带 `Nat` 过去只落到不存在的 arm（B 单独无效）。
- 脱糖有现成实现与正确性论证：bridge.rs:502-529 把 `n` 展开成**限定名** `Nat.succ`/`Nat.zero` 链，
  选限定名正是为走全限定键（L12 elaboration.rs:953）从而**不被局部同名 binder 捕获**
  （bridge.rs:505-514 反例：`def bad(zero: Foo, succ: ...) = 1`）。
- 代价边界：① 「原生快路径」是 **C**，不在 parser 收益内；② 链长上限必须保留
  （L13a parser/mod.rs:89 `NAT_SUCC_CHAIN_LIMIT=100_000`；L13 parser/mod.rs:85 `NAT_LITERAL_ELAB_LIMIT=100_000`）；
  ③ 仓库语料（examples/prelude/tests 共 69 个 `.typort`）**表达式位置无 ≥4 位字面量**（≥4 位只见于注释/日期），
  语料实际代价≈0。
- 脱糖**位置**不能在原子处：`expr_bp` 的 sized-literal 分支要读回 u64（1175-1189 的 `w.data`、`w.data<64`），
  `shape` 诊断也读（3978/4099）⇒ 必须做 `p_raw` 出口**后处理 pass**，与现成先例同形
  （`expand_derives` 461-467/510-518、`expand_classes_legacy` 3717-3732）。

**2）`Tm(Rc<Tm>,Rc<Val>)` — 判 A（零站点；保留机制属 C）。**
- 构造点全在 `prechecked` 路径（3479/3503-3504、3634/3641/3697/3704），而 **parser 两处入口都传 `None`**：
  `expand_one_class` 3426-3434、legacy `expand_classes_legacy` 3717-3732；`Some` 只由 elaborator 传
  （elaboration.rs:2819-2825）⇒ 语法面可整条删掉 Phase-B 复用，正确性不变（字段再精化一次，P-00 §3-O1.4）。
- 若坚持保留：L12 AST 要能装 Tm/Val（L13 血统，P-00 §3-O2.1），且 Eq/Hash/Display/to_span 四块要手写
  （L13 syntax.rs:124-171/207/285）——**C**，与「新 parser 产出 L12 AST」方向相反。

**3）`Sum` 第 5 位（parser 叫 `is_inductive`，语义层叫 `is_trait`）— 判 A。**
- parser **从不构造** `Raw::Sum`（唯一代码出现是解构 1394）；elaborator 构造时传 `Decl::Enum.is_trait`
  （1861-1865 → 1942-1948）。parser 侧唯一读点是 `Display`（253-254，`enum`/`struct` 渲染）。
- 语义真身在 `Tm::Sum/Val::Sum` 的 `is_trait`（machine.rs:1240-1245、mod.rs:2385/2417），而 L12 的
  `Tm::Sum`/`Val::Sum` 只有 3 字段（L12 mod.rs:230 / 1012）——**Decl/typeclass 面的 C**，不是 parser 的活。

**4）`SumCase{is_trait}` — 判 A。** 同上：parser 零构造（1399/3199 解构），elaborator 1969-1982 构造；
L12 的 `SumCase` 由 L12 elaboration.rs:488 构造、无该位；bridge 也把它归为「只影响显示」（bridge.rs:557-560）。

**5）`U(u32,Span)` — 判 A（纯诊断载体，可丢）。**
- 构造 831（`Type N` 的 `N` span）；消费点**不读**它：elaboration.rs:3594 `Raw::U(x, _)`、raw_pretty.rs:36
  `Raw::U(n, _)`；唯一用途是 `Raw::to_span`（syntax.rs:192）→ 报错定位。
- L12 只有 1 个构造点（parser/mod.rs:605）+ 非 parser 9 处；加 span（B）收益仅为诊断列号，判定不变。

**6）`Hole(Span)` — 判 A（丢 span）；要诊断位置对齐则 C。**
- L13 的 span **真会带到语义层**：`(Raw::Hole(span), _) => fresh_meta(cxt, a, span)`（1268），
  `MetaEntry::Unsolved(ty, .., .., ..)` 带 span（1167/1247 四字段）。
- L12：`fresh_meta(decl,cxt,a)` **无 span 形参**（mod.rs:992-1006），`MetaEntry::Unsolved(VTy)` 单字段
  （mod.rs:191-193）⇒ 加 AST 字段（B）而不同步 meta 记录 = span 静默丢弃；要真实位置必须改语义层记录（**C**）。
- 影响面：L12 parser 8 处代码出现 + 非 parser 14 处 `Raw::Hole` + `fresh_meta` 调用面。

**7）`Obj` 的 `Option` — 判 A（`None` 归一为空名）。**
- `None` 只由**错误恢复**产生：`p_atom` 的 `Cut((kw(Dot), smolstr(Ident).or_far(smolstr(Op))))`（952-955），
  `Cut` 把非首元组元素包成 `Option`（parser_lib_resilient.rs:268-305）；合法语法里成员名不可能为空。
- elaborator 第一件事就是归一：`t.unwrap_or(empty_span(SmolStr::new("")))`（3246），随后用
  `if !t.data.is_empty()` 守卫限定名查找（3270）⇒ `None` 与 `Some("")` **行为逐位相同**；bridge 正是这么做的（470-471）。
- 唯一损失：诊断渲染（parser 的 `shape` 打 `._`：3976/4091；L12 只有空名），只影响显示。
- 影响面：L13 parser 约 40 处 `Obj` 代码出现（解构 1377/3145/3183/3975-3976/4090-4091），
  L12 parser 2 个构造点（618/827），L12 非 parser 8 处。

### 1.4 同形变体（Var/App/Lam/Pi/Let/Match/LiteralIntro）— 判 A

`Either` **两版都有**（L12 syntax.rs:10-14；L13 15-19），`Lam`/`App` 字段形完全一致；`Match` 的外形一致
（L13 105 / L12 86），差异只在 `Pattern` 载荷（§2）。⇒ 这 7 个变体无需任何 AST 动作；其站点数（L12 166 中的 124）
只是「若动 Pattern 时顺带过一遍」的基数。

## 2 `Pattern` 面

### 2.1 两版类型

- L13 `Any(Span<bool>, Either)` / `Con(Span<SmolStr>, Vec<Pattern>, Either)`（30-34），辅助 `to_impl` 37-42、
  **`to_name` 43-48**、`to_span` 55-60、`get_icit`→`Either`（50-54）。
- L12 `Any(Span<()>, Icit)` / `Con(.., Icit)`（16-20）；只有 `to_impl` 23-28 与 `get_icit`→`Icit`（54-58），
  **没有 `to_name`** ⇒ L12 语法上写不出名参子模式（`p_pattern` 784 只收位置隐参 `[p]`）。

### 2.2 `Either::Name` 在 L13 elaborator 怎么用

- App：`Either::Name(name)` ⇒ 先 infer 头，再 `insert_until_name`，icit 记 `Impl`（3483-3487；pm 版 739-744）。
- `insert_until_go`（580-604）：沿 Π 走，**每遇到名字不等于目标名的隐式 binder 就插一个 `fresh_meta`**，
  直到命中；找不到报 `no named implicit arg`（602）⇒ 名参 = 「按名字定位 Π 槽 + 自动补前置隐参」。
- Lam：`[name=x] => body` 只在 check 时靠「lam 名 == Pi 名」成立（1197-1207）；infer 直接报
  `infer named lambda`（3473）。
- **关键**：这一套 **L12 原样已有**（`insert_until_name` L12 elaboration.rs:70-74/1125；Lam 88；infer 报错 1118），
  且 L12 parser 早已支持 `f[name=arg]`（parser/mod.rs:632-636）与 `[name=x] =>`（666-667）
  ⇒ 「名参」在 **App/Lam 上根本不是 L13 差异**，差异只在 **Pattern** 的 icit 槽没有名字位。

### 2.3 名参能不能在解析期改成位置隐参？——不能（C-硬）

1. **语义判据**：`C[i=x]` 的 `i` 是构造子 Π telescope 里的 binder 名，parser 没有构造子类型/参数表；
   位置隐参 `[x]` 绑**第一个**隐式槽。多隐参构造子上二者不同构——这正是 bridge 的 **`named-arg` 语义损失类**
   （bridge.rs:44-45 明写 `cons[b=b0](..)` 会绑到第一个隐参；32-54 列为四类会改变判定者之一）。
   bridge 的降级实现是 `icit()`（179-192，`Name→Impl`）；App/Lam 走无损的 `either_to_l12`（194-205 保留 `Name`），
   并专门论证「一律擦成 Impl」会让不存在的命名隐参**静默通过**（195-199）。
2. **走查/回写判据**：L13 先按 icit 对位消费子模式（pattern_match.rs:406-460），命中具名隐式 binder 时用
   **用户变量名占槽**、把**参数名回写**进 `PatternDetail::Any(name, Some(pname), Icit)`（426-435；
   定义 mod.rs:902-915），再由 `detail_to_raw` 回写成 `Either::Name(pname)` 交给 `insert_until_name`（805-843，823）。
   L12 的 `PatternDetail` 只有 `Any(Span<()>)/Bind/Con`（mod.rs:245-249），走查只按 icit 取子模式
   （pattern_match.rs:631-640）、只造匿名 `Any`（661/672），**没有地方能携带参数名** ⇒ 必须动语义层数据结构。
3. **语法判据**：具名子模式被限制为**裸变量头**（`Con(vname, csubs, Either::Name(pname))` 且 `csubs.is_empty()`，
   426-428）⇒ 它本质是「隐式 binder 的命名占位」，没有独立语法语义；parser 端 `to_name` 只是贴标签（43-48）。

⇒ 判 **C-硬**：AST 增补（两处 `Icit`→`Either`，B）是必要门票，真正的新机制是 `PatternDetail` 携带
(参数名, 变量名) 并在走查/回写两处对齐 L13（3 处数据结构 + 2 处逻辑）。影响面：L12 `Pattern::` 站点 33 处 =
parser/syntax 10 · parser/mod 3 · pattern_match 10 · bump twin 8 · surface 2（raw_pretty 2 处为类型引用）。

### 2.4 `Pattern::Any` 的 `Span<bool>` — 判 A

bool 恒 `true`（1759/1762 `map(|_| true)`），**无消费点读它**（唯一读 span 的是 `to_span`（55-60）与错误文案
`span.map(...)`（pattern_match.rs:485））；bridge 注释也写明「bool 位只用于 span 载体（解析期恒 true），
语义上无用」（bridge.rs:587-592）⇒ `Span<()>` 可直译。

## 3 `lex.rs` 差异清单

### 3.1 关键字：`KEYWORD` 14 → 20（L12 lex.rs:109-124 / L13 lex.rs:112-133）

新增 6 个：`package`(113)、`import`(114)、`class`(131)、`static`(128)、`where`(130)、`by`(132)。
**消费实况**：`package`/`import`/`class`/`static` 由语法消费（parser/mod.rs:3021、3038、3377-3396、2461/3338）；
`where`/`by` **没有语法产生式**——`by` 只在宏 token 匹配（553/2660）与格式器（format/layout.rs:209），
`where` 只在宏匹配器（553）。但仍是**语言词法身份**：放进 KEYWORD 后它们不再是标识符；删掉会让 `where`/`by`
变成合法变量名（与 L13 程序不兼容）⇒ 保留。

### 3.2 不是关键字的：`derive` / `module`

- `derive` 按 `#`(`Op`)+`[`+`Ident("derive")`+`(` 解析（mod.rs:3069-3084）；`#` 在 `'!'..='\''` 字符区段里本就被
  `op()` 接受（lex.rs:267），两版 lexer 都能词法化。`module` 也不在 KEYWORD 表：它是 **prelude 宏名**
  （hdl-macros 的 `module`），词法上走 `Ident` ⇒ 两者**不构成词法增补**。

### 3.3 移除的 token：`AssignEq`（`:=`）

L12 有 `AssignEq`（lex.rs:44/92/142）与宏条目（parser/mod.rs:449）；**L13 全库 0 处 AssignEq**，
`:=` 落成普通 `Op`（`':'`/`'='` 都在 `op()` 字符类里，lex.rs:267-274，一次吃掉 `":="`）。
这是 HDL **驱动语法前提**：`result := a + 42`（parser 测试 4624）、`u.port := sig`（prelude 的 HDL 文本里 `:=` 出现 173 次，含注释），
且宏匹配器按 **(kind,text) 精确比较**（macros.rs:42：`token.data.1 == kind && token.data.0 == text`）——
`:=` 若是 `AssignEq` 而模式写 `Op(":=")`，宏臂直接失配 ⇒ **L12 lexer 的 token 集是错的，不能靠"增补"修**。

### 3.4 其它词法/布局差异

| 项 | L13 | L12 | 为什么 parser 会受影响 |
|---|---|---|---|
| `EndLine` 载荷 | `endline` 吃「换行 run + 下一行水平空白」并延伸 end_offset（lex.rs:294-336），公开 `endline_indent`（290-292） | `pmatch("\n")`（lex.rs:274） | parser 用 `state.3 = lex::endline_indent(...)`（568）与 `endline_indent(nl.data.0) > anchor`（1437）；`MacroState` 是**四元组**（mod.rs:239，第 4 个 u32），L12 是**三元组**（L12 mod.rs:106）⇒ 续行判定在 L12 lexer 上做不出来 |
| `Eof` | `lex` 末尾追加（lex.rs:362-371） | 无 | 收尾判定 `ret.0.iter().all(kind==Eof)`（510/3934）、重词法过滤（1850/2199）依赖它 |
| BOM | 文件首 `\u{feff}` 当前导空白吞掉（347-353） | 无 | 否则 BOM 落 `ErrToken`（340），每个带 BOM 的文件多一条伪错 |
| `.` / `,` | 独立 token（`brace` 里，243-261），`op()` **显式排除** `'.'`（264-274） | 在 `op` 字符类里，靠 OP 表映射（251-270） | `x.+ y`/`x.and` 这类"运算符方法成员"要求 `.` 永远独立；L12 会把 `.+` 吞成 `Op(".+")` |
| `_` 开头 | `ident()` 整词识别，仅**恰为** `_` 时给 Hole（201-202），`_x` 是单个 Ident | 先 `is('_')`→Hole（188），`_x` 拆成 Hole+Ident | 影响带下划线前缀的名字（编译器生成名回写会碰到） |
| `until` | `ident=="until"` → `Op`（205-209） | Ident | HDL 半开区间 `0 until 4`（hdl-core.typort:1169-1191）走中缀表；偏识别即语义变化 |
| `Num` | **两版都有** Num token（L12 lex.rs:49/273；L13 47/339） | 同 | ⇒ **「原生 Nat」不是 lexer 增补**：L12 只在 `Type N`（parser/mod.rs:605）与宏匹配器（1196）用 Num；L13 把它做成表达式原子（mod.rs:840-883） |

## 4 结论：新 parser **必须继承 L13 lexer**，不能在 L12 lexer 上增补

1. **EndLine 载荷 + MacroState 第 4 槽**：L13 parser 的续行/块判定读 `endline_indent`（568/1437），
   L12 lexer 根本不产缩进、state 也没有槽（mod.rs:106）⇒ lexer+state+parser 是三件套，L12 lexer 上补不出来。
2. **`:=` 必须落成 `Op`**（3.3）：L12 的 AssignEq 会让 HDL 驱动语法与宏臂集体失配，且这是**删 token**，不是加 token；同理 `.`/`,` 独立 token + `op()` 排除 `'.'`（3.4）是 §1 成员链/运算符方法的前提，L12 的 op 会吞 `.+`。
3. **`Eof`/`BOM`**：L13 parser 收尾与恢复逻辑显式读 `Eof`（510/3934/1850/2199），L12 lexer 不产 Eof ⇒ 恢复行为不同。
4. 成本可接受：456 行（L12 362 行），且 L13a 的副本逐字节相同（`lex.rs` delta=0；L13a parser 全体只比 L13 多
   10 行，差异全在 `mod.rs` 的 N13a 数字字面量/`preprocess`）⇒ 继承=复制一次性成本；增补=在 362 行上重做布局/op/Eof。

一句话：**lexer 不是"两个版本的差异清单"，而是一个整体（布局感知的词法器）**；新 parser 的语法面（§1）可近零
AST 增补，但词法面必须整份跟着 L13 走。

## 5 边界与未验证项

- 未跑构建/未跑 l13a（按约束）；全部结论来自源码静态取证，行号即证据。
- `Tm` 的 `Rc<Tm>/Rc<Val>` 血统问题（L13 arena vs L13a 自己的 Tm/Val）见 P-00 §3-O2.1，本文不复述。
- 中缀表的具体算子/绑定力（1284-1306）属"数据"，须与 prelude 的 `trait`/`impl` 方法名对齐；本面只判
  「机制 A（脱糖到 Obj/App）」，语义前提 `trait_wrap`（L12 elaboration.rs:792/1020）已在 L12。
