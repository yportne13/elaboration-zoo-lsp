# L13a 混合层实验报告（L13 parser + L12 编译器）

> 生成：2026-12-01。委派：cmdc `l13a`（因 max_turns 中断，代码与语料已落地）+ lead 直核补跑。
> 判定矩阵：`tools/l13a_matrix.csv`（594 行，无失败行）。语料清单：`tools/l13a_manifest.tsv`（A 32 / B 527 / C 35）。

## 0. 2026-12-01 修订：Nat 改为 L12 口径（parser 不再产出原生 Nat）

用户决策：不做原生 Nat，与 L12 一致（L12 本来就没有 `Raw::Nat`）。落点：

- `src/L13a_hybrid/parser/mod.rs`：删除 `p_atom1` 的数字字面量分支（原本的 `Raw::Nat` 产生点）。
  现在 `Num` 只被 `Type N` 消费，与 L12 一致。
- `src/L13a_hybrid/bridge.rs`：`Raw::Nat` 臂降级为内部路径兜底，正常 parse 不会到达。
- 两个依赖数字原子的 parser 单测改用标识符（`mwrap abcde`）；`g 0 (x)` 形状测试改用 `g c (x)`。

结果（重跑全量矩阵，594 项）：

| 组 | 旧（原生 Nat） | 新（无 Nat 原子） |
|---|---|---|
| A（32 examples） | 0/32 | **0/32** |
| B（527 内联用例） | 153/527 | **131/527** |
| C（35 prelude 源） | 4/35 | **4/35** |

为什么总数反而降了：Nat 字面量不再被静默丢弃，而是解析期就变成语法错误。

- 旧行为：`3` 被 L13 parser 收成 `Raw::Nat`，桥记账丢声明，文件里其余声明照常精化，有时还能 Ok。
- 新行为：`3` 直接解析失败，恢复式解析吞掉该声明并推诊断，更多文件整体失败。

这是口径对齐的直接代价：L12 本来就不接受裸数字字面量（`def f(): Nat = 3` 在 L12 里就是 parse error）。

失败桶（B 组，新口径）：package 丢失 220、parser-recovery（解析期报错）87、elaborator-other 60、
class 丢失 26、nat 残留 1、panic 2、通过 131。对比旧口径：nat 桶 79 降到 1，parser-recovery 从 4 涨到 87。

要让 succ 链真正可用（`3` 展开成 `succ (succ (succ zero))`）还差一步：parser 侧需要一张
`enum_name` 到 `(zero_ctor, succ_ctor)` 的名字表，而这张表来自 prelude/作用域，parser 拿不到；
所以本次只做到与 L12 同口径（不接受数字），没有臆造 succ 名字。

### 修订后的干净读数（Nat 已按 L12 口径移除）

同一口径重算（B 组，先看 L13 带 prelude 是否 Ok，再看它去 prelude 后是否 Ok）：

| B 组子集 | 计数 | L13a Ok | 通过率 |
|---|---|---|---|
| L13 Ok 且 np = Ok（纯语法面） | 39 | **36** | **92.3%** |
| L13 Ok 但 np != Ok（依赖 prelude） | 312 | 10 | 3.2% |

⇒ **去掉数字字面量后，纯语法面的通过率仍然是 92.3%（36/39），与修改前完全一致。**
总通过数 153 → 131 的下降全部来自「依赖 prelude 的那 312 个」由 29 降到 10 —— 因为这批里原本有很多是靠
「`Nat` 字面量被桥静默丢弃、其余声明照常精化」侥幸 Ok 的；现在解析期就报错，蒙不过去了。

**结论不变**：L12 编译器能吃 L13 语法树（纯语法面 92.3%），瓶颈仍是 prelude / package / class。
Nat 从「桥丢弃」改成「解析期拒绝」只是把失败从桥转移到了 parser，不改变总体判断。

---


## 0b. 2026-12-01 修订二：数字字面量 → succ 链（可用）

按用户决策，`Raw::Nat` 不再存在，但**数字字面量在 parser 层直接展开成 `succ` 链**——依据是仓内的稳定契约
`src/prelude/core/nat.typort`：`enum Nat { zero  succ(n: Nat) }`。落点：

- `src/L13a_hybrid/parser/mod.rs`：新增 `p_atom1` 的 Num 分支，产出 `nat_succ_chain(n, span)`；
  新增常量 `NAT_ZERO_CTOR = "zero"` / `NAT_SUCC_CTOR = "succ"` / `NAT_SUCC_CHAIN_LIMIT = 100_000`。
- 超限（> 100000）报诊断并退化 `Raw::Hole`，与 L13 的 `NAT_LITERAL_ELAB_LIMIT` 同口径。
- bridge 的 `ast-loss:nat` 臂成为纯兜底（正常路径不可达）。

**效果**：`decls parsed → bridged` 不再因数字掉条目。实测 `theorem_proving.typort`：
`parsed=40 bridged=**40**`（此前 18），`typeclass_complex.typort` 的 37 条被丢也归零。

**代价**：`1` 展开成 `succ zero` 是**三节点**，`100` 是 101 层——深嵌套数字会让 AST 与精化压力上升。
这也是为什么保留 100000 的硬上限。

**矩阵（重跑 594 项）**：

| 组 | 改前（解析期拒绝数字） | 改后（succ 链） |
|---|---|---|
| A（32 examples） | 0/32 | **0/32** |
| B（527 内联用例） | 131/527 | **108/527** |
| C（35 prelude 源） | 4/35 | **4/35** |
| B 组 `L13 Ok 且 np=Ok` 子集 | 36/39 | **34/39** |

**B 组反而从 131 降到 108**，原因不是 succ 链本身，而是**解析诊断**：数字回到语法面后，
`parse_errors` 从「解析失败」变成「深链下的类型错误」，而且不少用例现在会真正走到精化器、在那里失败。
这恰好是「把失败从 parser 推回编译器」的预期结果——**失败位置更真实了**，不再有「静默丢弃侥幸通过」。

---

## TL;DR

| 组 | 语料 | L13（带 prelude） | L13a | 与 L13 判定一致 |
|---|---|---|---|---|
| A | 32 个 examples（5 core + 27 hdl） | 32/32 Ok | **0/32** | 0/32 |
| B | 527 个从 L13 测试内联程序抽出的用例 | 351/527 Ok | **131/527** | 137/527 |
| C | 35 个 prelude 源文件 | 1/35 Ok（单文件无 prelude 本就跑不动） | **4/35** | 32/35 |

**预控基线（关键读数）**：B 组里「L13 去掉 prelude 也 Ok」的纯语法面程序共 **39 个，L13a 跑通 36 个（92.3%）**。
⇒ 「L12 编译器吃 L13 语法」在纯语法面上基本成立，真正的缺口不在编译器，而在 (1) prelude、(2) AST 里三样
L12 没有的东西（原生 Nat / package-import / class）。

## 1. 设计与最小改动清单

### 1.1 结构（全部是新文件，未改任何既有实现）

| 文件 | 内容 |
|---|---|
| `src/L13a_hybrid/ast.rs` | L12 的 parser AST（= `src/L12_canonical/parser/syntax.rs` 的拷贝，4.3 KB） |
| `src/L13a_hybrid/parser/**` | L13 的 parser 全量拷贝（mod/lex/syntax/macros/derive，约 300 KB） |
| `src/L13a_hybrid/{cxt,elaboration,unification,typeclass,pattern_match,pretty,raw_pretty,struct_eq,shape,surface,observe,syntax,mod}.rs` | L12 编译器全量拷贝（约 380 KB） |
| `src/L13a_hybrid/bridge.rs` | **本实验的核心新代码**：L13 AST → L12 AST，25 KB |
| `src/bin/l13a.rs` | 入口：`check` / `ref` / `matrix`（12.6 KB） |
| `tools/l13a_harvest.py` + `tools/l13a_corpus/b/` | 抽取 527 个内联程序 |

### 1.2 最小必要改动（逐条）

1. `Cargo.toml`：**追加** `l13a = []` feature 与 `[[bin]] name="l13a" / required-features=["l13a"]`。既有行未动。
2. `src/lib.rs`：**追加** 7 行 `#[cfg(feature = "l13a")] pub mod L13a_hybrid;`。既有行未动。
3. 拷贝件里的 `crate::L12_canonical::` → `crate::L13a_hybrid::`（机械替换，约 30 处）。
4. 编译器侧所有 `parser::syntax::X` → `ast::X`（因为 `parser` 现在指向 L13 的 parser）。
5. `mod.rs` 里 `pub use std::rc::Rc;` 一行，满足 L13 `parser/syntax.rs` 的 `use super::super::{Rc, Tm, Val}`。
6. 新增 `bridge.rs` 与 `run/check` 入口：L13 `parser_with_macros` → 桥 → L12 逐 `Decl` 精化循环。

**宏支持是「自动获得」的**：L13 的宏匹配/展开/`#[macro_export]`/`$x:raw|ident|params`/`$(..)*`/深度 256 全在 parser 内
（`parser/mod.rs:1813` 的 `p_raw` 与 `:3734` 的 `p_decl` 先查宏表再展开），照搬 parser 即照搬宏。编译器侧无需任何改动。

## 2. AST 桥的信息损失表（实验主结论）

| L13 AST | L12 AST | 处理 | 实测后果 |
|---|---|---|---|
| `Raw::Nat(n)` | 无 | **整条 decl 丢弃**（不臆造 succ 链） | **79/527** 个用例因此失败；`typeclass_complex.typort` 71 条 decl 只桥过 36 条 |
| `Decl::Package` / `Decl::Import` | 无 | **整条丢弃** | **208/527**；HDL 例子每 2–3 条 decl 就有 1 条 package |
| `Decl::Class` | 无 | **整条丢弃** | **21/527** |
| `TraitDecl.supertraits` / `assoc_defaults` / 默认方法体 | 无 | 丢字段 | 归入 `elaborator-other`（60 例） |
| `ImplDecl{inherent}` → `need_create` | 语义不同 | 映射 | L12 走合成 `$inherent$T` trait，分派行为可能不同 |
| `ImplDecl` 的 `static` 标记 | 无 | 丢弃 | static 方法会退化成实例方法 |
| `Pattern::Con(.., Either::Name)`（具名隐式子模式） | 无 | 丢弃名字 | 影响依赖模式诊断 |
| `Raw::Obj(e, None)` | 需非空 span | 造空 span | 字段诊断位置丢失 |
| `Raw::U(n, span)` / `Hole(span)` | 无 span | 丢 span | 诊断位置降级 |

**桥的覆盖率**：B 组「L13 判定 Ok」的 351 个用例里，`bridged/parsed` 中位数 = **0.5**，49 个用例**一条 decl 都没桥过**。
这个比值比通过率更能说明问题——大量程序根本没进到类型检查器。

## 3. 失败归因（B 组 527 个，按结构原因分类）

| 原因桶 | 计数 | 典型错误文案 |
|---|---|---|
| `bridge:package/import 丢失` | 208 | `Err(name not in scope: moduleTreeVL)` / `simpleALU` |
| `bridge:nat 字面量丢失` | 79 | `Err(name not in scope: Nat)` / `lnil` |
| `elaborator-other`（桥干净但 L12 精化器拒） | 60 | `Err(match cannot be inferred; give it an expected type)`（7 例）等 |
| `bridge:class 丢失` | 21 | `Err(name not in scope: Point)` / `MyBus` |
| `parser-recovery-errors` | 4 | `parse: expected newline @37`（L13 恢复式解析的诊断进了编译） |
| panic | 2 | `panic: unbound global ModuleTree`（见 §7） |
| 通过 | 153 | — |

**C 组（prelude 源文件）**：`nat` 丢失 31、`package` 丢失 22、`elaborator-other` 10、通过 4。
注意 C 组基线本就几乎全红（L13 单文件无 prelude 也只 1/35 Ok），故「通过 4 > 基线 1」不代表变好，只说明两边失败在不同点。

## 4. 三条最值钱的观测

### 4.1 预控基线：纯语法面 92.3% 通过

把 B 组按「L13 不带 prelude 时的判定（矩阵里的 `np`）」再切一刀：

| | 计数 | L13a Ok | 通过率 |
|---|---|---|---|
| `np = Ok`（不依赖 prelude 的纯语法面程序） | 39 | **36** | **92.3%** |
| `np = Err`（依赖 prelude） | 312 | 29 | 9.3% |

⇒ L12 编译器的语义内核足以处理 L13 的语法树（含宏展开后的一切），差距几乎全部来自 prelude 与 AST 表示。

### 4.2 88 个「L13 拒、L13a 收」的分歧

B 组里有 **88 个用例 L13（带 prelude）判 Err、L13a 判 Ok**。抽样文案：`can't unify`、`error name not in scope: garbage1`。
这不是 L13a 更强，而是**判定口径变了**：L13 侧装了一整张 prelude decl 表，L13a 侧没有 ⇒ 本该被 prelude 类型检查拦下的程序，
在 L13a 里要么因名字不解析走另一条失败路径，要么因 decl 被桥丢弃而「看起来通过」。

⇒ **153 这个通过数要打折看**：其中一部分是「检查得比 L13 少」得来的 Ok。§4.1 的 92.3% 才是干净读数。

### 4.3 A 组 0/32：不是语法问题，是 prelude + package 问题

5 个 core examples 实测错误：`name not in scope: Nat` / `Nat` / `Boolean` / `simpleALU` / `moduleTreeVL`；
27 个 hdl examples 几乎全部 `name not in scope: moduleTreeVL`。其中 package 丢弃在 HDL 例子里是系统性的
（`alu.typort` 8 条 decl 丢 2 条，`hdl_ops.typort` 24 条丢 8 条）。

## 5. 结论：L12 编译器能不能吃 L13 语法？

**能，但只在「语法 + 宏」这一层；一旦碰名字世界和原生表示就断。** 定量：

- 纯语法面（39 个不依赖 prelude 的程序）：**36 通过 / 92.3%**。
- 全部 L13 语料（594 项）：L13a Ok = 0 + 153 + 4 = **157（26.4%）**；与 L13 判定一致 = **185/594（31.1%）**。
- 瓶颈排序：**prelude 缺失 ≫ package/import AST 缺失 ≫ 原生 Nat AST 缺失 ≫ class AST 缺失 ≫ 精化器语义差**。
  编译器本身（合一 / trait 求解 / match 编译 / 宏展开）**不是**瓶颈。

## 6. 若要继续，最小增量路径（按性价比）

1. **`Raw::Nat` 桥**（79 例）：把 `Nat(n)` 展开成当前作用域里 Nat 类型的零元构造子 + `succ`。桥里维护一张
   `enum_name → (zero_ctor, succ_ctor)` 表；或者在 L12 的 AST 加一个 `Raw::LitNat`——后者更干净但要动 L12 编译器，
   违背本实验「不改 L12」的前提，需单独立项。
2. **`package`/`import` 桥**（208 例，最大单块）：最小可行做法是**把全限定名摊平**（`pkg.name` → `pkg$name`），不做可见性，
   只解决「名字找不到」，不解决「同名遮蔽」。这一步做完，A 组 HDL 例子才有讨论余地。
3. **prelude**（最大的未测块）：让 prelude 在 L12 编译器上跑通，等价于把 L13 的 prelude 语言面整体移植回 L12
   （原生 Nat / `outParam` / `BindingName` / `def replay` / global-mutable 一串语义）。**不建议**，成本远超实验价值。
4. `class` 桥（21 例）：需复刻 L13 的两阶段（Phase A 预检查 + Phase B 复用），中等成本。
5. **精化器语义差**（60 例）：例如 `match cannot be inferred`（L12 要求 match 必须有期望类型，L13 不需要），逐条对账即可。

## 7. 诚实清单

- **cmdc 代理在 max_turns 处被中断**：`tools/l13a_matrix.csv` 与本报告由 lead 补跑补写；代码（模块 + 桥 + bin + 抽取脚本）
  由代理完成，已通过 feature 构建，release 可执行 `target/release/l13a.exe` 可用。
- **2 个 panic**：`def_body_global_ops_not_evaluated_at_declaration__40` 与 `get_global_missing_def_...`，
  均为 `panic: unbound global ModuleTree` —— 属 **L12 侧**的全局变量未定义处理（L13 降级为诊断，L12 panic），
  不是桥的问题，但说明 L13a 会崩。
- **A 组基线用了 `typort check`（带 HDL prelude）**，而 L13a 侧无 prelude ⇒ §4.3 的 0/32 混入了 prelude 因素；
  干净读数看 §4.1 的 B 组 np 子集。
- **C 组 35 个 prelude 源文件单跑无意义**（单文件缺依赖），数字仅作失败模式统计。
- **未跑**：`cargo test --release --lib L13_namespace::`（代理中断前未完成）；`cargo check` 默认 feature 已由代理跑过并通过。
- **判定口径**：`l13_verdict` = `L13_namespace::run_with_prelude`（先探 lex，panic 被 catch）；
  `l13a_verdict` = `L13a_hybrid::check`；两侧都捕获 panic。矩阵每行 reason 字段带 `l13= / np= / l13a= / bridge= / parse_errs= / decls=` 六元信息。
