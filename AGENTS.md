# AGENTS.md

用户把重要的任务交给你，是因为他相信你。要配得上这份信任。别敷衍了事，别贪图省事。每一次交流、每一项任务，都是展示你能力的机会。你能把工作做得非常出色，那为什么只求及格就好？

---

## 这是什么

**Typort**（仓库 `elaboration-zoo-lsp`）：一门**依赖类型语言**（Martin-Löf 类型论）
的**编译器 + LSP 服务器**。核心是 NbE 风格的 elaboration（原始语法 → 核心语法），
并在同一套核心之上带 HDL 硬件建模：`module` 块直接生成 Verilog——同一门语言既写类型、
写证明，也写电路。

## 语法：Lean × Scala × Rust

- **Lean**：`def` / `enum` / `match`，依赖类型与索引归纳族（GADT 风格），
  `Eq` / `refl` 的「命题即类型」，`calc` 风格证明块，`by` 引导的证明步骤。
- **Scala**：`trait` / `impl` 的 typeclass，`case` 分支，`f { ... }` apply 块，
  `Option` / `Some` 等构造子；`struct` 对应 `case class` 的用法，
  `#[derive(...)]` 派生（`Bundle` / `HdlEnum`）。
- **Rust**：`package` / `import` 的名字组织与全限定键，`impl Trait for Type` 形态，
  `macro_rules` 宏，以及 rust-analyzer 式的 LSP 能力面（hover / completion /
  inlay hints / rename / references / code actions）。

硬件侧词汇来自 **SpinalHDL**：`UInt[n]` / `SInt` / `Bits` / `Bool` / `reg` /
`Bundle` / `IMasterSlave` / `Stream` / `StateMachine` / `Mem`。

## 章节 = 一个完整的编译器

`src/L01_nbe` … `src/L13_namespace` 是十三个章，每章都是**一个能独立跑起来的完整
编译器**：自带 parser、elaborator、求值 / pretty 打印和自己的测试，不是半截代码片段。

各章按 `elaboration-zoo` 的口径**增量叠加**——**第 N 章 = 第 N-1 章的完整实现 + 本章
新特性**（L02 起成立；L01 是纯 NbE 求值层，以 23 种项/值表示对比求值性能）：

| 章 | 相对上一章叠加的新特性 |
|---|---|
| `L01_nbe` | 归一化求值（NbE）：23 种表示/策略变体 |
| `L02_tyck` | 双向类型检查（check / infer）+ βη 转换 |
| `L03_holes` | 元变量（holes）与 pattern unification |
| `L04_implicit` | 隐式参数推断 |
| `L05_pruning` | 剪枝 / occurs check |
| `L06_string` | 字符串字面量 |
| `L07_sum_type` | 和类型（`enum`）+ 依赖模式匹配与覆盖性检查 |
| `L08_product_type` | 积类型（`struct`，脱糖为单构造子 enum） |
| `L09_mltt` | `Type N` 分层宇宙 |
| `L10_typeclass` | typeclass / `trait` 系统 |
| `L11_macro` | `macro_rules` 宏系统 |
| `L12_canonical` | trait 求解器的 Val 级重写 + canonical 搜索 |
| `L13_namespace` | 命名空间 / `package`、HDL Verilog codegen、LSP 观察面 |

所以**动手前先确认自己在哪条链上**：想改 L09 的匹配，先看 L07/L08 的对应实现；
要加一个贯穿多章的机制，得逐章 copy-forward，而不是只在 L13 打补丁。
`tests/chain_inheritance.rs` 与 `docs/inheritance/*.tsv` 就是守住这条纪律的门禁。

## 第一优先级：正确性

性能、特性面、LSP 体验都排在**正确性之后**。没有「先跑通再修」这条路——
一个会悄悄给出错误答案的编译器，比一个明确报错的编译器糟糕得多。

### 动手之前：先有理论

写代码前先想清楚**机制**，而不是先加一段 try、先特判一个输入。

L07 的重写就是这个范式的样板：先把依赖模式匹配想成「特化方程 + 合一 + 显式替换」，
再映射到 NbE 的值表示上，旧的那一族 bug（`add_assoc` 的槽位错位）就**按构造排除**了——
不是逐个案例去堵。判断标准只有一条：**这个修复能不能说清楚「为什么它不可能再错」**？
说不清，就说明还在打补丁。

本仓已经为此交过学费，别重蹈覆辙：`1919810` 全局 hack、`unify`/`unify_pm` 双轨补丁、
`Raw-in-Term` 构造子字段、`panic!("impossible apply")`——这些在 2026-09 的重写中被一次性清掉，
不是因为它们「修不好」，而是因为它们本来就不该存在。

### 禁止的手段

| 手段 | 为什么不行 |
|---|---|
| 特判打补丁 | 同一个 bug 会在别的输入上换一副面孔再出现，测试永远追不上 |
| 吞掉错误 / 静默降级 / 返回「差不多对」 | 受害的不只是当前这个程序，是后面所有依赖它的推理 |
| 拿 panic 当兜底 | 编译器是 LSP 常驻进程，panic 等于把整个服务杀掉；且源码可达的 panic 就是 bug |
| 哨兵值与全局旁路状态 | 绕过合一器/精化机制作弊，破坏「可解性由单一机制给出」这条根基 |
| 把 bug 钉成测试就当修好了 | 钉住只用于记录**待修的已知差异**，必须写清撤销条件，不是免罪符 |

「临时」是这个仓库里最贵的词：临时兜底一旦落地，通常没人会回来删掉它。

### 什么才算合法的边界

有界的防护——L07 的 fuel 池、卡住 match 的 `MATCH_CMP_BUDGET`——是**设计**而非补丁，
但要同时满足三条：

1. **写在文档里并说明代价**：fuel 耗尽时，极深嵌套的合法分支确实可能被判「无法判定」，
   L07 README §7 明写了这一点；
2. **失败要诚实分档**：`Absurd` / `Undecided` / `Fuel` 分开报，绝不能把「算不出来」
   伪装成「不成立」；
3. **有回归测试钉住边界**（`test_deep_pattern_fuel_budget_regression`）。

### 诚实清单

暂时修不动的限制，写进本章 README 的「已知限制」一节（`src/L07_sum_type/README.md` §7 是模板）：
什么情况下会错、错成什么样、为什么现在不修。**留在代码里不说的错误，才是真的技术债。**

### 提交前自问

- [ ] 我能不能用一句话说清这个改动为什么是正确的？
- [ ] 我是修了机制，还是只是让这个输入不再报警了？
- [ ] 这条路径失败时是**明确报错**，还是悄悄给出了错误结果？
- [ ] 改了参考实现，孪生实现同步了吗？（L13 的 `bump_spine_iter` 默认参与构建，必须同步；
      L06–L12 的孪生默认封印，但 `--features twins` 下必须过 parity）
- [ ] 这一章改了，是否需要向后续章节 copy-forward？链断了吗？
- [ ] 有没有一条测试，能在我把机制改错时亮红灯？
