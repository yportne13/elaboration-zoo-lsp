# T-00：四轨交叉核验（lead 独立复核，源码只读）

> 2026-12-10 · 复核对象：T-A（theory-a）、T-B（theory-b）、T-D（theory-d，修订中）、T-C（在跑）
> 复核方式：逐条对着源码核行号与断言，**不看文档自述**。

## 1 已核实为真的断言

| 来源 | 断言 | 复核证据 |
|---|---|---|
| A | `Val::Match` 的 `cases` 是**源码 Tm**（表示带语法） | `src/L13a_hybrid/mod.rs:593` `Match(Rc<Val>, Env, Rc<Vec<(PatternDetail, Tm)>>, Vec<(Val,Icit)>)` |
| A | 源码 cases 的唯一创建点是 `eval` 的 `Tm::Match` 臂；其余是组合/重建 | `mod.rs:2197/2205`（eval）`1448/1496`（compose）`1679`（frcs 重建）`2063`（v_app pending） |
| A | quote 在同一节点内**按位置切表** | `mod.rs:2508`取 `declb`、`2514/2519`分支体用 `declb`、`2526/2528` scrutinee/pending 用 `decl` |
| A/D | L13 **也有** `Val::VSub`，所以「L13 无 σ」不准确 | `src/L13_namespace/mod.rs:1089` `VSub(Rc<Val>, Rc<Subst>)`（全文件 22 处） |
| D | L13 参考的臂上下文**不消费 σ**，用 eager 精化 Cxt | `src/L13_namespace/pattern_match.rs:614-632`，其中 620-624 注释原文「sigma is recovered from the refined env but NOT consumed here」 |
| D | L13a 的臂上下文用 `subst_cxt(σ)` + `wrap_sub(σ, expected)` | `src/L13a_hybrid/pattern_match.rs:243`、`:252` |
| B | L13a 无终止性检查（L12/L11/L07 亦无） | `grep termination` 在 `src/L13a_hybrid` `L12_canonical` `L11_macro` `L07_sum_type` 各只有 1/1/1/0 处**注释**，无检查函数 |
| B | L13 的 Level A 检查**自标不健全**（启发式） | `src/L13_namespace/bump_spine_iter/termination.rs:5` 原文「判据（启发式，**不健全**）」；:14-19 列已知放行（换参 / 构造器包裹增参 / `Obj` 派发逃逸）；参考版同位 `elaboration.rs:182` `check_def_termination` |
| 本轮（lead） | `eval` 的 `Tm::Match` 臂有**静默造出不变量违例**的分支 | `mod.rs:2191-2211`：2197 `None => Val::Match(Rc::new(val), …)`，此时 `val` **已是 `Val::SumCase`** ⇒ 造出「卡在构造子上的 match」，且**不置** `lossy_readback` |

## 2 被复核**推翻**的断言（必须改，否则会被带偏）

| 来源 | 原断言 | 实际 |
|---|---|---|
| D | 「L13 的 quote 分支体用**真实表**（`mod.rs:4628-4629`）」 | `4628` 是 `eval(declb)`（存根表）、`4629` 是 `quote_inner(decl)`（**真实表**）；即 **eval 存根 + quote 真实**。而 L13a 是 **eval 存根 + quote 存根**（`2514/2519`）。真正分歧在「**quote 那一步用哪张表**」 |
| lead→D 的口头更正 | 「L13 有终止性检查 ⇒ 在它接受的程序上强归一 ⇒ 能过是因为 SN」 | **不成立**：Level A 自标不健全、有已知放行 ⇒ L13 也不在强归一片段 |
| A | 「L13 无 σ」（A 自己已在 §7 修正） | 同上，L13 有 `VSub`；可检验差别是「eager 写回槽位」vs「每次读点新建包裹节点」 |

## 3 交叉印证后的**收敛结论**（A/B/D 三轨一致，且与本轮实测吻合）

1. **病在表示，不在寄存器/闸门**：`Val::Match` 把源码 case 树放进值层，且 quote 对同一节点按位置切两张 δ 表
   ⇒ quote 既不是任何 eval 的左逆，也不是 `Val/≡` 上的函数 ⇒ 「读回相同 ⇒ 同义」只是注释断言。
2. **无强归一**让「全量 nf 再做比较」不可计算（B 的停机编码论证；A 的 Thm 1 同构），
   于是实现只能在「partial（fuel，诚实报 Fuel）」与「incomplete（存根表不透明）」之间选——
   本仓两者都用，且**切表是静默的**（不记 lossy）。
3. **同一指称的多份表示是常态**：`frcs_env` 逐槽 `Rc::new(VSub)`、`frcs` 重建 Match、
   quote→eval 往返、慢路径用存根表重求值——每一条都能造出「同来源、不同表示史」的副本；
   比较器建立在「表示 = 指称」上，于是 `≡_δ` 比 `≈_impl` 粗，**必然复发**。
4. **L13 为什么过**：臂边界 eager `update_cxt`/`refresh` 把 σ 消费干净、环境物化并同锚定，
   两侧求值史被压成同一层同一表（D）；**不是因为 SN**（B/lead 已核实 Level A 不健全）。
5. **性质**：completeness 缺口（`Undecided` 分档是正确的诚实方向），不是把不等判等；
   任何「加预算/放宽闸门/更深展开」都被 (2) 的理论排除，且与实测一致（100k 预算 / 20M fuel 全负）。

## 4 下一步（等 T-C 落地后执行；均为**可证伪**实验，不是修法）

- **E-1（一行改动，最高性价比）**：把 L13a quote 的**分支体 quote**一步从 `declb` 改成 `decl`
  （对齐 L13 `mod.rs:4629`），其余不动。预测：若 §16.4 的「一步 ι」差异消失或后移 ⇒ 「两表规范形」
  这条成立；若 75 次读回计数与差异**完全不变** ⇒ 副本全在 σ（D 的 §3/§4 更强）。注：历史上在**非法**
  复现上试过此变体曾栈溢出，故必须在合法复现 `prefix_20` 上重测，并单独看是否溢出。
- **E-2（纯观测）**：在 `mod.rs:2197` 的 `None` 分支打计数（scrutinee 的 case_name + `datas.len` +
  `cases.len()` + `env.len()`）。预测：合法复现上必然出现 `case=false`/`true`（空构造子枚举）的命中；
  若一次都没有 ⇒ §16.4 的残式另有来源（回到 E-1）。
- **E-3（不变量）**：断言 `env.len() <= l`（D 的 I1）。预测：`prefix_20` 必命中、`prefix_19` 与 prelude 必 0 命中。

三条都做完再决定走「共享 MatchVal（A 的 R1）」还是「eager 锚定（D 的②）」，两者都要按 §17.1 的判据验收。
