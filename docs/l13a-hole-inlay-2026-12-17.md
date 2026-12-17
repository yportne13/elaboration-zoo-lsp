# L13a 未求解 hole 检查 + inlay hint 修复（2026-12-17）

> 范围：`src/L13a_hybrid` 引擎侧。参考 L13 的 `Def` 臂 `t_tm.no_metas` 检查，
> 并修掉两类 inlay hint 噪声：`calc` 宏模板生成的 let、重复精化产生的同位置重复 inlay。

## 1. 未求解 `_` 洞检查（参考 L13 的 `no_metas`）

### 1.1 现象

`def bad : Nat = _` 在 L13a 被静默接受（`_` 留下的 meta 变成永不归约的 `?N` 值，
`find unsolved meta` 从不出现）；L13 在 Def 体检查 + trait 求解之后调用
`t_tm.no_metas(...)`，对残留未解 meta 报 `find unsolved meta with type `...``。
L13a 的 `tm_has_unsolved_meta` 只用于 inlay 渲染前跳过含 meta 的标签，不参与判定。

### 1.2 机制

- `Infer.meta_hole: Vec<bool>`：与 `meta` 下标一一对齐，`new_meta` 追加 `false`；
  只有源码 `Raw::Hole` 的检查臂（`check` 的 `(Raw::Hole, a)` 与 `infer_expr` 的
  `Raw::Hole`）经 `mark_hole_meta(&Tm)` 置位（`fresh_meta` 返回 `AppPruning(Meta(m),_)`
  或 `Meta(m)`，两形态都认）。`meta_snapshot`/`meta_restore` 与 App-fallback 的
  `meta.truncate` 同步 `meta_hole.truncate`，保持对齐。
- Def 臂在 `solve_multi_trait` 之后用 `first_unsolved_hole_meta_in_tm` 深度扫描 `t_tm`：
  迭代（深链不爆栈）+ 指针去重（共享子图/间接 meta 环），跟随 `Solved` 的解值
  （解值里可能还嵌着别的 meta；同 L13 `val_no_metas`），非空 spine 的已解 Flex 走
  quote 回退。命中 → `Error("find unsolved meta with type `...`")`，span 取 meta 创建
  时的 `meta_spans`，缺省回退到 def 名 span。
- 新字段 `hole_meta_count`：本次 Def 期间是否新增过 hole meta；没有就直接跳过扫描
  （绝大多数 def 没有洞，不付全树走查成本）。

### 1.3 为什么只认 `meta_hole`（与 L13 的差异，诚实记录）

先把 L13 的 `no_metas` 按「所有未解 meta」直接搬过来跑全量：1516 个 lib 测试里 14 个红，
根因不是洞，而是 L13a 已知的 best-effort 实例 unify 遗留（docs/l13a-correctness-2026-12-17.md
§2.5）：`solve_trait` 选中实例后的 `let _ = self.unify(typ, x)` 失败（`Undecided`）会留下
未解隐参 meta。例：hdl-ops 的 `this + that.into` 留下 3 个 `(width: Nat) → Nat`；
`def u(a: Q[Nat]): Option[Nat] = a.into` 留下 `(a: Q[Nat]) → Type 0`（同一程序 L13 通过）。
全量扫会把整份 hdl prelude 拦在 hdl-ops。

因此本轮按「未求解 **hole**」的字面口径：只报源码 `_` 创建的、仍未解的 meta。与 L13 的
`no_metas` 差异：未解的隐参/trait meta（非 `_` 来源）不报。等 §2.5 的 best-effort unify
修好（隔离该次 unify 的 fuel/kind、只把 Absurd 当不匹配）后，可去掉 `meta_hole` 过滤，
直接对齐 L13 全量 `no_metas`。

### 1.4 回归钉

- `lsp_tests::unsolved_hole_after_def_body_is_rejected`：`def bad : Nat = _` →
  `find unsolved meta with type `Nat``，span 回退到 def 名 `bad`。
- `lsp_tests::solved_hole_is_still_accepted`：`def z : Nat = id[_] zero` 的洞被隐参
  类型解出，仍通过（不是见 `_` 就报错）。
- 旧用例改口径：`tests::test_hole_in_branch` 从 `check` 改成 `check_err` + 断言
  `find unsolved meta`（报错路径的 pretty 仍不得炸）；`tests::test_lambda_calculus_and_strings`
  的 `def m ... = _` 改成等价的五参 λ 项（不再借洞通过）。

## 2. inlay hint：calc 宏模板与重复精化

### 2.1 calc 的「位置很奇怪」的 inlay

`calc { ... }` 的宏展开有多条 `let _c = trans (_c) ($q);`（无注解 let）。
`splice_transcriber` 把转写器模板字面量（`_c` 等）的 span 改写成**整个宏调用区间**
（诊断锚点用，见 parser/mod.rs 注释）；let inlay 用 `x.to_span().end_offset` 作锚点 ⇒
每条 `_c` 的 inlay 都落在 calc 块末尾（三步链 = 2 条，label 是两个不同的 Eq 类型，
甚至截断成 `match` 串）。

修法：`Infer.macro_invocation_spans: Vec<(u32,u32)>` 由 `parser_with_macros_full` 的
`MacroExpansionInfo` 填（surface 的 `run_surface_impl` / `check_with_surface`、prelude 的
`run_with_list_surface` / `check_with_list_surface`、lib.rs `elaborate_l13a` 全接线）；
`is_macro_template_span(&x)` 判断 let binder span 是否恰为某个宏调用区间 ⇒ 是就不推
let inlay（捕获的元变量 token 保留调用点 span，不受影响）。

回归：`lsp_tests::calc_macro_does_not_emit_template_let_inlays`（core prelude 三步 calc
的 `inlay_hint` 为空）。

### 2.2 同一位置两条 inlay（重复精化）

L13a 有几处会对同一段源码再精化一次：class 的 Phase A 字段校验 + create 体复检；
class 方法和 inherent impl 的 `Type.method` 限定 def + trait 字典 def。每次检查都会
经过同一个 `Raw::Let` 的 inlay push ⇒ 同一 (offset,label) 推两次。

修法：`push_inlay_label` 对 `(offset, label)` 去重（`push_inlay_hint` 改为经它入表）；
inlay 是「源码位置上的展示」，同位置同文本重复没有意义。

回归：`lsp_tests::rechecked_let_does_not_duplicate_inlay`（class 无注解字段 → 2 条；
class 方法 / inherent impl → 各 1 条；均不得出现重复 `(offset,label)`）。

## 3. 验证

- `cargo test --features l13a --lib` → **1516 passed / 0 failed / 19 ignored**
  （新增 4 条 lsp_tests：21 条）。
- `cargo test --lib` → 同套。
- `cargo check --features l13a,l12-twin --lib --bin l13a` → 编译通过。
- `cargo test --test chain_inheritance` → 通过。