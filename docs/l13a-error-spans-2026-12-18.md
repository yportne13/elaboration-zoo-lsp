# L13a 错误诊断下划线 span 修复（2026-12-18）

> 背景：LSP 默认引擎切到 L13a 后，用户报「报错时下划线位置不对」。
> 用 `Engine::L13a` 与 `Engine::Reference` 对同一份错误源码逐条比对诊断 range 发现
> 是 L13a 的 **错误 span 归因** 退化：类型错/未解 hole/注解不是宇宙/非穷尽 match 的
> 诊断落到了 def 名、整条 let、整个 match 或整个 App 的 union 区间，而不是出错的子项。

## 最小复现 / 修复前后（`&src[start..end]` 切片）

| 类别 | 源码 | 参考版（L13） | L13a 修前 | L13a 修后 |
|---|---|---|---|---|
| 未解 hole | `def bad : Nat = _` | `_` | `bad` | `_` |
| 注解不是宇宙 | `def bad : 0 = zero` | `0` | `bad` | `0` |
| let 注解不是宇宙 | `def bad : Nat = let x : 0 = zero; zero` | `0` | `x : 0 = zero` | `0` |
| 非穷尽 match | `def bad (n : Nat): Nat = match n { case zero => zero }` | `n` | `n { case zero` | `n` |
| 非函数应用 | `def bad : Nat = zero 1` | `zero` | `zero 1` | `zero` |
| 缺失字段投影 | `def bad : Nat = Nat.nope` | `nope` | `Nat.nope` | `nope` |

另外确认**不是**：byte vs char / UTF-16 列号转换（`offset_to_position` 对中文、emoji、
CRLF 的输出均与参考版一致）；宏展开 span（L13a 按设计指向宏调用点，参考版指向模板
定义 token，属既有设计差异，未改）。

## 根因（路径:行号以修后为准）

- `Error` 的 `Option<Span<()>>` 主要靠 `check` / `infer_expr` / `check_universe` 的
  `current_span` + `raw_span_pref` 兜底（`src/L13a_hybrid/elaboration.rs:318`、`:2713`、
  `:505`）。`raw_span_pref`（`src/L13a_hybrid/surface.rs:111`）对一个 Raw 返回所有叶子的
  **union**，不是具体出错子项的位置；3dd4e3bd 起用它当统一兜底后，各处的「无 span」错误
  都会落到整个表达式上。
- **hole**：L13a 的 `Raw::Hole` 是 unit 变体（L13 是 `Raw::Hole(Span)`），parser 在
  `kw(Hole)` 处丢掉 `_` 的 token span。`check` 的 wrapper 对 `Raw::Hole` 拿不到 span，
  `current_span` 仍是外层（通常 none），`new_meta`（`src/L13a_hybrid/mod.rs:1420`）把
  `meta_spans` 记为 `None` → 收尾的未解 hole 检查回退到 `name.to_span()` → 下划线画在 def 名。
- **check_universe**：`Error::new("expected universe, got …")` 没有 span，也没有像 `check`
  那样做 current_span 兜底；错误一路向上被 `elaborate_l13a` 的 `e.1.or(fallback)` 兜到
  `l13a_decl_span`（def/class 名）或 let 的 union 区间。
- **非穷尽 match**：`Compiler` 的 `first_span` 只在臂级错误时设置，缺构造子的覆盖检查错误
  是 `Error(…, None)` → `check` wrapper 用 `Raw::Match` 的 `raw_span_pref`（scrutinee ∪
  各臂模式）兜底 → 下划线横跨 scrutinee 与第一个模式。
- **App / Obj**：`infer_expr` App 臂的「非 Pi / icit 不符 / 隐参插入失败」与 Obj 臂的字段
  投影失败原来都没有具体 span → wrapper 用整个 App / Obj 的 union 兜底；L13 在对应位置用
  函数子表达式 / 字段 token 的 span（`t_span = t.to_span()`、`t.clone().map(...)`）。

## 改动

- `src/L13a_hybrid/parser/syntax.rs`：`Raw::Hole` → `Raw::Hole(Span<()>)`（照 L13）；
  `Pattern::to_raw` 的 Any 传自己的 span。
- `src/L13a_hybrid/parser/{mod,ops,derive}.rs`：源码 `_` 的 token span 进 `Raw::Hole`；
  省略注解 / 编译器合成 / 错误恢复用的 Hole 用 `empty_span(())`。
- `src/L13a_hybrid/elaboration.rs`：
  - hole 分支 pattern 改 `Raw::Hole(_)`（其余构造点补 `empty_span`）；
  - `check_universe` 套与 `check` 同款兜底（`check_universe_inner`）：注解的 span 是
    「不是宇宙」错误的自然位置，并让 `insert` 产生的 meta 的 `meta_spans` 也记注解；
  - 检查 `Raw::Match` 时，`compiler.compile` 的无 span 错误（缺构造子）补 scrutinee span；
  - `infer_expr` App 臂把函数头插入失败 / icit mismatch / 非 Pi unify 错误补 `fn_span`；
  - Obj 投影 / trait_wrap `has no object` 等错误补字段 token span。
- `src/L13a_hybrid/surface.rs`：`raw_span_pref` / `raw_span` 计入 `Raw::Hole` 的 span。
- `src/L13a_hybrid/raw_pretty.rs`、`src/L13a_hybrid/canonical.rs`（2 处合成 Hole）、
  `src/L13a_hybrid/bump_spine_iter/machine.rs`（l12-twin 门控下同一 parser AST 的 pattern 同步）：
  跟随 `Hole(Span)` 改。
- 测试：`src/L13a_hybrid/lsp_tests.rs` 的 `unsolved_hole_after_def_body_is_rejected` 期望
  由 `bad` 改 `_`；`src/l13a_engine_tests.rs:246` 新增
  `l13a_engine_error_spans_anchor_at_faulting_subexpression`（6 类端到端诊断 range 断言）。

## 验证

- `cargo test --lib l13a_engine_tests`：6 passed（含新 6-case span 回归）。
- `cargo test --lib L13a_hybrid::lsp_tests`：21 passed。
- `cargo test --lib`：1540 passed / 1 failed / 19 ignored；唯一失败为
  `L13a_hybrid::prelude::prelude_load_tests::adder_proof_example_full_prelude`，
  与本次 span 改动无关（新示例的 `Eq` 参数裸换行 L13a parser 不接受；lead 在改该示例）。
- `cargo test --test hdl_completion_tests`：11 passed。
- `cargo check --lib --features l12-twin`：通过（孪生 `machine.rs` 同步）。

## 未覆盖 / 风险

- 唯一被改的公共 AST 表示是 `Raw::Hole`；所有 `Raw::Hole` 出现的文件均同步（含 l12-twin 门控
  的 `bump_spine_iter/machine.rs`）。
- App/Obj 的 span 归因只补了上述已确认的几处；其余更偏「语义差异」的情况（如 `1 + true`
  在 L13a 报 `can't unify Boolean == Boolean`）是缺少 L13 的 expected-directed `check_app_obj_direct`
  快路径，属另一条问题，未在本轮处理。
- 未解 hole 修复后，`meta_spans` 也会带 hole 的 span；`meta_spans` 与 `meta` 同步（含
  `meta.truncate` 处的成对 truncate）。
