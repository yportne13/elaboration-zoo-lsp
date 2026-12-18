# L13 有、L13a 没有的特性（对照审计，2026-12-17）

> 目的：给「要不要补到 L13a」做判断用。只列 **L13 有而 L13a 没有** 的
> 用户可见能力 / 引擎行为；同名的实现结构差异（L13 用 update_cxt，L13a 用 σ；
> 原生 Nat vs succ 链）不列入本表（见 §9 第 3/4 条）。
> 证据：读 `src/L13_namespace`、`src/L13a_hybrid`、`src/lib.rs` + 少量 CLI 实测。
> 本轮只做分析，未改代码。

## 0. 速览

| # | L13 特性 | L13a 现状 | 影响面 | 成本估计 |
|---|---|---|---|---|
| 1 | package / import 命名空间（含五级名字解析、跨文件依赖） | 完全无：parser 无 Package/Import，`package a` → parse error | 多文件项目完全不能用 l13a；命名空间补全 / import 补全都失效 | **XL** |
| 2 | Level A 递归终止性检查 | 无；`def loop(x: Nat): Nat = loop x` 被接受 | 明显非终止程序通过类型检查；求值可能挂死 | M |
| 3 | eval 时间预算 / 超时 / DanglingLevel 诊断 | 无（没有 deadline、没有 checkpoint、没有 `--max-infer-ms` 生效） | LSP 遇到循环求值整个 worker 卡死 | M |
| 4 | ~~0 参 def 的 def-replay（副作用体重放）~~ **已补 2026-12-18** | 已实现：声明期 effect 扫描 + 0 参 effectful def 每次 lookup 重放 body；纯 prim 白名单 | 无参全局副作用 def 语义对齐 L13 | 已完成 |
| 5 | ~~canonical iddfs 搜索 + 错误里的 search 闭包 + quickfix~~ **已补 2026-12-18** | 已实现（`canonical.rs` + `quickfix_records` 旁挂 + diagnostic.data/quickfix_map）；见 `docs/l13a-canonical-quickfix-2026-12-18.md` | 「Canonical Quick Fix / 寻找解」恢复 | 已完成 |
| 6 | ~~match 分支体**多错一次性收集**（accumulated_errors）~~ **已补 2026-12-17** | 已实现：臂级错误收集 → 首条 Err，其余 `accumulated_errors` → LSP 独立诊断 | 一个 match 多个分支同时标红 | 已完成 |
| 7 | defer_println / 两阶段诊断（先 tyck 后 nf） | 无：println 当场 nf | 只影响诊断到达时序（慢 nf 挡 tyck 错误） | S–M |
| 8 | 生产级 twin engine（bump_spine_iter + 观察面 + 常驻检查点） | L13a 孪生 10k 行未接线（l12-twin 门控，无调用点、无 parity） | 无 L13a 性能版可选引擎 | **XL** |

另有已知**有意收窄**的差异见 §9（未求解 meta 检查只认 `_` 来源、
L13 的 Nat defaulting 未搬）。

---

## 1. package / import 命名空间（最大缺口）

**L13**
- 语法：`Decl::Package { path }` / `Decl::Import { prefix, names, wildcard }`
  （`src/L13_namespace/parser/syntax.rs`）；parser 在
  `src/L13_namespace/parser/mod.rs:3020`（p_package）/:3037（p_import）。
- 语义：`src/L13_namespace/elaboration.rs:2598`（Package）/:2607（Import）。
  `package a.b` 设 `cxt.namespace_prefix`，后续声明自动带前缀；
  `import ns.{a, b}` / `import ns._` 进 `Infer.import_map`（文件局部）；
  Var 解析五级链（局部 → decl 精确键 → import 别名 → namespace 前缀 →
  .name 后缀唯一回退，歧义报错并给 import 建议）。
- LSP/product：`file_deps` / `file_namespaces` / `file_namespace_regs`
  依赖图与 rebuild（`src/lib.rs:2711` update_deps、`:2829` rebuild_set），
  import-context 补全（`src/lib.rs:2602` import_context_completions）、
  namespace 补全、跨文件 goto/references/rename（依赖 import 解析）。
  L13 README §1.2 有全表。

**L13a**
- lexer 的 `TokenKind` 没有 `PackageKeyword`/`ImportKeyword`
  （对比 `src/L13_namespace/parser/lex.rs:22-23`，L13a 的
  `src/L13a_hybrid/parser/lex.rs` 无这两个）；`Decl` 无这两个变体。
  CLI 实测 `package a\ndef x : String = "hi"` → `Err(parse error)`。
- 无 `namespace_prefix` / `import_map` / 依赖图 / rebuild；每文件只是
  clone 常驻 prelude 后独立 elaborate（`elaborate_l13a`）。
- 连带缺失：namespace/import 补全（`import_context_completions` 读的
  `self.cxt` 在 L13a 路径不产），import 建议，import 别名的 hover/goto。
- 注：`Engine::L13a` 下普通单文件内的 references/rename 仍可用（走
  `all_hover_tables_owned`，跨 prelude 也可见）；但**跨文件**依赖没有
  分析，普通文件之间的 goto/references/rename 不成立。

**为什么大**：parser 两个 decl + 名字解析（多处 Cxt 查询/注册、`prefix_decl_name`、
后缀回退/歧义/建议）+ LSP 依赖图/补全 + 大量测试。还要决定 `package` 的
声明键、trait 方法名不加前缀等细节。建议优先级：如果只想单文件 l13a，
可长期不做；要 l13a 当多文件产品引擎，这是第一 blocker。

## 2. 递归终止性检查（Level A）

- L13：`src/L13_namespace/elaboration.rs:112` 起（`check_def_termination`，
  Def 臂在 body check 后调用，:1547）；`TERMINATION_ALLOWLIST`（:136）。
  判据：每个自调用至少有一个实参是「结构位置模式变量」；否则报
  `cannot prove termination of recursive call to 'f'`。
  测试 `termination_check_tests.rs` 覆盖拒绝直接自调用/循环证明/
  计算值实参、接受结构递归与嵌套 match 链等（已知不健全点也钉了）。
- L13a：无该函数（grep 无 `check_def_termination`/`cannot prove termination`）。
  CLI 实测 `def loop(x: Nat): Nat = loop x` → Ok（L13 同源报上述错）。
- 影响：非终止程序通过 tyck，求值时可能无限归约（且 L13a 无 eval 超时，
  见 #3）。迁移成本：抄 L13 的 TermWalker + allowlist（约 300 行）+ 测试；
  L13 自己说这是启发式不健全，需要同步 allowlist 并接受误杀/漏放。
- 备注：L13a 自己的 `unify_fuel`/`MATCH_CMP_BUDGET` 只管合一，不管求值。

## 3. 求值预算 / 超时 / dangling level 护栏（eval_budget.rs）

- L13：`src/L13_namespace/eval_budget.rs`（协作式 checkpoint，eval 主循环
  每 2^20 次迭代查 deadline，超时 `panic_any(ElabTimeout)`）；`NatChainOverflow`
  （`NAT_CHAIN_LIMIT` 1<<22，防 nat_mul 展开巨链）；`DanglingLevel`
  （`lvl2ix` 越界不裸 panic，而由边界落 ERROR 诊断，LSP 不死）。
  接线：`process_file` 里 `scope_default(on_change_budget_ms())`（默认 20s，
  env `LSP_INFER_BUDGET_MS`），`--max-infer-ms` CLI；超时文案
  `elaboration timed out after N ms (possible non-terminating definition)`。
- L13a：grep 无 deadline/checkpoint/`eval_budget`。`process_file` 在
  `if self.engine == Engine::L13a { elaborate_l13a(...); return; }`
  （src/lib.rs:3294-3301）处**早退**，后面的 `scope_default` 根本不会设；
  `elaborate_l13a` 的 catch_unwind 也不认 `is_timeout`。
  `lvl2ix`（src/L13a_hybrid/mod.rs:798）曾是 `debug_assert!(false, ...)` +
  release 返回 `Ix(0)`（静默降级），不是 L13 的 `DanglingLevel` 诊断。
  **2026-12-17 随访：已改为无条件 `assert!` panic**（debug/release 都 panic，
  不再静默 Ix(0)）；lib 测试与 32 例 example probe 全绿。
- 影响：LSP 内一个循环求值（`println (loop zero)` 之类）就会把 worker 卡死；
  CLI 同理。这是 L13 最实际的「安全网」，与 #2 互补（#2 只拦一类）。
- 成本：中。要加 eval 主循环 checkpoint（L13a 的 eval 也需要类似 tick 位置）
  + lib.rs on_change 路径的 scope 设置 + 超时/ dangling 分支的 catch 处理。
  `NatChainOverflow` 对 L13a 的 succ-chain 表示可能也有意义（quote 链）。

## 4. def-replay（0 参、含全局副作用的 def 在引用时体重放）【2026-12-18 已补】

- L13：`def_needs_replay` / `scan_def_replay` / `REPLAY_GLOBAL_OPS`
  （src/L13_namespace/mod.rs:3944-4000 一带）、`def_replay_memo` 字段。
  0 参 def 的体（传递地）调用了 create/change/get_global 等全局副作用
  prim 时，登记值存 `Val::Decl` 占位不求值；每次 `Tm::Decl` 求值命中
  replay 名单就清空 env 重放 body —— 这样 HDL 的 `always`/`blackbox` 之类
  的语句在每次引用时都生效（README §1.4）。
- L13a：grep 无 replay 相关（`def_needs_replay`/`def_replay_memo` 都为 0）。
  实际后果见 docs/L13a-parity-2026-12-16.md：`always @(*)`、blackbox 的
  prelude 修复是「显式补一个 Unit 参数」绕过——L13a 对无参 def 用声明期
  缓存，零元调用不会在运行期重放副作用；文档原话是「若未来 L13a 改为
  参数化重放无参 def，可再收敛这组 dummy 参数」。
- 影响：语言/运行时语义差异；有副作用、无参数的工具 def 行为不同。
  迁移要动 eval 的 `Tm::Decl` 臂 + 预扫描 + 缓存；成本中到高（有递归/
  环敏感扫描，需做 memo 防炸）。还要再改回 prelude 的 dummy Unit 参数。
- **已补（2026-12-18）**：`Infer.def_effectful: FxHashSet` + `def_replay_body:
  FxHashMap<SmolStr, Rc<Tm>>`；`tm_has_effect` 用「prim 且不在纯白名单 ⇒
  effectful」的保守分类（覆盖 get_global_default、report_check_issue、check_comb_cycles、
  file_* 等；纯名单 string_concat/str_eq/str_indent2/nat_to_dec/width_range/
  nat_is_ground）；声明期 0 参 effectful def 不 eval（存 placeholder），eval 的
  Tm::Decl 每次重放 body。**不用 L13 的 per-name memo/递归扫描**：声明时一次
  扫完集合，传递查表 O(1)，无 memo 失效/截断假阴性。回归
  `test_def_replay_zero_arg_effectful_def`；3 条依赖旧「声明期副作用」的测试
  改写（tests.rs 2 条 + lsp_tests 1 条）；lib 1520 passed、32 例 probe 32/32。
  详见 `docs/l13a-def-replay-2026-12-18.md`。

## 5. canonical 搜索（iddfs）/ search 闭包 / quickfix【2026-12-18 已补】

- L13：`src/L13_namespace/canonical.rs`（`Infer::iddfs` / `search`）；`Error`
  （`src/L13_namespace/mod.rs:1906`）带 `Vec<Box<dyn Fn() -> Option<String>>> `
  的 search 闭包；L13 的 hole 未解报错会带「解候选」；lib.rs 的 `quickfix_map`
  + `code_action` → “Canonical Quick Fix / Search solution” 命令。
- L13a（改前）：`Error(String, Option<Span>)` 无闭包；无 iddfs/canonical；
  `elaborate_l13a` 每个文件把 `quickfix_map` 置空，code_action 无候选可给。
- **2026-12-18 已移植**：`src/L13a_hybrid/canonical.rs` 是 L13 同名模块适配 σ 值
  表示的 iddfs/search；`Infer::meta_search` 在 `mark_hole_meta` 时记录 detached
  (cxt, 期望类型)，未解 hole 处把惰性闭包放进 `Infer::quickfix_records`（按
  message 与 Error 配对——Error 保持 2 字段 40B + Send）；`elaborate_l13a` 填
  diagnostic.data id 并把闭包放进 `quickfix_map`。只有 `quickfix_collect=true`
  （LSP `elaborate_l13a` / `run_with_surface*`）才收集，CLI/prelude 的 5k 个 `_`
  不付 detached-snapshot 成本。设计与 A/B 数据：`docs/l13a-canonical-quickfix-2026-12-18.md`。
- 影响：恢复 L13 同款「Canonical Quick Fix / Search solution」；搜索仍是启发式
  （depth 5 / target_limit 6），可能无候选。L13 的 import 建议 fix 仍无（无 package/import）。

## 6. match 分支体多错误收集（accumulated_errors）【2026-12-17 已补】

- L13：`Compiler::compile` 返回 `Result<Vec<Warning>, Vec<Error>>`，
  `elaboration.rs:1286-1289` 把其余错误塞 `infer.accumulated_errors`；
  lib.rs 把每条当独立 Diagnostic 发布（所以一个 match 里多个分支可以同时
  标红）。
- L13a：`src/L13a_hybrid/pattern_match.rs:152` 的 `compile -> Result<(), Error>`，
  `elaboration.rs:447` 直接 `?`；无 `accumulated_errors` 字段。
- 影响：只有第一条臂错误。成本：中（要改 compile 的返回/逐臂错误聚合 +
  观察面/诊断排水）；需注意「第一个错误」也参与 Err 返回的现有测试/文案。
- **已补（2026-12-17）**：`Compiler.arm_errors: Vec<Error>` 收集走查/特化/分支体
  错误并继续扫后续臂；`compile` 末尾首条 `Err` 返回、其余 `infer.accumulated_errors`；
  `elaborate_l13a` 逐 decl drain 成独立 Diagnostic。回归：
  `test_match_branch_body_errors_are_accumulated`、
  `l13a_engine_match_branch_errors_are_all_reported`；lib 1519 passed。详见
  `docs/l13a-match-multi-error-2026-12-17.md`。

## 7. defer_println / 两阶段类型检查

- L13：`Infer.defer_println` + `println_jobs`（mod.rs:2035-2039），
  lib.rs 先 `defer_println=true` 跑一遍（tyck 错误先到 client），再 drain
  `println_jobs` 做可能很慢的 nf（lib.rs 注释“Phase 1 fast”）。
- L13a：无 `defer_println`/`println_jobs`：elaborate_l13a 处理 println 的
  当场 `infer.nf(...)`，后面的错误要等。
- 影响：定义型诊断时序（慢的 normalise 会挡 tyck 错误的上屏）。纯 UX，
  不是语义。成本：中（要拆两阶段/存作业；L13a 的 println 处理在循环里）。

## 8. 生产 twin engine（bump_spine_iter）

- L13：`Engine::Twin` 在 2026-12-18 前是默认 LSP 引擎（`lsp_default`）；`bump_spine_iter`
  有完整观察面 push、resident prelude 检查点（`prime_resident`/`observe_user`）、
  arena compact、PreludePool 等；现在是产品级可选性能引擎（默认已改 L13a）。
- L13a：`bump_spine_iter` 约 10k 行，`#[cfg(feature="l12-twin")]` 门控
  （mod.rs:195-196），**全仓没有调用点**，无 parity 测试，无观察面；
  docs/l13a-simplicity-2026-12-17.md §7 专门记录了「未接线」。
- 影响：L13a 没有可用的性能孪生/常驻引擎；只有 reference 实现。
  成本 XL（要么接线，要么删）。若不做，建议在 README 上写明它不参与产品。

---

## 9. 已知有意收窄（不算新发现，但「L13 有而 L13a 没有」）

1. **未求解 meta 检查**：L13 的 `no_metas` 扫**所有**未解 meta（L13 在 Def 后
   若无解则报 `find unsolved meta ...`，还带 Nat defaulting：未解 type meta
   试默认成 Nat + TY001 警告）。L13a 本轮只扫 **源码 `_` 产生的 meta**
   （meta_hole 标记）——因为全量扫会撞 L13a 的 best-effort 实例 unify 遗留
   （docs/l13a-correctness-2026-12-17.md §2.5：hdl-ops prelude 的
   `this + that.into` 有 leftover meta）。等 §2.5 修好可去掉过滤对齐 L13。
   L13 的 Nat defaulting 在 L13a 没有（现在直接报 unsolved hole）。
   文档：docs/l13a-hole-inlay-2026-12-17.md §1.3 + README §5。
2. **覆盖义务方向**（l07-l13-known-diff.md #7/#18）：L13 的 Undecided 不
   计覆盖义务，L13a 按可达处理——L13a 更严（L13 可能静默接受非穷尽 match），
   不是 L13a 缺特性。**不补**。
3. **精化载体**：L13 用 update_cxt/refresh，L13a 用 σ 显式替换 / frcs；
   两者路线分叉，不是可移植特性。**不建议**把 L13 的载体搬来。
4. **内存/性能实现**：L13 有 FORCE_MEMO、PreludePool、常驻 twin、
   `drain_tm` 迭代 drop 等性能机制；L13a 自己的性能路线不同
   （docs/l13a-perf-round2/3）。不是功能特性，不建议照搬。

## 10. 容易误判的「缺特性」——其实 L13a 已经有

README §5 有一句老话：「LSP 面板层（doc comment、quickfix/canonical、
formatting、跨文件宏导出）仍在 L13_namespace 的 decl 表上，L13a 侧没有
对应接线」。核对代码后，其中三项已经**不是**缺口（除 quickfix 外）：
- **doc comment hover**：`Engine::L13a` 的 hover 分支里显式调用了
  `self.hover_doc_text(&def_span)`（src/lib.rs:657-670 附近）→ 走
  document_map 的源文本，与 L13 同一实现，可用。
- **formatting**：`format_document_at`（src/lib.rs:3736）只用 document_text
  + format_document，与 engine 无关 → L13a 可用。
- **跨文件宏导出**：`elaborate_l13a` 接 parser_with_macros_full 后把
  `exports` 并入 `self.l13a_macros`（src/lib.rs:1655-1660），且 prelude 的
  导出宏在 load_l13a_prelude 也灌入（:1619-1622）→ L13a 已有跨文件宏。
- 有：hover / completion / inlay / goto（单文件+prelude）/ references /
  rename / expandMacro / diagnostics（ERROR、check_issues、println）。
- 仅 quickfix/code action、import/namespace 补全等属上面的 #1/#5。

## 11. 实测命令（补充证据）

- L13a CLI：`l13a check pkg.typort --full`，内容是 `package a
def x : String = "hi"`
  → `parse error`（L13a parser 无 Package/Import）。
- L13a CLI：`def loop(x: Nat): Nat = loop x`（自带 enum Nat 或 prelude Nat）
  → `Ok`；L13 `l13a ref` 同源 → `cannot prove termination of recursive call to 'loop'`。
- grep 确认 L13a 无 `iddfs|canonical|eval_budget|ElabTimeout|def_needs_replay|
  check_def_termination|accumulated_errors|defer_println`。

