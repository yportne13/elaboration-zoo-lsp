# L13a_hybrid 简洁性 / 死代码审计（2026-12-17）

> 任务：task-5（只读审计；唯一可写文件为本文件）。
> 审计对象：`src/L13a_hybrid/`（参考实现 + `bump_spine_iter` 孪生）。
> 审计快照：2026-12-17 约 03:22（工作树，含其他 agent 的并发修改）。审计期间 owner 已当场修掉若干发现，第 3 节标为「已修复」；剩余待办与行号以符号名为准，落地前请复核当前树。

## 0. 结论先行

- **审计开始时 README 仍是 L12 文案**（118 行，首行 `# L12：canonical 层…`）；lead 已在 02:43 / 02:58 重写为当前 L13a 版。旧问题已解决，当前仅剩 3 处数字/表述要改（§8）。
- **本轮发现并已由 owner 修复**（详见 §3）：prelude 测试属性错位（一条回归被 `#[test]` 丢了）、`unification.rs` 忽略 `unify` 结果与注释矛盾、`parser/ops.rs` 丢弃块内 let 类型注解、`observe.rs` 构造又丢弃 binder 名表、`elaboration.rs` 的 `ty_tm2` 丢弃。这些问题现在都已改写/补注释，**不需要再派工**；建议 final gate 里用测试确认。
- **仍待处理的死代码**：`mod.rs:3343–3534` 的 L12 时代 benchmark helper + `DEMO_SRC`（约 190 行）；`fuel_exhausted`、`lookup_function_by_cases`、`debug_owned_tokens_to_string`、`OwnedTokenSlice`、`RepetitionOp`、`Walk::matched`、`Synth::{synth_hinted,synth_goal}`、test-only `parser/ops.rs:652 var` 等；03:21 非 test 强制构建仍有 41 条 L13a warning（§4）。
- **最大决策项**：`L13a_hybrid::bump_spine_iter`（17 文件 / **10,014 行** / 426,890 字节）由 `l12-twin` 门控，但**全仓 0 消费者、0 测试**；强开 `l12-twin` 的 183 条 dead_code 几乎全来自它。它不是当前可用的 parity 证据（§7）。
- **警告被全局 allow 藏住**：`cargo check --features l13a --lib` 是 0 warning，因为 `src/lib.rs:78` 给整个 `L13a_hybrid` 挂了 `#[cfg_attr(not(test), allow(dead_code))]`。本报告用 `cargo rustc ... -- --force-warn …` 与 03:13 的 cfg(test) `--no-run` 才看到信号；建议收窄这个 allow（§5）。
- 本轮没有改任何源码；只新增本文件。没有运行完整 `cargo test` 通过数（只做 `--no-run` 编译与两条 `cargo rustc` 构建），测试数字以各 owner 的最终运行为准。

## 1. 审计口径与复现命令

| 命令（`$env:CARGO_TARGET_DIR = C:\ezl-target`） | 结果 |
|---|---|
| `cargo check --features l13a --lib --message-format=json` | exit 0；0 warning（被 `src/lib.rs:78` 的 allow(dead_code) 压掉） |
| `cargo rustc --features l13a --lib --message-format=json -- --force-warn dead_code --force-warn unused_variables --force-warn unreachable_code --force-warn unused_mut --force-warn unused_imports`（**03:21 最新**） | exit 0；L13a **41** 条：dead_code 15、unused_variables 11、unused_imports 5、unused_parens 4、unused_mut 3、private_interfaces 2、unused_doc_comments 1 |
| 同上（03:05 旧快照，仅留档） | 49 条（当时还含 8 个 debug 静态量；owner 已恢复其使用点，见 §3） |
| `cargo test --features l13a --lib --no-run --message-format=json`（03:13 完成，4m29s） | exit 0；L13a 48 条（这是**修复前**快照：含 R1 的 duplicate_macro_attributes/dead_code 等；之后 owner 又改了 prelude/elaboration/parser/observe，未再重编 test target） |
| `cargo rustc --features l13a,l12-twin --lib --message-format=json -- --force-warn dead_code …`（02:47 快照） | exit 0；L13a **225** 条，其中 dead_code **183**（几乎全部来自 `bump_spine_iter`） |

> 说明：`--force-warn` 让 lint 绕过源码 allow，所以数量比正常 build 大；它把被 `allow(dead_code)` 掩盖的项显出来。cfg(test) 构建未开 `force-warn`，带 `#[allow(dead_code)]` 的 `lookup_function_by_cases` 只在非 test 强制构建出现。

代码规模（Python 计所有行，含空行）：参考实现 23 个 `.rs` 共 24,719 行（其中 `tests.rs` + `lsp_tests.rs` 4,803 行；现在 `tests.rs` 137 个 `#[test]`、`lsp_tests.rs` 17 个）；`bump_spine_iter` 17 个 `.rs` 共 10,014 行、426,890 字节。孪生约占 L13a 非测试源码的 1/3。

## 2. 摘要表

| ID | 状态/等级 | 项目 | 证据 | 建议 | 风险 | 预估收益 |
|---|---|---|---|---|---|---|
| R1 | ✅ 已修复（审计中） | `prelude.rs` 测试属性错位 | 发现时 `:917` + `:924` 两个 `#[test]` 都落在 `prelude_core_full_proof_file`，`:958` 的 `prelude_core_full_loads_and_runs_user_program` 无 `#[test]`；03:13 test 构建报 duplicate_macro_attributes（:924）+ dead_code（:958）。**现 911/945–946 已一对一份** | 无（仅建议 final gate 跑 `-- --list` 确认两条在列） | — | 恢复 1 条被静默漏跑的全量 prelude 回归 |
| R2 | ✅ 已修复（审计中） | 4 个被 `let _` 吃掉的中间结果 / 注释矛盾 | 发现时：`unification.rs:916` `let _ = self.unify` 与注释要求报错矛盾；`parser/ops.rs:563` 丢弃块内 let 类型；`observe.rs:94–106` 建 `names` 后 `let _ = names`；`elaboration.rs:741–755` 丢弃 `ty_tm2`。**现在分别改成 `if ...is_err() { return Err }`、`Item::Let(_,ty,_)`+`Raw::Let`、删 names 并写注释、只做 `shift_down_tm` 校验** | 无；由 core-correctness 复核（已落） | — | 去掉潜在健全性/显示 bug |
| D1 | 低风险·待办 | L12 时代 benchmark 助手整块遗留 | `mod.rs:3343–3534`：`DEMO_SRC`（:3346）、`bench_check`（:3429）、`tm_size_ref`（:3442）、`bench_check_nf`（:3496）、`bench_check_nf_observe`（:3502）、`bench_check_nf_impl`（:3509）。03:21 强制构建这 6 项仍全报 dead；`L13a_hybrid::bench*` 全仓 0 引用；`src/bin/l13a.rs:87–90` 只用 run/prelude 入口，Cargo.toml 无 l13abench | 删 `:3428–3534` 五个 helper + `tm_size_ref`（约 107 行）；`DEMO_SRC` 移入 `tests.rs`（仅 `test_demo` 用：`tests.rs:1727/1731`）或标为 test fixture | 低 | 主文件少约 190 行（helper 107 + DEMO 81）；消掉 6 条 dead_code |
| D2 | 低风险·待办 | 其余参考实现死代码 | 03:21 dead_code：`fuel_exhausted`（`mod.rs:1481`）、`lookup_function_by_cases`（`mod.rs:3704`，有 `#[allow(dead_code)]`）、`debug_owned_tokens_to_string`（`parser/mod.rs:172`）、`OwnedTokenSlice`（`parser/macros.rs:23`）、`RepetitionOp`（`:259`）、`Walk::matched`（`pattern_match.rs:121`）、`Synth::{synth_hinted,synth_goal}`（`typeclass.rs:276/299`）；test-only：`parser/ops.rs:652 var`、`Subst::lookup`、`parser::parser`、`Synth::synth`、`DEMO_SRC` | 逐项删（详表 §4.2）；test-only 的用 `#[cfg(test)]` 或改测试调用，不要直接删坏测试 | 低 | 约再少 120–160 行；dead_code 15 → 0（仅留获准的公开 API） |
| W1 | 低风险·待办 | 41 条非 test 强制警告清理 | 未用 import 5、unused_mut 3、unused_parens 4、unused_variables 11、private_interfaces 2、unused_doc_comments 1；逐行 §4.3 | 按 §4.3 逐条改；`g_headck` 必须重命名保留 guard；`bundle_body` 先查语义 | 极低（除 `bundle_body` 需看） | 41 → 0；`g_headck` 保留 HEADCK 计时 |
| T1 | 决策级（大） | `L13a` 孪生整体未接线 | 17 文件 10,014 行；`mod.rs:194–196` 仅 `#[cfg(feature="l12-twin")]`；全仓 `L13a_hybrid::bump_spine_iter` 只在 docs；L13a 内 `Tycker|run_fast|SourceDecl|Machine` 57 次命中全在 bump 目录；`tests.rs`/`lsp_tests.rs` 无 l12-twin 测试；强制构建 183 dead_code；文件头仍写 `src/L12_canonical/mod.rs` / `l12_fast_parity`（`bump_spine_iter.rs:3–10,101`） | 若无人使用：删目录 + 声明；若保留：独立 `l13a-twin` feature + 更新头部 + 至少 1 条真调 `Tycker::run_fast` 的 parity 冒烟测试 + README 降级措辞 | 删面大但编译器可证无引用；可能丢未来 oracle | -10,014 行 / 17 文件；不再被 `l12-twin` 顺带编译；183 dead_code 归零 |
| R3 | 需审慎·待办 | 参考实现近重复的声明驱动循环 | `mod.rs`：`run` 3207–3231 vs `run_surface_impl` 3301–3340；`check_with_surface` 3259–3298 vs `prelude::check_with_list_surface` 382–427；prelude `run_with_list` 168–193 vs `run_with_list_surface` 340–378；`issue_cursor` 初始化在 prelude 179–185 / 353–359 重复；println/drain 四份 | 抽 `drive_decls_continue` / `current_issue_cursor` 等私有 helper；先保证输出/诊断顺序测试不变；perf-memory 已抽出 `finish_decl_output`（`prelude.rs:129–162`），在这一版上继续 | 中（错误路径与 LSP 结果敏感；并发编辑中） | 约 50–100 行重复可减；以后只改一处 |
| D3 | 低风险·待办（文档） | 源码头部注释与 README 残留漂移 | `mod.rs:10–18` 仍称本层有 `Tm::Call`/`Val::Call`（实际 :2753 注明 2026-12-08 已移除）；`prelude.rs:1`、`observe.rs:1`、`surface.rs:1`、`typeclass.rs:1`、`bump_spine_iter/typeclass.rs:3` 以 L12 自述；`prelude.rs:211–214` 称 HDL「尚未回移植」；README `:33` 写 lsp_tests 14 条（实际 **17**）、`:84–85` 的孪生命令不验证 parity | 按 §8 清单改模块头、README 数字和孪生措辞 | 低 | 无行为变化；读者不再被旧层名/已删变体误导 |
| L1 | 低风险·卫生（lead） | lib.rs 对 L13a 的全局 dead_code allow 掩盖信号 | `src/lib.rs:78` `#[cfg_attr(not(test), allow(dead_code))] pub mod L13a_hybrid`；普通 check 0 warning，强制检查 41 条（其中 15 dead_code） | 去掉 L13a 的这层 allow（保留 `#[allow(non_snake_case)]`）；对确属外部 API 的项逐个 allow；保留 L13 的 allow 不动 | 低（会冒出一批警告，正好清理） | 让 `cargo check` 持续抓新死代码 |
| O1 | 可选·待办 | 无仓内调用者的公开 API 与 probe no-op | `prelude::load_core`（`prelude.rs:43`）0 调用、`prelude::check_with_full_prelude_surface`（`:452`）0 调用、`surface::LspSurface::hover_text_at`（`surface.rs:54`）L13a 内 0 调用；`prelude.rs:611/750/753` 的 `let _ = &mut files;` / `only_k` / `last_start` 是 no-op | 公开 API 若为外部保留就写清；否则删；probe no-op 直接删 | 低 | 小；减少假 API 与噪声 |

## 3. 已修复（审计中发现、owner 已实改）

这里记录「发现时的证据」与「现在的状态」，避免后续 review 重复检查。行号为 03:17–03:22 复核值。

1. **prelude 测试属性错位（R1）**：发现时 `prelude.rs:917` 的 `#[test]` 后跟 proof-file doc，`:924` 又 `#[test]`，`:958` 的 `prelude_core_full_loads_and_runs_user_program` 没有 `#[test]`；03:13 test 构建报 `duplicate_macro_attributes ...:924` 与 `dead_code ...:958`。当前 `prelude.rs:905–944` 是 proof 文件测试（`:911` `#[test]`、`:912` fn），`:945–953` 是 loads_and_runs 测试（`:945` `#[test]`、`:946` fn），旧的「待完成/卡在 string.typort」doc 已删。**动作：final gate 跑 `cargo test --features l13a --lib L13a_hybrid::prelude -- --list` 确认两条都在**。
2. **`unification.rs` 忽略 `unify` 结果（R2）**：发现时 `:916` `let _ = self.unify(..., typ, x.clone(), None);`，紧邻注释 :908–914 说「unify 失败…必须报错」。当前 `:916–930`：`if self.unify(...).is_err() { ... trait_error.replace(...); return Err(UnifyError); }`，失败会给出 `selected instance does not match the goal type ...`。注：`src/L12_canonical/unification.rs:817` 仍是同款 `let _`，属 backport owner 的范围，未在本次 L13a 改动中处理。
3. **`parser/ops.rs` 丢弃块内 let 类型（R2）**：发现时 `:563` `let _ = ty;`，`Item::Let(Raw, Raw)` 只有名字和值。当前 `:565` 是 `items.push(Item::Let(Raw::Var(name), ty, v));`，`:605–625` 的 `Raw::Let` 构造带注解槽；`:849` 起还有「块内 `let x : T = v` 的类型注解必须进入 `Raw::Let`」回归注释/测试。
4. **`observe.rs` 的 binder `names` 白算（R2）**：发现时 `:94–105` 维护 `names = names.prepend(...)` 然后 `let _ = names;`。当前已删除 names 构造；`:103–104` 写明「pretty 的 Pi 臂会按每层 binder 的 name_span 自行 fresh + prepend」，`:105` 直接 `pretty_tm(0, cxt.names(), &tm)`。
5. **`elaboration.rs` 的 `ty_tm2` 丢弃（R2）**：发现时算完 `ty_tm2` 后 `let _ = ty_tm2;` 并存入未下移的 `solved`。当前 `:743–747` 说明这里只要可表示性判定（存的是层级无关 `Val`/`QEntry::Type`，使用处再 quote），`:748–753` 改为 `if super::shift_down_tm(deep, amount, 0).is_none() { return Err(...) }`，不再构造无用变量。
6. **`elaboration.rs` 的 `v_tm` 丢弃（R2 次要）**：当前 `:724–729` 写成 `// 字段值在这里只做校验并解出它的类型…`、`let v_checked = self.check(...); …; v_checked?;`，不再出现 `let _ = v_tm;`。
7. **8 个「dead debug 静态量」已不是 dead**：03:05 时 perf-memory 清理打印后曾只剩定义；03:14 之后源码又恢复了使用点：`NS_DBG_ON`（`elaboration.rs:144/1815/1831`）、`TW_DBG_ON`（`:2327`）、`DERIVE_DBG_ON`（`parser/mod.rs:561`）、`DECL_MACRO_DBG_ON`（`:2208`）、`DUMP_DECL_MACROS_DIR`（`:2249`）、`FRAG_DBG_ON`（`parser/macros.rs:102`）、`FRAG_OK_ON`（`:147`）、`LVL_DBG_ON`（`prelude.rs:84`）。03:21 强制构建已不再报它们。**无动作**。

遗留的微小项：`elaboration.rs:901` `let _ = self.force(cxt.decl(), v);` 仍存在（`create` 的早期验证路径）；如果 force 只为触发延迟告警，补一句注释说明；否则能否去掉请 owner 判。

## 4. 仍待办：低风险可立即删 / 简化

### 4.1 D1：删除 L12 时代 benchmark 助手块（mod.rs）

证据（03:21 仍未变）：
- 强制构建 dead_code：`bench_check`（`mod.rs:3429`）、`tm_size_ref`（`:3442`）、`bench_check_nf`（`:3496`）、`bench_check_nf_observe`（`:3502`）、`bench_check_nf_impl`（`:3509`）；`DEMO_SRC`（`:3346`）只在 `tests.rs` 被 `test_demo` 引用（`tests.rs:1727/1731`），生产构建也报 dead。
- 全仓 `L13a_hybrid::bench` / `L13a_hybrid::DEMO` 命中 0；`src/bin/l13a.rs` 只调用 `L13a_hybrid::prelude::run_with_core_prelude`、`run_with_full_prelude`、`L13a_hybrid::run`（`src/bin/l13a.rs:87–90`）。Cargo.toml 没有 l13abench/l13a bench target。

修改方法：
- 删 `mod.rs:3428–3534` 的五个 helper 与 doc（约 107 行）；
- 把 `mod.rs:3343–3426` 的 `DEMO_SRC` 移到 `tests.rs` 的 tests module 内（`tests.rs:1723` 的 `test_demo` 只用它），同步 tests.rs 的 `use`；主文件再少约 81 行。若保留在原处，至少注释为「仅 test fixture」，但它仍会在非 test 构建报 dead；
- 若未来确实需要 L13a 基准，先加 Cargo bin 与真实调用点，再拷回这些函数；现在保留只会让审查者以为它们被用。

### 4.2 D2：其余参考实现死代码（逐项）

| 项 | 位置（03:21） | 证据 | 建议 |
|---|---|---|---|
| `fuel_exhausted` | `mod.rs:1479–1483` | 全 L13a 仅定义；消费路径已改为 `UnifyKind::Fuel`（`pattern_match.rs:433–441` 等）；旧注释所说的「特化方程失败时区分」不是它的调用方式 | 删方法 + 旧注释（约 5 行）。不要与 twin 的 `Machine::fuel_exhausted`（`bump_spine_iter/compiler.rs:399`）混淆 |
| `lookup_function_by_cases` | `mod.rs:3702–3722` | 私有函数，带 `#[allow(dead_code)]`；全 L13a 无调用；L12/L13b 也只有同名定义；注释自述「旧 L12 的 Call 显示外衣辅助…仅保留 API」但 `fn` 非 `pub`；Call 节点已在 `mod.rs:2753` 注明整章移除 | 删函数及 `#[allow(dead_code)]`（约 21 行） |
| `debug_owned_tokens_to_string` | `parser/mod.rs:172–174` | 仅定义；内部 `owned_tokens_to_string` 仍被其他路径使用，不要连坐 | 删这 3 行 wrapper |
| `OwnedTokenSlice` | `parser/macros.rs:23` | 全 L13a 无引用 | 删别名 |
| `RepetitionOp` | `parser/macros.rs:259–264` | 仅在 `MacroMatcher`/`MacroTranscriber` 的注释代码（`:31–37`、`:285–290` 附近）出现；实际重复由 `Many0`/`Many1`/`Optional` 承担 | 删 enum；设计史写进普通注释 |
| `Walk::matched` | `pattern_match.rs:121–127` | 只有定义；L13a 无调用（`.matched(` 只在 `bump_spine_iter/compiler.rs:611` 它自己的 Walk 上） | 删方法 |
| `Synth::synth_hinted`、`Synth::synth_goal` | `typeclass.rs:276–281`、`:299–304` | 无调用者；只做 `SynthOutcome → Option` 的丢档包装，而调用方需要保留失败原因 | 删两个 wrapper；保留 `*_outcome`；`synth`（`:549–554`）仍被 `tests.rs:4206` 与 twin `machine.rs:1667/1823` 用，若删 twin 后只剩测试，再标 `#[cfg(test)]` |
| test-only `var` | `parser/ops.rs:652–654`（`expr_grammar_tests` 内） | 03:13 cfg(test) 构建报 dead_code；该 test module 内无调用 | 删这个未用 test helper |
| 仅测试使用的 `Subst::lookup` | `mod.rs:528–531` | `tests.rs:1857/1859/1863/1865/1870/1881/1891/1894/1903` 共 9 处调用；生产只用 `lookup_hit` | 可保留并 doc 标「测试/模型 API」，或 `#[cfg(test)]` 并把断言改用 `lookup_hit(x).unwrap_or_else(...)`；不要误删导致测试失败 |
| 仅测试使用的 `parser::parser` | `parser/mod.rs:388–394` | 生产走 `parser_with_span`/`parser_with_macros*`；唯一调用 `tests.rs:3473`；它还是 `parser_with_span` doc（`:396–400`）的链接目标 | 推荐保留为带 doc 的 convenience API，或 `#[cfg(test)]` 并让测试改 `parser_with_span`；若删需同步 doc 链接 |
| 仅测试使用的 `Synth::synth` | `typeclass.rs:549–554` | 生产只用 `*_outcome`；`tests.rs:4206` 与 twin machine 用到 | 若删 twin 且不保留 Option 包装，改测试走 `synth_outcome`；否则保留并注明仅 test/twin 用 |

### 4.3 W1：03:21 非 test 强制构建的 41 条警告逐条修法

（由 `cargo rustc --features l13a --lib -- --force-warn dead_code --force-warn unused_variables --force-warn unused_imports --force-warn unused_mut --force-warn unused_parens` 等价集合得到；unused_parens 正常默认就报。）

| 类别 | 位置 | 修改 |
|---|---|---|
| unused_doc_comments | `mod.rs:114`（`thread_local!` 的 `CHILD` 前用 `///`） | 改成普通 `//` 注释（doc 不能挂在 macro invocation 上） |
| unused_imports | `mod.rs:173` `Assertion`；`elaboration.rs:10` `PatternDetail`；`parser/derive.rs:6` `ToSpan`；`raw_pretty.rs:8` `Decl`；`unification.rs:24` `Span` | 从各自 `use` 列表删对应名字（tests 已有自己的 `Assertion` import，见 `tests.rs:4172`） |
| unused_parens | `parser/mod.rs:1564`、`:1643`、`:1689`、`:1722`（`many0_sep((kw(...)...))`） | 去掉最外层多余括号 |
| unused_mut | `elaboration.rs:1692` `let (_, _, mut c)`；`unification.rs:1026` `let mut go =`；`comb_cycles.rs:44` `let mut intern =` | 删 `mut` |
| unused_variables | `parser/derive.rs:600` `bundle_body`；`:1217` `enum_name`；`parser/macros.rs:67` `x`；`:217` `t`；`parser/mod.rs:2293` `state`；`pattern_match.rs:187` `ph_on`；`:247` `g_headck`；`typeclass.rs:486` `t1,t2`；`mod.rs:3103/3111` `nm2` | 见下 |
| private_interfaces | `unification.rs:1173` `pub fn unify` 暴露私有 `SpecSolve<'_>` / `UnifyError` | 收窄为 `pub(crate) fn unify`（`SpecSolve` 已 `pub(crate)`；模块本身私有 `mod unification`，不影响外部；tests 走 crate 内可见） |

不能机械加下划线的地方：
- `pattern_match.rs:187` `ph_on` 只读取 `phases::on()`，无 Drop 副作用 → 删这一行。
- `pattern_match.rs:247` `g_headck` 是 RAII 计时 guard，**不能删**；改名 `_g_headck`（或 `let _g_headck = ...`）保留到作用域末尾的 Drop。它包住 `subst_cxt`、重锚与 `body` 检查（`:247–268`）；删掉会让 `HEADCK_NS` 计时归零。
- `parser/derive.rs:600` `bundle_body = build_bundle_body(fields)` 的结果未用：先确认这是遗漏使用（生成方法体）还是刻意只做校验；若确实不用，删计算或改校验调用，**不要**只改 `_bundle_body` 掩盖。
- `parser/derive.rs:1217` `enum_name`：确认函数体不需要后改 `_enum_name` 或从签名删；`parser/macros.rs:67/217` 的闭包参数用 `_`；`parser/mod.rs:2293` `state` 改 `_state`；`typeclass.rs:486` zip 解构里 `t1/t2` 用 `_`；`mod.rs:3103/3111` `nm2` 改 `_`。

### 4.4 可顺手清掉的 `let _` no-op（O1）
- `prelude.rs:611` `let _ = &mut files;` 是纯 no-op，删；
- `prelude.rs:750` `let _ = only_k;` 与 `:753` `let _ = last_start;` 在 `probe_hdl_types_prefix`（ignored 探针）里构造后即丢，删掉变量构造与 `let _`（若隔离实验已废弃，整段一起删）；
- `prelude.rs:190` 的 `let _ = finish_decl_output(...)` 不是 dead（调用会写 `out`），保留即可。

## 5. 警告治理机制（L1）与公开 API 候选（O1）

`src/lib.rs:78` 对 `pub mod L13a_hybrid;` 有 `#[cfg_attr(not(test), allow(dead_code))]`。它原本给 L02–L12 参考层压 ~1800 条 dead_code 用，但 L13a 已默认编译且是 LSP 可选引擎（`Engine::L13a`，`src/lib.rs:305–312`），这层 allow 把上面所有信号藏了。建议（lead 的写范围）：
1. 去掉 `src/lib.rs:78` 这行的 allow（保留 `#[allow(non_snake_case)]`）；
2. 跑 `cargo check --features l13a --lib`，按 §4 清掉真正的死项；
3. 对确属对外公开、仓内无调用的 API 逐个加 `#[allow(dead_code)]` 并写为什么保留（或直接删），不要恢复模块级 allow。

**公开 API 无仓内调用者候选**（`pub` 不触发 dead_code，需产品判断）：`prelude::load_core`（`prelude.rs:43`）0 次、`prelude::check_with_full_prelude_surface`（`:452`）0 次；`surface::LspSurface::hover_text_at`（`surface.rs:54`）在 L13a 0 次（L06–L11 各自实现有调用）。若保留：README/doc 标为外部 API；若无外部消费者：删。

## 6. 近重复 / 可合并的参考实现驱动（R3，需审慎）

perf-memory 本轮已把 `run_with_list` 与 `run_with_list_surface` 的 println/告警尾部抽成 `finish_decl_output`（`prelude.rs:129–162`），所以这一项比审计开始时小。剩余：
- `run`（`mod.rs:3207–3231`）与 `run_surface_impl`（`:3301–3340`）：同一条 parse→逐 decl `infer_owned`→println 路径；差别是 collect/surface、println_span 记录、调试打印。可抽 `drive_decls` 或让 `run` 走 `run_surface_impl(_, _, false, Default)`（先确认性能/输出不变）；
- `check_with_surface`（`mod.rs:3259–3298`）与 `prelude::check_with_list_surface`（`prelude.rs:382–427`）：都是 clone cxt/decl 继续型循环、`note_failed_decl`、`first_err`、`println_span`、`drain_check_issues`，约 35 行同构；可抽 `drive_decls_continue(...)`；
- `issue_cursor` 初始化块在 `prelude.rs:179–185` 与 `:353–359` 重复（`:304–309` 也算 issue 长度）→ 抽 `current_issue_cursor(&infer)`；
- `push_println_span` + `drain_check_issues` 的成对记账在 `mod.rs:3285/3295`、`:3334/3337` 与 `prelude.rs:372/375`、`:412/422` 共 4 份；放进未来 helper 内。
- `load_for_surface`（`prelude.rs:321–336`）与 `load_prelude_state`（`:277–296`）都做「lsp_collect + query + 清观察表」，但缓存/println 处理不同；不急着合。

风险/顺序：这些路径承载 LSP 诊断、失败 decl、`println_spans` 顺序的既有测试；并发编辑期间不要动。等 correctness/perf 稳定、测试全绿后每次只抽一个 helper 并对照现有 `run_with_surface_*`/`check_with_surface`/prelude surface 测试。预计净减 50–100 行。

不列为合并项：参考实现与 `bump_spine_iter` 的双份实现属于 §7 的架构决策，不是普通重构；`comb_cycles.rs` 从 L13 `cxt.rs` 原样移植也是章节独立性约定（若共用需要 L13 暴露 API）。

## 7. 决策级：整个 `L13a_hybrid::bump_spine_iter` 未接线

**事实**：
- `src/L13a_hybrid/mod.rs:194–196`：`#[cfg(feature = "l12-twin")] pub(crate) mod bump_spine_iter;`；Cargo.toml 的 `twins` umbrella 包含 `l12-twin`（`Cargo.toml:247–252`），所以跑 L06–L12 的 twins 测试会顺带把 L13a 孪生编进来，但没有任何 L13a 代码/测试调用它。
- 目录：`bump_spine_iter.rs` + `bump_spine_iter/` 下 16 个 `.rs`，合计 **17 文件 / 10,014 行 / 426,890 字节**；函数名 176 个，与参考实现同名 67 个（同名只是线索，双份实现并非逐字拷贝）。
- 全仓搜 `L13a_hybrid::bump_spine_iter` 只有 docs 命中；L13a 内 `Tycker` / `run_fast` / `SourceDecl` / `Machine` 57 次命中全部在 `bump_spine_iter/` 内；`src/L13a_hybrid/tests.rs`、`lsp_tests.rs` 没有 `l12-twin` / `twins` 引用；`src/bin/l13a.rs` 只用参考实现入口。
- 02:47 强制构建：`cargo rustc --features l13a,l12-twin --lib -- --force-warn dead_code …` exit 0，但 L13a 225 条警告中 183 条 dead_code，几乎全来自它（`Machine`/`Tycker`/`eval_iter`/`unify_iter`/全部 `v_*` 访问器到 `bench_src`）。
- 文件头 `bump_spine_iter.rs:3–10, 100–101` 仍写 `mod bump_spine_iter` 在 `src/L12_canonical/mod.rs`、复核 `l12_fast_parity`、外部路径 `L12_canonical::bump_spine_iter::XXX`；`bump_spine_iter/typeclass.rs:3` 同样自述 L12。
- 03:01 core-correctness 改过 `bump_spine_iter/subst.rs`（`occurs_transitive` 同步），说明有人在维护；但维护 ≠ 被测试。当前没有任何机制证明它与参考版等价。

**建议（需 lead 定夺）**：
- **A（省最多，若没有 parity 计划）**：删 `bump_spine_iter.rs` 与目录、`mod.rs:194–196`；Cargo.toml 不用动（`l12-twin` 仍属 L12）。同步删 README §1 表格该行、§4 孪生命令、§5 孪生边界条目。全仓无引用，编译器可立即验证。
- **B（若保留）**：不要继续搭 `l12-twin` 便车（会让「L12 孪生通过」被误读为 L13a parity）。给独立 feature `l13a-twin`；更新头部为实际现状（来源、未接线、未 parity）；至少加一条真正调用 `Tycker::run_fast` 对 `DEMO_SRC`/core 样例的参考↔孪生测试，并在 README 降级措辞；在加测试前不要写「同语义的极致性能孪生」。

**不做的风险**：继续保留 10k 行无法执行的第二实现，每个 L13a 语义修复是否要同步只能靠人记，`l12-twin` 构建时间继续付。**删的风险**：未来若要做 L13a 性能版需从 L12/L13 twin 再借；但当前版本移除了 Call、改了 L13 表面/prelude，本来就不能直接当 oracle。

## 8. 文档漂移与 README 重写建议

### 8.1 已解决：README 开头不再是 L12
审计开始（约 02:40）读到的 `src/L13a_hybrid/README.md` 是 118 行旧 L12 文案（首行 `# L12：canonical 层…`，§2 还在讲已移除的 Call 节点）。02:43 被 lead 重写、02:58 再更新为当前版本。**旧闻不必再修**；当前结构已可用：模块地图 / 正确性机制 / 表面与 prelude / 测试与验证 / 已知边界 / 相关文档。

### 8.2 当前 README 仍需改的点（03:22 快照）
1. `README.md:33`：`LSP 观察面回归（14 条）` → 实际 `lsp_tests.rs` 有 **17** 个 `#[test]`（`tests.rs` 现在 **137** 个）。改数字或删数字避免再漂移。
2. `README.md:84–85`：`cargo check --features l13a,l12-twin --lib --bin l13a  # 孪生编译` 能编译但只说明编译通过；`cargo test --features twins,l13a --lib  # 孪生全量` **不会测试** L13a 的 `bump_spine_iter`（无调用点）。建议只留 check 并注明「仅编译，不验证 parity」，删/降级 test 行；若按 §7-B 补测试再写准确命令。
3. `README.md:81` 的 1489 passed / 19 ignored 标了「本轮前基线」；合并完后请用最终 `cargo test --features l13a --lib` 实数刷新（我没跑完整套，不提供新数字）。
4. `README.md:5、32、104–105` 把 `bump_spine_iter` 当现有孪生资产描述；若按 §7-A 删要同步删；若保留，加「未接线/只有编译门禁」并链接本报告 §7。
5. 模块地图与源码一致（`Infer` 在 `mod.rs:910`，`cxt.rs` 写 `Cxt`/decl 表/builtin 注册，`hdl 19 文件` 已在 02:58 改正）。
6. 引用检查：README 里 `docs/l13a-perf-round3-2026-12-17.md`、`docs/l07-l12-backport-2026-12-17.md` 在本快照时尚未出现，合并前确认文件存在或移除链接。

### 8.3 建议的 README 结构/文案（只建议，未改 README）
当前骨架保留即可；若重排：
- **开头（3–5 行）**：本层是什么（L12 内核 + L13 表面/prelude 的单一实现，已作为 `Engine::L13a` 接入）、默认与开关、`src/L13b_hybrid` 角色；
- **§1 模块地图**：维持表格；`bump_spine_iter` 行按 §7 删除或标「实验/未接线」；测试条数写当前值（137 / 17）或省略；
- **§2 正确性机制**：只写当前不变量、每条给源码符号与一行「为什么」；occurs 三档（Found/NotFound/Exhausted）与 `mod.rs:584–601` 一致；
- **§3 表面/prelude**：core 15 → hdl 19 → show；derive/ops/HDL/LSP 各一句；不要写「未回移植」；
- **§4 验证**：三层清楚列出：① `cargo test --features l13a --lib` 实数；② `cargo check --features l13a --lib` 应 0 warning（§4 清完 + §5 allow 去掉后）；③ `probe_all_examples_full_prelude -- --ignored` 的 32/32 与报告链接。孪生单列「未验证/仅编译」，不要混进通过证据；
- **§5 已知边界**：namespace 不支持、无 canonical、预算分档、孪生未验证、LSP 未接线项；每条写「会怎样/为什么现在不修」更符合 AGENTS 的诚实清单模板；
- **§6 相关文档**：本轮四份（correctness / perf-round3 / simplicity / backport）都链接。

### 8.4 源码里的过时注释（低风险，D3）
| 位置 | 现状 | 建议 |
|---|---|---|
| `mod.rs:10–18` | 仍自称「L12：canonical 层…Tm::Call/Val::Call 内联节点」，并指向旧 README §3 | 重写为 L13a 当前概述：单一实现、L13 表面/prelude、LSP 可选引擎；链接新 README 章节；删 Call 的现时表述（保留 `:2753` 的移除历史注） |
| `prelude.rs:1–5` | 「L12 自带的 core prelude 装载器…喂给 L12 自己的 parser/elaborator」 | 改为「L13a 的 prelude 装载器（core ⇒ hdl ⇒ show；core 15 / hdl 19）；宏表跨文件累积」 |
| `observe.rs:1`、`surface.rs:1`、`typeclass.rs:1` | 自述 L12 参考版/平移来源 | 加「L13a 继承自 L12；以下描述当前实现」或直接改成 L13a；历史留在文档 |
| `prelude.rs:211–214` | 「现网 `run_with_core_prelude` 仍只装 core——HDL 侧…尚未回移植」 | 已过时：`PRELUDE_HDL` 已 19 文件、`run_with_full_prelude`/`load_prelude_state(true)` 都在用；改成现状 |
| `bump_spine_iter.rs:1–10,72–101` | 写死 L12_canonical 模块路径、l12_fast_parity、`L12_canonical::bump_spine_iter` | 若保留按 §7-B 重写；若删自然消失 |
| `mod.rs:30–32`、`:3202–3205` | env 名仍叫 `L12_LOOP` / `L12_DEBUG`（L13a 其它新开关叫 `L13A_*`） | 可选：新增 `L13A_LOOP`/`L13A_DEBUG` 并保留旧名 fallback，或至少 README 写清沿用 L12 名；`docs/L13a-status-2026-12-15.md:62,75` 记录了 `L12_LOOP`，不要直接无提示改名 |
| `parser/macros.rs:152,306,326,365` | 4 个 `//TODO`（错误文案、更多 builtin、截断换行） | 真问题就修，不修就转 issue/写入已知边界（低优先） |

## 9. 建议后续顺序

1. **先做一次 final snapshot 复核**：等 correctness/perf/hdl/backport 本轮落定，重跑 §1 的普通 check 与强制构建，确认 R1/R2 已修项没有回退（尤其 prelude 两条测试 `-- --list`）。
2. **D1 + D2 死代码清理**（低风险）：先删 benchmark 整块并迁 `DEMO_SRC`，再逐项删 §4.2；每步跑 `cargo rustc ... -- --force-warn dead_code` 验证列表缩短、`cargo test --features l13a --lib --no-run` 仍过。
3. **W1 警告清理（41 条）**：先处理 import/mut/括号/doc/private_interfaces，再处理变量；`g_headck` 只改名不删；`bundle_body` 先看语义；中间可顺手做 O1 的 no-op 删除。
4. **lead 决定 §7 孪生去留**（A 删 / B 独立 feature + parity 测试 + 文档降级）；在此之前不要让「twins 通过」进入 README 的验证证据。
5. **L1**：去掉 `src/lib.rs:78` 的 L13a allow，确认 `cargo check --features l13a --lib` 只剩真实警告后固化到提交门禁。
6. **R3 近重复抽取最后做**：测试稳定、owner 同意后，每次只抽一个驱动并对照现有 `run_with_surface_*` / `check_with_surface` / prelude surface 测试的输出与 span 顺序。
7. **D3/§8 文档收尾**：模块头 + README 数字/孪生措辞；最后用真实测试数刷新 README §4。

## 10. 本审计未覆盖 / 遗留风险

- 没有修改或审阅 `L13b_hybrid`（冻结备份）及 `src/lib.rs`（除 `Engine::L13a` 接线处作为上下文）。
- 没有跑完整 `cargo test --features l13a --lib`，不声称测试通过数；`--no-run` 只证明当时工作树可编译并给出警告清单。R1/R2 的修复是并发 owner 所做，我仅在 03:17–03:22 通过读源码/警告复核了代码状态，最终测试绿不绿请以 owner 的运行为准。
- 03:21 的 41 条是**非 test 强制构建**；03:13 的 cfg(test) 48 条是修复前快照，未再重编。`parser/ops.rs:652 var` 只在 cfg(test) 报，已据 03:13 构建列出；若 final test 构建有差异，以新输出为准。
- 行号是 03:15–03:22 快照；并发编辑仍在进行，落地前以符号名定位并重跑 §1 命令。
