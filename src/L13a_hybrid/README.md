# L13a_hybrid：L12 编译器核心 + L13 表面 / prelude（LSP 默认引擎）

本目录是 Typort 的**当前主力参考实现**：编译器内核直接来自 L12_canonical 的重建链
（`Rc<Val>` 值表示、σ 显式替换、逐臂依赖模式匹配、Type N 宇宙、Val 级 trait 求解、
macro_rules、可变全局 / IO builtin、`bump_spine_iter` 孪生），表面与 prelude 来自
L13_namespace（`module` / `derive` 展开、运算符与字面量脱糖、core + HDL + show 全量
prelude 装载、HDL 组合环检测、LSP 观察面）。2026-12-13 把旧「L13 parser + L12 编译器 +
bridge 混成」的 L13a 原样备份为 `src/L13b_hybrid`（feature `l13b`，冻结），本层改为
**单一实现**，不再走 bridge。

`L13a_hybrid` 随 lib 默认编译，并作为 `Engine::L13a` 接入 `src/lib.rs`；自 2026-12-18
起它是 **LSP 默认引擎**（未设 `TYPORT_LSP_ENGINE` 时 `Engine::lsp_default()` 选它，
VS Code 扩展两个宿主的默认也是它）。`TYPORT_LSP_ENGINE=reference|twin` 或扩展设置
`typort-hdl.cli-server.engine` 仍可显式切回。
feature `l13a` 只保留为 `cargo build --features l13a --bin l13a` 判定矩阵入口的开关。

## 1. 模块地图

| 文件 | 作用 |
|---|---|
| `mod.rs` | `Infer`、值/项表示（`Val` / `Tm`）、`eval`、`force`/`frcs`、`quote`、`Subst`（σ）与 occurs 检查 |
| `elaboration.rs` | 双向类型检查（`check` / `infer_expr`）、`Raw` → `Tm`、class/create 精化、trait 派发入口 |
| `unification.rs` | 转换检查与元变量求解（invert / prune / rename / solve / intersect）、模式特化 `SpecSolve`、`MATCH_CMP_BUDGET` |
| `termination.rs` | 终止性检查：模式节点/父链 + 构造子重建锚点 + 调用矩阵 SCT 闭包 |
| `pattern_match.rs` | 依赖模式匹配编译：特化方程 + 覆盖性 / 可达性检查 |
| `typeclass.rs` | 表驱动 Prolog 求解器 `Synth`（Val 级断言 / 实例，out 位提示与根目标候选过滤） |
| `cxt.rs` | 检查上下文 `Cxt`、decl 表（`DeclEntry` / `Decls`）、builtin 注册 |
| `canonical.rs` | canonical iddfs/search（quickfix 候选枚举；L13 `canonical.rs` 适配 σ 值表示） |
| `struct_eq.rs` | 卡住 `Match` 的结构相等快路径（有界、不 force） |
| `pretty.rs` / `raw_pretty.rs` | 值/项 pretty；源码注解类型回写（中缀算符、Nat 十进制显示） |
| `surface.rs` / `observe.rs` | owned LSP 观察快照（hover / completion / inlay）与公开查询 API |
| `shape.rs` | 无注解 def 的显示保真（match 形状回认 decl 名） |
| `comb_cycles.rs` | HDL 组合环检测（Tarjan SCC，HDL030/031，从 L13 cxt.rs 原样移植） |
| `parser/` | lexer / 语法 / macro_rules 引擎 / `#[derive(Bundle,HdlEnum,Show)]` 与 `IMasterSlave` 展开 / 运算符与数字脱糖（`ops.rs`） |
| `prelude.rs` | core ⇒ hdl ⇒ show 的 prelude 文件清单与装载器；声明期模块自检；观察面 prelude 入口；示例矩阵探针 |
| `bump_spine_iter/` + `bump_spine_iter.rs` | 同语义的极致性能孪生（`l12-twin` 门控，默认不编译） |
| `tests.rs` / `lsp_tests.rs` / `termination_tests.rs` | 主回归套件 / LSP 观察面回归（21 条）/ 终止性检查回归（15 条） |

## 2. 正确性机制（摘要）

- **σ 显式替换**：模式精化写成 `Val::VSub(Rc<Val>, Rc<Subst>)`；`frcs` 只在被解变量的读点
  展开，spine / 构造子槽只包裹不物化（槽位引用是作用域事实）。`Subst::compose(outer, inner)`
  的语义是 `frcs(outer, VSub(v, inner)) = frcs(compose(outer, inner), v)`。
- **occurs 检查**：浅层 `mentions_level` + 传递 `occurs_transitive`（跟随已解层级，含
  `VSub` 组合 σ 的多层查找，outer 先于 inner = `compose` 的查找序）；结果分
  `Found / NotFound / Exhausted` 三档，预算耗尽记 `UnifyKind::Fuel` 并按「无法判定」拒绝，
  不再当成「无环」接受（2026-12-17）。
- **递归定义保持中性调用**：`force` 展开自引用 def 后若仍是卡住的 `Match`，返回
  `Val::Decl(name, spine)`，使同一值的表示不依赖求值路径；只在转换模式（`spec=None`）下
  按需做一步 δ 展开（`Decl × Match`）。
- **模式特化不可逆函数头**：`spec=Some` 时同名递归 `Decl` 只按转换比较参，不把参数解进
  `spec.acc`；`Match × Match` 的子比较不传 `spec`；常量 case 树用两套**独立** fresh rigid
  判等，永不把不等判成相等。
- **meta 类型只对 Binder 闭合**（`close_meta_ty`）：局部 `Define`（let）不进入量化，值不再
  被重新执行；超出表示能力时回退旧 `close_ty`。
- **有界与分档**：`unify_fuel` 与 `MATCH_CMP_BUDGET`（256）耗尽报「无法判定」`Undecided`，
  绝不伪装成相等或矛盾（`Absurd < Undecided < Fuel` 排序）。
- **替换组合 σ（2026-12-17）**：`occurs_transitive` 的 `VSub` 臂改为组合外层 σ 的查找，
  修复嵌套 `VSub` 下漏检两跳环的 R2 已知限制（见 `docs/l13a-correctness-2026-12-17.md`）。
- **未求解 `_` 洞检查（2026-12-17）**：Def 体检查 + trait 求解后，扫描仍 Unsolved 的
  **源码 `_`** meta（`meta_hole` 标记；深度扫描跟随已解 meta 的解值）→ `find unsolved meta
  with type `...``。参考 L13 的 `no_metas`，但**只认 hole 来源**：L13a 还有 best-effort
  实例 unify 遗留的非洞未解 meta（docs §2.5），全量扫会拦下 hdl-ops prelude。
  inlay：宏模板 let（calc 的 `_c`）不再落锚到整个宏调用区间；同一 `(offset,label)` 去重。
  详见 `docs/l13a-hole-inlay-2026-12-17.md`。
- **match 分支体多错汇总（2026-12-17）**：`Compiler::compile` 收集臂级错误（走查/特化/
  分支体检查），首条照常 `Err` 返回，其余进 `Infer::accumulated_errors`（L13
  `Compiler::errors` 同口径）；`elaborate_l13a` 逐 decl drain 成独立诊断。
  有臂级错误时不再补嵌套覆盖诊断（L13 同排序）。
- **0 参 def 的 def-replay（2026-12-18）**：`tm_has_effect` 在声明期用纯 prim 白名单
  （`prim_is_pure`）判定 body 是否传递 effectful；0 参 effectful def 声明时不求值
  （`val` 存 `Val::Decl` 占位），body 存 `Infer.def_replay_body`，每次 `Tm::Decl`
  lookup 重放（env 置空）；`def_effectful` 集合供传递查表。无 per-name memo。
  详见 `docs/l13a-def-replay-2026-12-18.md`。
- **声明期检查不写设计状态全局（2026-12-24）**：`Infer::check_globals_snapshot` /
  `check_globals_restore` 在 **def 体检查**、class Phase A 字段检查、声明期 Module
  自检 pass 前后对 `mutable_map` 做快照/回滚。理由：**检查不是程序求值**——为了让类型
  检查算值，检查会真的执行 effectful builtin（`create_global` / `change_mutable*`），
  而检查上下文里 def 参数是 rigid，写进全局的就是**含刚性变量的开放值**；这些值既会
  让后续读者拿到错值，也会在 0 层 `quote` 打印设计记录时触发 `lvl2ix`（`typort build`
  的 L13a 路径）。运行时 effect 不变（它们只在真正求值 / def-replay 时执行）。
  保留的只有检查器的输出/历史通道（`CHECK_KEEP_GLOBALS`：`CheckIssues`、`ModuleSigs`；
  新增同类通道必须加进该表）。详见 `docs/l13-dangling-typed-struct.md`。
- **终止性检查（2026-12-18）**：`termination.rs`，Def 臂 `check` 后、trait 求解/求值前。
  模式节点父链（字段边 cost 1 / 同值重锚 cost 0）+ 构造子按字段重建（不要求同名，
  tuple 等构造子 scrutinee 的字段直接锚回实参）+ `let` 别名传播；每个自调用建
  n×n 大小关系矩阵（`≤`/`<`/未知），SCT 组合闭包中每个幂等矩阵须有严格对角线
  （`MAX_MATRICES=4096` 上限）。这修掉了 L13 Level A 的 `bad (succ k)` 假放行与
  allowlist 全局豁免：`weird b k` 由两步矩阵组合真证明，`gcd` 形状保持拒绝；非递归
  def 先走 `tm_refs_decl` 快路径零节点分配。无法用结构 SCT 证明的少数 prelude/示例
  定义用声明级注释指令 `//#[trusted]` 标注（L13a `preprocess` 等长替换成 `#[trusted]`
  属性，span 不变；L13 只当普通注释）；合成 trait 字典记录 def 标 trusted。详见
  `docs/l13a-termination-2026-12-18.md`。

## 3. 表面与 prelude

- **全量 prelude**：core（15 文件）⇒ hdl（19 文件）⇒ show；`prelude::prelude_files(include_hdl)`
  与 L13 的装载顺序逐一对应，`load_prelude_state(include_hdl)` 做线程本地两档缓存，LSP 每文件
  克隆一份 `Infer`/`Cxt` 状态。
- **运算符 / 字面量脱糖**：`parser/ops.rs` 把中缀算符按结合力脱糖成方法调用（`a + b` → `a.+ b`），
  数字脱糖为 `Nat.zero` / `Nat.succ` 链（限定名，不会被局部 binder 捕获）。
- **derive 展开**：`parser/derive.rs` 移植 L13 的 Bundle / IMasterSlave / HdlEnum / Show 展开；
  `expand_derives` 接在 macro 展开之后、精化之前。
- **HDL**：HDL 是纯 typort 预置库（`src/prelude/hdl/`，`module` / `when` / `switch` / `reg` /
  `Mem` / `Stream` / `FSM` / `blackbox` / self-check HDL0xx 规则等）。L13a 侧补齐了 L13 口径：
  声明期模块自检（`checkModuleTree` / CheckIssues 排水）、`comb_cycles` 内建、`vconnT` 命名端口连接、
  构造子显示 / warning 顺序对齐。全量 A 组 32 个示例与 L13 输出逐行一致（31/32 完全一致，余下
  `typeclass_complex` 第一行 L13a 更正确，见 `docs/L13a-parity-2026-12-16.md`）。
- **LSP 观察面**：hover（模式构造子/变量、限定构造子、成员字段、trait/impl 方法、let 绑定名、
  元组元素、声明类型中缀回写）、completion（字段 / 方法 / 限定构造子）、inlay（无注解 let / 洞）、
  goto / references / rename / expandMacro 均经 `Engine::L13a` 接入；公开入口 `lsp_hover` /
  `lsp_completion` / `lsp_inlay` / `lsp_surface` / `set_surface_query` / `println_spans` /
  `clear_observation_tables`。
- **canonical quickfix**（2026-12-18 移植）：未解源码 `_` 洞的 `Error` 带惰性 search 闭包
  （第三字段）；`elaborate_l13a` 把 diagnostic.data id 与 `quickfix_map` 接上，code_action
  的 “Search solution” / `typort.applyQuickFix` 同 L13 口径。详见
  `docs/l13a-canonical-quickfix-2026-12-18.md`。

## 4. 测试与验证

```powershell
$env:CARGO_TARGET_DIR='C:\ezl-target'     # F 盘空间紧；复用已有构建缓存
cargo test --features l13a --lib            # 1543 passed / 0 failed / 19 ignored（2026-12-19 canonical 预算/快照后）
cargo test --lib                            # 默认特性同一套：1543 passed / 0 failed / 19 ignored
cargo test --features l13a --lib L13a_hybrid::tests      # 主回归（tests.rs 145 条）
cargo test --features l13a --lib L13a_hybrid::lsp_tests  # LSP 观察面（21 条）
cargo test --features l13a --lib L13a_hybrid::termination_tests  # 终止性检查（15 条）
cargo check --features l13a,l12-twin --lib --bin l13a    # 孪生编译
cargo test --features l13a --test hdl_completion_tests    # 8 条（含 Verilator 数值仿真）
cargo test --test chain_inheritance                        # 4 条
cargo test --features l13a --lib probe_all_examples_full_prelude -- --ignored --nocapture  # A 组 32 例
```

- 全量示例判定矩阵：`probe_all_examples_full_prelude`（ignored 探针）32/32；
  `docs/L13a-parity-2026-12-16.md` 记录逐行对比口径。
- L07–L12 回灌后的逐层测试 / twin parity 结果见 `docs/l07-l12-backport-2026-12-17.md`；
  L13a 的 `--features twins,l13a` 全量本轮未重跑（只做 `l12-twin` 编译检查与镜像 occurs 修复）。
- 性能：第二轮基线见 `docs/l13a-perf-round2-2026-12-16.md`（release，全量 prelude）：
  prelude-only 0.487 s / 173.3 MB。第三轮（`docs/l13a-perf-round3-2026-12-17.md`）：
  7 个代表负载峰值工作集一致 **下降约 24 MB**（如 18-utils 184.3→159.7 MB、adder_proof 227.0→201.0 MB），
  同树 A/B 的 env 读取消热路径在 5/7 负载上再省 13–37 ms；7 个负载 stdout 逐字节一致。
  终止性检查（2026-12-18）release 改前/改后 A/B（5 轮交错 min，9 个负载，stdout SHA-256
  全同）：全量 prelude 空源（8 轮）0.496→0.502 s、core 空源 0.060→0.059 s，端到端
  0.5–1.0 s 负载差值 −17..+28 ms 噪声内，峰值工作集不变；明细见
  `docs/l13a-termination-2026-12-18.md` §6。

## 5. 已知边界（诚实清单）

- **没有 package / import 命名空间**：跨文件 references/rename/goto 与 namespace 补全依赖 L13
  的 package/import，L13a 不支持（选 l13a 引擎时这类文件按解析诊断报错，不静默回退）。
  同理，LSP 下用户文件的宏可见域为「prelude 宏 + 本文件宏」：用户文件的 `#[macro_export]`
  **不会跨文件生效**（2026-12-25 修复：此前会泄进全进程 `l13a_macros` 且删除/关闭后不清理）。
- **`get_global` 动态类型逃逸舱口**：`get_global "未初始化key"` 返回卡住的 `Val::Prim`，经
  `loose_string` 宽松臂可与 `String` 判等（L06 沿袭）。若后续运行前未 `create_global` 写入该键，
  结果仍是卡住的 `get_global ...` 而非真实字符串值。
- **失败 `unify` 的部分 meta 解**：L13a 的 `solve_trait` best-effort pin-unify 与部分隐参插入路径
  语义上依赖失败 unify 留下的部分解（如已钉住的宽度 meta）。因此全局 `unify` 失败**不**做整体
  `meta_restore`（见 `docs/l13a-review-fixes-2026-12-25.md` §3）；只在作用域封闭的试探点
  （`.apply` 兜底、enum 宇宙估值预扫描、失败 match 分支体、失败 TraitDecl/ImplDecl 的 trait 侧表）回滚。
- **canonical iddfs/search 已补（2026-12-18）**：仅未解源码 `_` 洞才带 search 闭包；搜索是 L13 同口径
  的启发式（depth 5 / target_limit 6），可能找不到候选。无 `Cxt.namespace` inherent 方法分发
  （trait 方法分发不受影响）。
- **canonical 搜索回滚 + 预算 + 剩余代价（2026-12-18/19）**：候选探测的 Infer 状态按候选
  snapshot/restore（meta 表、预算、观察表、mutable_map）；dead value 求值已删。`iddfs` 有
  100_000 个候选探测的总预算（跨 target_limit 各档；耗尽返回 `SearchError::BudgetExhausted`，
  区别于走完搜索的 `NoCandidate`，quickfix UI 两者仍都显示 failed to find a solution）。无解
  目标不再 CPU 无界：full-prelude 的无解 `Eq x y` hole 0.97s 内停。`quickfix_collect` 的 hole
  快照不再持有 decl 表 Rc（占位；未解洞出错取 closure 时补回同一 def 的 decl），2000-hole 压测
  collect 增量从 +58–63% 回到噪声内。仍存：每个未解 hole 的闭包持整份 `Infer::clone()`
  （full prelude ≈3.2MB；100 hole +335MB）。详见 `docs/l13a-canonical-quickfix-2026-12-18.md`
  §4.3–4.4。
- **有界预算**：极深卡住 match 比较 / 深展开超过 `MATCH_CMP_BUDGET` / fuel 时按 `Undecided` 失败，
  不伪装成证明；`occurs_transitive` 的预算耗尽记 `Fuel` 并拒绝该解（不伪装成无环），
  typeclass 求解超过 1000 步报「求解超出预算」而不是 panic 或「没有实例」。
- **孪生同步**：`bump_spine_iter`（`l12-twin` 门控）与参考版在最近的语义修复上并非全部
  逐步同构；`--features twins,l13a` 能编译/通过测试不等于构造规则一致。
- LSP 面板层其余部分（doc comment、formatting、跨文件宏导出等）仍在 `src/lib.rs` /
  L13_namespace 的 decl 表上，L13a 侧没有对应接线（quickfix/canonical 已于 2026-12-18 接上）。
- **未求解 hole 检查只认源码 `_` 来源的 meta**（不是 L13 `no_metas` 的全量未解 meta）：
  best-effort 实例 unify 遗留的隐参 meta 仍不报（待 §2.5 修）；`def bad : Nat = _` 等
  源码洞未求解则报错。
- **终止性检查边界**：`Tm::Obj` 投影无大小锚点（同一 `Obj` 无法区分数据字段与类型索引投影，
  `NonEmpty.last/reverse` 因此在源码里显式 `//#[trusted]`）；trait 字典方法递归不单独检查
  （合成字典记录 def 标 trusted；inherent impl 的限定方法 def 正常检查）；SCT 闭包超过
  4096 矩阵按无法证明拒绝；`walk_inner` 递归走项（极深项可能栈溢出）；`//#[trusted]`
  是显式逃生口（标错责任在使用者）。源码零语义改动，prelude 仅新增理由注释。
- 更细的边界见 `docs/l13a-lsp-surface-2026-12-15.md` §4、`docs/L13a-status-2026-12-15.md` §5、
  `docs/L13a-parity-2026-12-16.md`「已知边界」。

## 6. 相关文档

- `docs/L13a-move-2026-12-13.md` — 重定位与逐项机制修复的完整记录；
- `docs/L13a-status-2026-12-15.md` — 现状与正确性设计（32/32）；
- `docs/L13a-parity-2026-12-16.md` — 与 L13 输出对齐修复；
- `docs/l13a-perf-round2-2026-12-16.md` / `docs/bench-and-memory-2026-12-16.md` — 性能与内存；
- `docs/l13a-lsp-surface-2026-12-15.md` — LSP 观察面与 `Engine::L13a` 接线；
- `docs/l13a-correctness-2026-12-17.md` / `docs/l13a-perf-round3-2026-12-17.md` /
  `docs/l13a-simplicity-2026-12-17.md` — 本轮质量轮（正确性 / 性能 / 简洁性）；
- `docs/l13a-hole-inlay-2026-12-17.md` — 未求解 hole 检查 + calc/重复 inlay 修复；
- `docs/l13a-match-multi-error-2026-12-17.md` — match 分支体多错误汇总；
- `docs/l13a-def-replay-2026-12-18.md` — 0 参 def 的 def-replay 设计与实现；
- `docs/l13a-termination-2026-12-18.md` — 终止性检查设计 / 信任指令 / 性能与边界；
- `docs/l13a-canonical-quickfix-2026-12-18.md` — canonical iddfs/search + quickfix 的移植与性能 A/B；
- `docs/l07-l12-backport-2026-12-17.md` — 本轮回灌 L07–L12 的记录；
- `docs/l13a-review-fixes-2026-12-25.md` — 2026-12-25 正确性审计修复（含复现与未采纳项机制说明）与 release 性能实测。

## 已知限制（2026-12-25）

1. **参数化模块的同名不同宽度**：`module m[w: Nat]` 被 `m.create[8]` 与 `m.create[16]` 同时实例化时，
   设计记录按**模块名**去重，只输出一份定义（取先登记的那份），另一侧的实例会**静默截断**。
   L13a 与 Reference 同款，属设计记录模型的极限；根治需要 Verilog 参数化模块（`#(parameter)`）。
   详见 `docs/param-width-root-fix-analysis.md` §11。
2. **宽度冻结已修**：同一文档 §6–§10 记录了两处根因（声明期自检 pass 的全局快照位置、
   `shape::shapes_for` 的观察面求值）与修复；`emit` 侧 `designWidthGuard` 作为最后防线，
   任何「宽度不是 ground Nat」的设计都会被**拒绝出码**而不是写出 1 位端口。
3. **class 参数化的其它同族症状**（`regNext` / `Mem.readSync` 等在参数化模块内）见
   `docs/l13-typeclass-instance-nat-param-bug.md`：宽度冻结那一支已修，
   其余（meta 解无法表达消费点参数化）仍需 `MetaEntry` 接口级改造。
