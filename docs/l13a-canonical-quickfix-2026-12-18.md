# L13a canonical quickfix 移植（2026-12-18）

> 背景：默认 LSP 引擎切到 L13a（`docs/l13a-default-engine-2026-12-18.md`）后，
> L13 的 canonical quickfix（`canonical.rs` 的 `iddfs`/`search` + Error 闭包 +
> `quickfix_map`）是唯一还没搬过来的 LSP 能力。本文件记录移植、回归钉与性能 A/B。

## 1. 改前

- `src/L13a_hybrid` 没有 `canonical.rs`；`Error(String, Option<Span<()>>)` 没有闭包字段；
  `elaborate_l13a` 每次发布诊断后把 `quickfix_map` 置空 → `codeAction` 给不出
  「Canonical Quick Fix / Search solution」。
- 触发点与 L13 相同：Def 收尾的 `find unsolved meta with type ...` 只有一个源码 `_` 洞
  未解时才需要给候选。

## 2. 实现

### 2.1 `src/L13a_hybrid/canonical.rs`（从 L13 `canonical.rs` 适配）

- `Infer::iddfs` / `Infer::search` 原样保留（depth 5、target_limit 6、候选枚举 / Π telescope
  用 fresh meta 实例化 / `raw` 重建候选词 / `check(origin_cxt, raw, origin_target)` 复验）。
- L13a 值用 `Val`（非 `Rc<Val>`）、`force(decl, v)` / `quote(decl, l, v)` / `check(cxt, raw, a)`
  都带 `decl`；`unify(decl, l, cxt, t, u, None)`。L13 的 `Err(UnifyError::Stuck)` 在 L13a 是
  `Err(UnifyError)` + `Infer::unify_kind() == Undecided/Fuel`；候选类型判等的条件取
  `unify.is_ok() || unify_kind() != UnifyKind::Absurd`（与原 Stuck 放行的语义对齐）。
- L13a 的 `Raw::Hole` 是 unit 变体（L13 带 span）；候选串用 `raw_pretty::raw_to_string`
  （L13 的 Raw 有 Display）。

### 2.2 只有源码 `_` 洞才付快照成本；只有开启了 quickfix 收集才收

- `Infer` 尾部新增三个字段（放尾部是为了不动原字段偏移）：`meta_search`（meta 下标 →
  `(Cxt, VTy)`，原始 hole 的 context 与 open target type）、`quickfix_records`、`quickfix_collect`。
- `mark_hole_meta` 在 `quickfix_collect == true` 时才 `cxt.detached_snapshot()` 并记下
  `(cxt, oty)`：`Cxt` 的 `names` 是 `Rc<RefCell<NameState>>` 共享 trail，闭包晚些调用时
  现场的名字表早已被 unwind 复用，所以必须复制当前可见 name map（新 `Cxt::detached_snapshot`）。
- `quickfix_collect` 的开关：只有 LSP 的 `elaborate_l13a` 置 true（单元测试的 Infer 也手动置
  true 来直接驱动搜索）；**其余路径（prelude 装载 / CLI `run_with_full_prelude`、`run`、
  `run_with_surface*`）保持 false** —— closure 只被 `elaborate_l13a` 消费，其它 API 收了也没人读。
  prelude 源码有 ~5100 个 `_`，不能为不需要 quickfix 的 CLI 快照它们。
- 未解 hole 的 Err 处：用 clone 过的 `Infer` + 快照 cxt + 原始 target 组成惰性 closure，
  压入 `Infer::quickfix_records`（按 message 配对）；`MetaSnapshot` 多一个 `quickfix_len`
  水位，回滚探测产生的记录一并丢弃。

### 2.3 保持 `Error` 是小而 `Send` 的

第一版把 `Vec<Box<dyn Fn() -> Option<String>>>` 直接加进 `Error`（照 L13）。结果每个
`Result<_, Error>` 从 40→64 字节并失去 `Send`（两处 thread-spawn 测试编译失败），
而且 A/B 显示 6–17% 的稳定变慢（见 §4）。最终改为：

- `Error` 仍是 `(String, Option<Span<()>>)` 两字段原样；
- closure 放在 `Infer::quickfix_records: Vec<(String, Box<dyn Fn()…>)>`；
- `Infer::take_quickfix_for(msg)` 由 `elaborate_l13a` 在 `Err(e)` 后取出 → diagnostic.data id
  → `quickfix_map` → 现有 `code_action` / `typort.applyQuickFix` 路径一条不改。
- `Infer::clone` 清空 `meta_search`/`quickfix_records`（搜索闭包 clone 的 Infer 只需要
  meta 状态，避免共享 detachment name state），保留 `quickfix_collect`。

## 3. 测试（本地）

- `L13a_hybrid::tests::test_canonical_quickfix_for_unsolved_hole`：`def bad : Nat = _`
  → Error 仍 2 字段、closure 从 `quickfix_records` 取回，candidate = **`Some("zero")`**。
- `L13a_hybrid::tests::test_canonical_quickfix_search_instantiates_pi_target`：L13 canonical
  test11 的最小移植（目标 `(c: Nat) -> (d: Nat) -> Eq c c`）→ `Some("c => d => refl c")`。
- `l13a_engine_tests::l13a_engine_unsolved_hole_quickfix_wiring`：`Engine::L13a` 的
  `elaborate_l13a` 端到端：ERROR 诊断带 `data` id，`quickfix_map` 的同一 id 闭包返回 `zero`。
- 全量 lib：**1540 passed / 0 failed / 19 ignored**（+4 条新测试；改前 1536）。

## 4. 性能 A/B（改前 vs 改后，同一工作树）

口径与第三轮同款：release（LTO），`l13a check <file> --full-prelude`，7 个代表负载，
同一对二进制交错执行（before/after 顺序逐轮反转）。最终版跑了两批 A/B（6 + 8 轮，每
负载每侧 14 个样本，全部 `exit=0`）。

| 负载 | before min (s) | after min (s) | Δmin | before med (s) | after med (s) | Δmed |
|---|---:|---:|---:|---:|---:|---:|
| hdl/01-basics | 0.5675 | 0.5594 | −1.43% | 0.5877 | 0.5922 | +0.78% |
| hdl/18-utils | 1.0608 | 1.0636 | +0.27% | 1.0962 | 1.0937 | −0.23% |
| hdl/19-stream | 0.7639 | 0.7489 | −1.97% | 0.7812 | 0.7845 | +0.42% |
| hdl/20-misc | 0.8932 | 0.8779 | −1.71% | 0.9296 | 0.9196 | −1.08% |
| theorem_proving | 0.5526 | 0.5593 | +1.20% | 0.5817 | 0.5892 | +1.28% |
| adder_proof | 0.8400 | 0.8263 | −1.63% | 0.8768 | 0.8680 | −1.00% |
| typeclass_complex | 0.5316 | 0.5292 | −0.46% | 0.5566 | 0.5460 | −1.91% |

**结论：最终版与改前同性能**（min 差 −1.97%..+1.20%，med 差 −1.91%..+1.28%，无一致方向）。

最后把 `run` / `run_with_surface*` 上多余的 `quickfix_collect` 开关删掉（只有 LSP
`elaborate_l13a` 才收集）重建 exact-final 二进制，再 A/B 4 轮：min 差 −1.48%..+2.23%、
med 差 −2.61%..+1.68%，同结论。

过程中的两版都更慢，已记下来避免回退：

1. 第一版（Error 带 Vec + 每个 `_` 洞都 `detached_snapshot`，含 prelude 的 5100 个 `_`）：
   交错 A/B 两次都是 **+6.3%..+15.1%**（min）/ +4.4%..+14.2%（med）——不可接受。
2. 只把 snapshot 换成便宜的 `cxt.clone()`（诊断用，不修正确性）：仍 5.1–9.6% 慢 ——
   说明还必须去掉 Error 的第三字段 / 改旁挂。最终版（2.2 + 2.3）才回到噪声内。

### 4.1 LSP 的 `quickfix_collect=true` 路径成本（补测）

上表是 CLI / 不收集路径。LSP 的 `elaborate_l13a` 确实打开 `quickfix_collect`：每个源码 `_`
洞会做一次 `detached_snapshot()`（克隆当前可见 name map）。临时在 `run_with_list` 装载完
prelude 后置 `quickfix_collect=true`（模拟 LSP 的 user-file 段，prelude 仍不收集）另建一个
binary，与 final 无收集 binary 交错 A/B：

- 7 个代表负载（用 `(?<!\w)_(?!\w)` 数：只有 `typeclass_complex` 有 7 个字面 `_` 洞，其它 0）：
  6 轮 A/B，min 差 −1.49%..+2.88%，med 差 −1.88%..+1.66%，在噪声内。
- 2000-hole 合成压力源（`enum MyEq[A]…` + 2000 个 `def tN : MyEq _ _ = refl zero`，
  每个 def 2 个可解洞 = 4000 次快照）：8 轮 A/B，no-collect **0.665 s → collect 0.851 s**
  （min，**+27.9%**），med 0.695 → 0.865 s（**+24.5%**）。

**所以：直接 `run`/CLI 不收集，没有损失；IDE 里 LSP tyck 会收集，有和源码 `_` 洞数量相关的
成本**（只是普通样例文件太小，测不出）。上表的“同性能”严格说只覆盖不收集路径。临时构建已
还原，没有进源码。下一步若要消掉这个成本，可把 detached snapshot 推迟到出错时——难点是
`Cxt.names` 的共享 trail 到那时已被 unwind，不能直接用原 Cxt 的 name_mark。
（2026-12-19：§4.4 换了另一条路——快照不持有 decl Rc，collect=true 的增量回到噪声内。）

注：只测了 wall time，没有测内存；新增的 quickfix 元数据只在 LSP 的 `quickfix_collect=true`
路径、且源码有 `_` 洞时才产生。

### 4.2 后续修复：通配 pattern binder 的 `_` 候选（2026-12-18）

L13a 的 `Pattern::Any` 把通配模式 binder 直接绑成源码名 `_`（L13 用 `make_implicit_name`
生成的唯一名）。canonical 候选枚举 `cxt.names()` 时把它当普通变量候选，构造的
`Raw::Var("_")` 又能通过 `lookup_src` 和 check → 搜索结果显示 `_`。

- 修复：`canonical.rs` 的候选枚举跳过 `_` 与空名（parser 把单独 `_` 当 Hole，源码里
  不能把它当变量引用）。`outParam` 与 `avoid_recurse` 的过滤不变。
- 回归：`test_canonical_quickfix_does_not_return_wildcard_binder`（`match x { case _ => _ }`）：
  修前实测 `Some("_")`，修后 `Some("x")`。

### 4.3 2026-12-18 canonical 搜索内存无界（根因 + 修复）

- **现象**：对无解的 hole 目标（full prelude，`def bad (x: Nat) (y: Nat) : Eq x y = _`）
  触发搜索后内存一路上涨：before 1s 300.6MB → 10s 1.67GB → 30s 4.76GB（探针 kill）；
  10s 时 892k 次候选迭代把 `meta` 从 17012 条涨到 2,378,620 条（同时 `meta_undo`
  137,545、`hover_table` 83,817）。
- **根因**：`search` 的候选探测是投机的，但失败后从未回滚它写入 `Infer` 的状态。
  每个候选 `fresh_meta` 都向 `self.meta` 追加新槽（+ `meta_spans`/`meta_hole`），
  `unify`/`check` 写 undo log / 预算 / 观察表；候选值 `v_app` 还会执行 prim 副作用
  改 `mutable_map`。depth 5 / target_limit 6 本身有限，但**每候选泄漏的状态**随
  候选组合数相乘 → 无界内存。
- **修复（`src/L13a_hybrid/canonical.rs`）**：
  - 每个候选前 `canonical_probe_snapshot()`，候选分支失败后 `canonical_probe_restore()`：
    复用既有 `meta_snapshot`/`meta_restore`（meta + meta_spans + meta_hole + meta_search
    + quickfix_records），并回滚 `mutable_map`、fuel / match_cmp_budget / unify_kind、
    trait_error、out_hint / binding_name / meta_expanding、quoted 与观察表长度。
  - 候选枚举不再取/克隆候选的 `Val`：原 `(t, v, vtm)` 的 `vtm` 从未被读取。删掉 dead
    `vtm` 及其 `v_app`（只白算候选值，还触发 change_mutable* 等副作用）。
  - quickfix 搜索用的 Infer clone 关 `lsp_collect` / `quickfix_collect`（候选 check 的
    观察面与旁挂记录没有消费方）；`search` 上下文与 `origin_cxt` 各用一份
    `detached_snapshot()`：两者共享同一 `NameState` 时，候选 check 的 `lookup_src` 会把
    trail unwind 到 origin 的 mark，抹掉 search 在目标 Π 上 bind 的名字（debug:
    `unwind: mark 超出轨迹长度`；release 下名字表错位）。
- **回归**：`test_canonical_search_rolls_back_failed_candidate_state`（`enum Empty {}` +
  `def bad : Empty = _`，`iddfs(depth=1, target_limit=1)` 必 Err；断言 `meta.len()` /
  `meta_undo.len()` 不变）。关掉 restore 即红：33 vs 1。
- **实测（release，full prelude，临时 counting-allocator 探针，已删）**：
  - 单 hole `def bad : Nat = _` closure：before 0.021s / total alloc 11,781,627 B /
    62,955 allocs / peak +7,059,938 B → after 0.011s / 8,554,007 B / 25,605 allocs /
    peak +6,559,850 B；候选仍 `Some("0")`。
  - `eq_unsolvable` 30s：before live 149MB→4.76GB（未终止）→ after live 稳定 ~160.3MB
    （peak 160.38MB；仍不终止）。
  - 100-hole 文件常驻：before/after 均 +335.1MB（100 个 `Infer::clone()` 闭包，未改）。
  - `Infer::clone()`（full prelude）：0.0026s / 3,203,794 B。
- **复现**：`def bad (x: Nat) (y: Nat) : Eq x y = _`（full prelude）触发 “Search
  solution”；或 `cargo test --lib test_canonical_search_rolls_back_failed_candidate_state`。
- **未解决（2026-12-18；§4.4 已补搜索预算与 collect 快照成本）**：每个 unsolved hole 的
  闭包仍捕获整份 `Infer::clone()`（full prelude 约 3.2MB；100 个未解 hole 常驻 +335MB）；
  `src/L13_namespace/canonical.rs`（reference 引擎）同一算法/同一漏回滚，仍用旧的无预算
  搜索（默认引擎是 L13a，未改参考引擎）。

### 4.4 2026-12-19 继续：搜索预算 + collect 路径的 decl COW

§4.3 剩下两条主要代价（无解目标 CPU 无界、quickfix_collect 的 2000-hole 快照成本）本轮处理。

#### (a) 候选探测预算（`canonical.rs`）

- `iddfs` 入口把 `Infer::canonical_search_budget` 置 `CANONICAL_SEARCH_BUDGET = 100_000`；
  `search` 每进入一个候选探测扣 1。预算是一次 iddfs 的总预算，跨 target_limit=1..6 的
  反复加深不重置。
- 预算 0 返回新的 `SearchError::BudgetExhausted`，与走完搜索空间的
  `SearchError::NoCandidate` 分档；`iddfs` 遇到 BudgetExhausted 立即停（不再加深），两个
  递归调用点把它原样上抛前先 `canonical_probe_restore(snapshot)`（状态不泄漏）。
  `NoCandidate` 的语义保持：继续下一个 target_limit。
- quickfix 闭包还是 `.ok()`（`Option<String>`），所以 LSP 侧 `BudgetExhausted` 与 `NoCandidate`
  同样落到 “failed to find a solution”；内部 API 可区分，文档/测试不再把两种结果当成一个。
  测试另走 `iddfs_with_budget(..., 1)` 的极小预算钉住耗尽路径，不跑满 100k。
- 实测（release lib 测试，full prelude 已在同进程缓存；`started` 在 `Infer::clone` 之后，
  所以下表只计 iddfs 段）：

  | 目标 | 结果 | 候选探测 |
  |---|---|---:|
  | `def bad (x: Nat) (y: Nat) : Eq x y = _` | before 30s 不终止（§4.3）；after `BudgetExhausted` 0.972s | 100,000（limit=1: 2,464；limit=2: 32,032；limit=3: 100,000） |
  | `def bad : Nat = _` | `Ok` 8ms | 249 |
  | `def bad : Bool = _` | `Ok` 10ms | 474 |

  100k 默认预算给这两个常规成功搜索留了约 200× 余量。这只是启发式上限：和原来
  target_limit=6 的边界同一性质，不保证任何给定目标在预算内找到候选。
- 未加 env 覆盖；候选预算独立于 unify fuel / match_cmp_budget（后者按合一入口重置）。

#### (b) quickfix_collect=true 的成本：meta_search 快照持有 decl Rc → 每个 def COW

- 复测 2000-hole 源（`enum MyEq[A](x: A, y: A) { refl(a: A) -> MyEq a a }` + 2000 个
  `def tN : MyEq _ _ = refl zero`，full prelude 同进程缓存，计时只含 2000 个 def 的类型
  检查、不含 parse/prelude；交替 4 轮）：collect=false 0.180/0.190/0.183/0.188s，
  collect=true 0.301/0.306/0.297/0.291s → 这一段 +58–63%。§4.1 的 +27.9% 含 parse/load 等
  固定成本，纯检查段里更显眼。
- 根因不是 `NameState` 的 map 克隆（这些洞的 cxt 都是 map=0/trail=0，`detached_snapshot`
  约 0.3µs/次）：快照的 `Cxt.decl = Rc::clone(&self.decl)` 让旧 decl 表活到 def 收尾。随后
  下一个 def 的 `cxt.decl_insert_mut` → `Rc::make_mut(&mut self.decl)` 看到强计数 >1，每次
  def 都深拷整张 decl 表（逐条 `Rc::clone`）——主项是 O(#decls)。
- 修法：新增 `Cxt::detached_snapshot_without_decl()`；`mark_hole_meta` 的 `meta_search` 快照
  改用它（其余字段照旧，`decl` 放空 `Rc::new(Decls::new())` 占位、不持有旧表）。未解洞错误
  分支真正取 closure 时 `search_cxt.decl = Rc::clone(&cxt.decl)` 补回同一个 def 的 decl。
  等价性：Def 臂的 `decl_insert_mut` 只在类型检查之后、体检查之前放递归占位（它的名字即
  `avoid_recurse`，候选枚举本来就跳过）；ret_type 的洞在占位前创建，补回只多出自身名字、
  同样被 `avoid_recurse` 排除；用的是 def 内 cxt 而不是循环结束的全局表，不会带入后续
  def 的名字。
- 修后（同源同法）：collect=false 0.182/0.178/0.180/0.186s，collect=true
  0.187/0.183/0.183/0.193s → 差 +5ms（min，+2.8%）/ +4ms（med，+2.2%），回噪声内。另跑
  200-hole 确认 collect=true 时 `meta_search` = 400（200 def × 2 洞），没有把收集关掉。
- 回归：`test_canonical_hole_snapshot_does_not_hold_decl_rc`（`def ok : MyEq _ _ = refl zero`
  成功后 meta_search 非空且 `Rc::strong_count(&cxt.decl) == 1`；改前会 >1）。原 rollback 测试
  扩了 `iddfs_with_budget(..., 1)` → `BudgetExhausted` + meta 回滚断言；canonical quickfix
  套件 5 passed。
- 仍未动：每个 unsolved-hole 的 closure 仍 `Infer::clone()`（full prelude ≈3.2MB；100 hole
  +335MB）；L13 参考引擎的 canonical 同样算法、同样没改搜索预算/collect（默认 L13a）。

## 5. 边界与遗留

- 和 L13 一样是启发式搜索（depth 5 / target_limit 6），**可能无候选**；只给未解源码 `_`
  的 `find unsolved meta` 挂 closure。非 hole 的未解 meta 本来就不走 L13a 的报错路径。
- 只接了 canonical quickfix；L13 的 import 建议 fix（`add import ...`）没有——L13a 没有
  package/import 层。
- 只有 LSP 的 `elaborate_l13a` 收集 quickfix 元数据；`run` / `run_with_full_prelude` /
  `run_with_surface*` 等直接 API 不收集（Error 的两字段形状不含 closure，收集了也无消费方）。

