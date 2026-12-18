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

## 5. 边界与遗留

- 和 L13 一样是启发式搜索（depth 5 / target_limit 6），**可能无候选**；只给未解源码 `_`
  的 `find unsolved meta` 挂 closure。非 hole 的未解 meta 本来就不走 L13a 的报错路径。
- 只接了 canonical quickfix；L13 的 import 建议 fix（`add import ...`）没有——L13a 没有
  package/import 层。
- 只有 LSP 的 `elaborate_l13a` 收集 quickfix 元数据；`run` / `run_with_full_prelude` /
  `run_with_surface*` 等直接 API 不收集（Error 的两字段形状不含 closure，收集了也无消费方）。

