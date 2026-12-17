# L13a：0 参 def 的 def-replay（设计与实现，2026-12-18）

> 解决「0 参 def 的 body 有全局副作用时，声明期缓存吞掉后续调用」的静默错误。
> 对齐 L13 的语义（0 参 effectful def 每次引用重放 body），但重做了 effect
> 判定与 memo：无 per-name memo 失效问题、分类完整、环的处理是归纳式而无需截断。


## 1. 语义

- 普通 def：声明时求值 body 得 WHNF 值，`Tm::Decl(name)` 读缓存。
- **0 参且 effectful 的 def = 一个 thunk**：
  - 声明时**不求值** body（避免在没有 module 上下文时提前跑 `change_mutable`
    / `get_global` 缺键卡住等），`DeclEntry.val` 存中性占位
    `Val::Decl(name, [])`；
  - 每次 `Tm::Decl(name)` 求值（eval）都重新求值它的 elaborated body（env 置空，
    body 是闭项），读到当时的 `mutable_map`/文件系统状态；
  - 每引用一次就重放一次；body 内的 let / 嵌套调用照常求值。
- 有参 def 不变：引用得到闭包，`Tm::App` 的 β 归约本来就会逐次重算 body。
- 纯 0 参 def 仍走声明期缓存（正常依赖类型 elaboration 依赖这个）。

## 2. effect 判定：pure 白名单，不是硬编码 effect 名单

`Infer::prim_is_pure(name)` 白名单（`src/L13a_hybrid/mod.rs`）：

```
string_concat, str_eq, str_indent2, nat_to_dec, width_range, nat_is_ground
```

**判定规则**：遍历 elaborated `t_tm`，遇 `Tm::Decl(x)`：
- `x` 是已声明的 effectful def（`Infer.def_effectful` 集合）→ true；
- `x` 的 decl 有 `prim` 且 `!prim_is_pure(x)` → true；
- 其余（纯 prim、构造子/类型/普通 def、'当前正在声明的自引用'）→ 继续。

即 **"prim 且不在纯名单 ⇒ effectful"**。以后新增 effect prim 自动是 effectful
（不需要记得登记）；新增纯 prim 忘加白名单只会保守地多 replay（安全方向）。
名单外的现有效果 prim 都覆盖：`report_check_issue`、`check_comb_cycles`、
`get_global_default`、`create_global`、`change_mutable`、
`change_mutable_default`、`get_global`、五个 `file_*`、
`string_to_global_type`、`vconnT`（会 v_app 到 vconnEmit）、等。

**判定在声明时做一次**：`tm_has_effect`（迭代，无递归栈；O(|body|)）。
是 effectful → `def_effectful.insert(name)`（供后续 def 的传递扫描 O(1) 查）。

**传递性**：因为 `def_effectful` 只含已成功声明的 def，扫描 `Tm::Decl(y)` 时
一个查表就知道 y 是否 effectful——不需要像 L13 那样递归 `scan_def_replay`。
自引用（当前 name 未入集）自然按"其它分支若直接 effect 仍会扫到"处理：
任何 f 可到达的效果都在 f 自己的 body 里，会直接扫到，所以不依赖环检测。
**没有 per-name memo**：分类结果直接从 decl 表推，不存在 L13 的
`def_replay_memo` 同名 def 跨 run 碰撞/截断后写入的边界。

## 3. 数据与流程

`Infer` 新字段（Clone 复制；随 prelude 缓存克隆给每文件）：
- `def_effectful: FxHashSet<SmolStr>` —— 已声明、传递 effectful 的 def 名。
- `def_replay_body: FxHashMap<SmolStr, Rc<Tm>>` —— **0 参** effectful def → body。

**Decl::Def 臂**（`src/L13a_hybrid/elaboration.rs`，solve_multi_trait / hole 检查之后）：
```
let has_effect = self.tm_has_effect(cxt.decl(), &t_tm);
if has_effect { def_effectful.insert(name); }
let vt = if params.is_empty() && has_effect {
    def_replay_body.insert(name, Rc::new(t_tm.clone()));
    Val::Decl(name, List::new())          // 不 eval body
} else {
    self.force(..., self.eval(..., &t_tm)) // 原有路径
};
```

**eval 的 `Tm::Decl(name)` 臂**（`src/L13a_hybrid/mod.rs`）：
```
if let Some(body) = self.def_replay_body.get(name) {
    return self.eval(decl, &List::new(), body);   // 每次 lookup 重放
}
... e.val.clone()  // 普通缓存路径
```
body 存 Infer 旁表（不在 decl 表里），所以即使 `decl` 是 `simpl_decl` 生成的
简化表（quote/unify 的 Match 分支 eval 会用），也能重放（L13 的 simpl_decl
会把 body 换成自引用 `Decl(name)`，memo 已 true 时会自旋——这点 L13a 没有照搬）。

## 4. 与 L13 的差异（为什么这么设计）

| | L13 | L13a（本实现） |
|---|---|---|
| 名单 | 4 个硬编码 global-mutable ops: create_global/change_mutable/change_mutable_default/get_global | 纯白名单 → 其它 prim 全 effectful（含 get_global_default/report_check_issue/file IO/…） |
| 判定时机 | 每次 `Tm::Decl` lookup（`def_needs_replay`），按名 memo | 声明时一次（tm_has_effect），集合查表 |
| memo 风险 | `def_replay_memo` 跨 clone 共享，同名 def 跨 run 可碰撞（他们自己在 clone_state 里 reset）；截断 false 不写 memo 的注释也不完全成立（外层 `def_needs_replay` 无条件写） | 无 memo；集合在本 Infer 内随声明累积，clone 复制，无失效问题 |
| 传递 effect | `scan_def_replay` 递归 + visiting 环；截断可能假阴性 | 已声明 effectful 集合 O(1)；自引用由「body 自身会扫到」归纳式处理 |
| 0 参判定 | `def_needs_replay` 对任何 Tm::Decl 都查（有参 def 的裸引用也会重求值 closure，虽语义无损） | 只对 `params.is_empty() && has_effect` 存 body；有参 def 不额外重放 |
| 声明期跳过 | 对 `params.is_empty()` 且 via `tm_scan_global_ops` found 跳过 | 同 |


## 5. 调整的旧测试（语义变了）

旧的 3 条测试依赖「声明期的无参 def 副作用自动发生」：
- `tests::test_decl_table_and_globals`：改成用 `def run : String = let _ = store; let _ = upd; g1`
  显式引用 store/upd（replay）后再读 g1。
- `tests::test_file_io_builtins`：同类型，改成 `run` 的 let 链依次触发 p/a 后读 r；
  `gone` 触发 d 后再 `file_exists`。
- `lsp_tests::check_issues_channel_records_decl_index_and_line`：加 `println r1` 触发
  `report_check_issue` replay；check-issue 行的 decl index 记在触发它的 println
  （1）而不是 r1 声明（0）。
另加新回归 `tests::test_def_replay_zero_arg_effectful_def`：`read` 先于
`create_global` 声明，经参数化 helper `bump` 的「传递 effect」让 `run` 成为
replay def，`println run` 得到 `a!`（旧缓存语义只会得到声明期缺失的
`get_global k`）。用幂等的 `init`（覆盖 a）避开「println 的表达式会被
check+nf 求值两次」这个既有现象。

## 6. 验证

- `cargo test --features l13a --lib` → 1520 passed / 0 failed / 19 ignored
- `cargo test --lib` → 同
- `probe_all_examples_full_prelude` → 32/32 passed
- `hdl_completion_tests` → 11 passed；`chain_inheritance` → 4 passed；
  `l13_quote_pending` → 4 passed。
- 全 prelude 实测：2463 个 decl → `def_effectful` 570 个、`def_replay_body` 22 个
  （纯白名单/保守扫描的 over-approx，含 trait dict、FSM 上下文等；仍全绿）。
- 未动 prelude 里的 dummy `Unit` 参数（`combDepth(_u: Unit)` 等）：它们现在
  已冗余但仍合法；要收敛回 0 参需改 25 处调用点且会影响共享 prelude 的 L13
  读法，留作可选后续。

## 7. 已知边界

- 判定是**保守语法 over-approx**：λ 体内出现的 effect（调用时才发生）也会让
  声明的 def 被标 effectful；被引用的 effectful 有参 def 也会传递。只会多 replay，
  不会漏。全 prelude 22 个 replay def 的实测开销可接受（lib 全量约 74s，改造前约 73s）。
- 新增 pure prim 必须加 `prim_is_pure`，否则被当 effectful（只多 replay，安全）；
  新增 effect prim 自动 effectful。prim 未注册（`prim=None`）的 def 由集合传递。
- 只由 `Tm::Decl`/`prim` 判定：如果将来加新的 effect 机制（非 prim）需要接到
  `tm_has_effect` 或 `def_effectful`。
- `def_effectful`/`def_replay_body` 由 `Infer::clone` 复制；同名跨 run 不存在
  memo 碰撞问题。
