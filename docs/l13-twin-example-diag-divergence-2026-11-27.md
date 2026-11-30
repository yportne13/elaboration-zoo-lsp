# 孪生引擎在 examples 上的诊断分叉（2026-11-27 R15 实测）

> 结论：`examples/typeclass_complex.typort` 的**第一条诊断**在孪生引擎上把源码偏移打成 `@ 0,0`。
> 这是**用户可见**的输出（LSP 会把诊断原样给编辑器），不是内部表示。
>
> 同时确认：3 个能被双引擎跑通的例子**判定全等**（3/3 verdict_equal），只有 1 条的诊断文本分叉。

## 1 怎么发现的

`typort check examples/*.typort`（objective 的硬门禁之一）**只走参考版**——
`src/bin/cli.rs:736` 明确写 `Backend::new_with_engine(Engine::Reference)`，注释说明「否则
`TYPORT_LSP_ENGINE=twin` 会让行为漂移」。所以那条门禁**从未验证过孪生**。

补测方法（现成的、之前没人跑）：

```powershell
$env:ENGINE_PARITY_MODES='core'; $env:ENGINE_PARITY_ONLY='examples/'
cargo test --release --test engine_parity_report -- --ignored --nocapture
```

## 2 实测结果

| 项 | 值 |
|---|---:|
| corpus 文件 | 3（examples/adder_proof、theorem_proving、typeclass_complex） |
| **verdict_equal** | **3 / 3**（判定一致） |
| twin_owned | 3 / 3 |
| diagnostics_exact_equal | 2 / 3 |
| divergent_files | **1** |
| panics | 0 |

divergent 的那条：`examples/typeclass_complex.typort` 的**系统诊断 #0**（一条 `INFORMATION`）：

```
参考版: string_concat {string_concat succ( {"Describable"[Sum("Nat" @ 549,552, [], ["zero" @ 573,577, "succ" @ 612,616], false)].describe 2}} )
孪生:   string_concat {string_concat succ( {"Describable"[Sum("Nat" @ 0,0,   [], ["zero" @ 0,0,   "succ" @ 0,0,  ], false)].describe 2}} )
```

**只有 span 数字不同，其余逐字节相同。**

## 3 为什么这是产品缺陷（不是已知偏差）

`tests/l13_fast_parity.rs` 的归一化函数会剥掉 `@ N`，因为「双实现 meta 分配序列不同」——
那说的是**测试比对**口径。但这里漏的是**渲染给用户的诊断串**：

- 孪生把 `Span` 的 `Debug` 输出直接拼进了错误/提示文本；
- 孪生的值层 Span 全零（`bump_spine_iter` 的 `export`/`v_to_ref_val` 不携带源码偏移），
- 于是用户在 LSP 里（默认孪生引擎）看到的这行是 `@ 0,0` 垃圾。

这正是 `bump_spine_iter.rs` 模块头「已知偏差 3」写的那条：

> 仅错误消息内容、不影响判定与 Ok 输出：快版错误里内嵌 Debug-Val/Tm 的名字 Span 全零

—— 但那条注释标的是「不影响判定与 Ok 输出」，而**这条 INFORMATION 是输出**。

## 4 处置建议

| 方案 | 代价 | 收益 |
|---|---|---|
| A：孪生在渲染诊断前把 Span 归一化成参考版的偏移（需值层携带 span，动 `export`/`v_to_ref_val`） | 高 | 根治 |
| B：孪生渲染时把 `@ 0,0` 摘掉（显示层兜底） | 低 | 用户不再看到垃圾，但诊断里少信息 |
| C：不动，登记 | 0 | 该条诊断在孪生下带占位 span |

**R16 补充（根因确认）**：这不是「孪生忘了填 span」，而是**值表示本身没有 span 槽**：

| | 参考版 | 孪生 |
|---|---|---|
| `Val::Sum` | `Sum(Span<SmolStr>, TmSumParams, TmSumCases, bool)` —— **带名字 span + 构造子 span 表** | `XCell::Sum { name: &'a str, params, cases: &'a [&'a str], is_trait }` —— **只有名字** |
| `Val::SumCase` | `SumCase { typ: Rc<Tm>, index, datas, is_trait }` | `XCell::SumCase { typ: V, index, datas, is_trait }` —— 无 span |

bump arena 的 `XCell` 是 packed-word 载体（`ptr|7`），每加一个 `Span` 字段都要占更多字节，
且 span 数据必须来自源码期（跨轮存活）。⇒ **诊断里出现 `@ 0,0` 是表示的必然结果**，
不是「漏填」。修它 = 给 `XCell::Sum` 加两个 span 字段 + 全仓 `export`/`v_to_ref_val` 同步
（B 级值表示改动，不是补丁）。

**本轮选 C**（不改行为），理由：① 它只在**一条** INFORMATION 上出现；② 判定的 3/3 全等；
③ 修 A 要动值层 span 传递（大）；修 B 是掩盖，与 known-diff #19 报告里「压掉 panic 等于掩盖」
同一条纪律。

## 5 复现

```powershell
cargo test --release --test engine_parity_report -- --ignored --nocapture
# 报告落在 target/engine-parity-report.json / .md
```
