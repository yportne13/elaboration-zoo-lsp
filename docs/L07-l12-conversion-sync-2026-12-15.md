# 转换与 meta 闭合修复回灌 L07–L12（2026-12-15）

> 上游推导与验证见 [L13a-status-2026-12-15.md](L13a-status-2026-12-15.md)。
> 本轮把 L13a 上验证通过、且对继承链同样成立的**两套通用机制**同步回
> L07–L12 的参考实现；L13a 自身的三条提交已在 `e76a2b90` / `0ca478ca` /
> `c2341fc1` 落库。

## 1. 回灌内容

| 机制 | 落点（每层相同） | 说明 |
|---|---|---|
| meta 类型只对 Bind 闭合 | `mod.rs`：`CloseLocal`、`close_tm_to_binds`、`close_meta_ty`、`fresh_meta` | 不再把整个 `Locals` 的 `Define` 右端项重新包成 `Tm::Let` 在求解时重放；引用到局部定义时才按其旧上下文重映射并内联；无法表示时回退旧 `close_ty` |
| 递归定义在中性参数上保留调用身份 | `mod.rs`：`self_ref_decl` / `closure_self_ref` / `tm_refs_decl`、`force` 的 `Val::Decl` 臂、`simpl_decl` | 展开结果若只是卡住 `Match` 就返回 `Decl(name, spine)`；构造子头的计算照常归约；`simpl_decl` 只冻结自引用递归 def |
| 转换态按需 δ + 模式特化不可逆守卫 | `unification.rs`：unify 入口 `Decl×Match` 一步展开（仅 `spec=None`）；同名递归 `Decl` 在 `spec Some` 只按转换比 spine；`Match×Match` 的 scrutinee/分支/pending 子比较传 `None` | `f x = f y` / `match x = match y` 不再通过解刚性变量伪造精化 |
| 常量 case 树 sound 捷径 | `unification.rs`：scrutinee 不可转换时，两套互不相交 fresh rigid 下比较分支，失败回滚 meta 快照 | 接受真正与 scrutinee 无关的常量 case 树；拒绝依赖 scrutinee 的恒等 case 树 |
| 预算与回归测试 | `mod.rs`：`MATCH_CMP_BUDGET 64 → 256`；各层 `tests.rs` 新增 `test_match_comparison_does_not_solve_scrutinee` | 预算耗尽仍记 `Undecided`；L07 保留其 `lossy_readback` / `arm_cxt` 加固与分支比较传入 `None` |

涉及层：`L07_sum_type`、`L08_product_type`、`L09_mltt`、`L10_typeclass`、
`L11_macro`、`L12_canonical`（每层 `mod.rs` / `unification.rs` / `tests.rs`）。

## 2. 没有回灌的范围（明确边界）

- **L13_namespace（参考产品层）**：载体与 L07–L12 不同（`update_cxt` 精化、原生
  `Val::Nat`、`Call` 节点、墙钟预算），两套机制的对应点不成立；L13 本来就能跑
  全部 32 个 examples，本次保持不动。
- **L05_pruning / L06_string**：已有「全 Define 且 env-independent 时跳过
  `close_ty` 物化」的等价快捷；没有 L07+ 的卡住 match / 递归转换路径，未改。
- **L13a 与各层孪生引擎**：孪生按既有策略默认封印（`lNN-twin`），本次只同步
  参考实现；L13a 孪生此前仅补了 `Instance.full_arguments` 编译修复，新转换语义
  尚未同步到孪生。L13b 为冻结备份，不动。

## 3. 验证

```powershell
# 各层
cargo test --lib L07_sum_type::
cargo test --lib L08_product_type::
...
cargo test --lib L12_canonical::

# 全部默认特性
cargo test --lib

# L13a 全量
cargo test --features l13a --lib
```

| 套件 | 结果 |
|---|---|
| L07 / L08 / L09 / L10 / L11 / L12 层内测试 | 75 / 85 / 85 / 88 / 90 / 90 passed |
| `cargo test --lib`（默认特性） | **1286 passed / 0 failed / 13 ignored** |
| `cargo test --features l13a --lib` | **1439 passed / 0 failed / 19 ignored** |
| `cargo test --features twins,l13a --lib` | **1450 passed / 0 failed / 19 ignored** |

继承账本 `docs/inheritance/*.tsv` 保持既有快照；静态阈值、allow 登记与 liveness
检查通过。说明：现存账本本身落后于既有 L07/L08 代码演进（在本次回灌前的 HEAD
上重跑 `inherit_audit.py` 已得 L07→L08 `line_keep=0.9341 < 0.94`；回灌后为
`0.9353`，未继续退化）。因此本次未把重生成账本混进提交，避免修改验收口径。
