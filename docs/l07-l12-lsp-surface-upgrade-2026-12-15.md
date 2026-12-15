# L07–L12 LSP 观察面对齐 L13a（2026-12-15）

> 背景：L13a 的观察面升级（模式构造子/模式变量 hover、成员字段 hover 与
> struct 字段补全、限定构造子 hover、trait 方法 hover/补全、impl 方法名
> hover、let 绑定名 hover/无注解 inlay、公开单通道 API）已回灌到 L07–L12
> 六个参考层；各层按自己的语言面逐项平移（无 struct/trait 的层不造对应
> 语法，只补该层已有的形态）。

## 1. 共同升级（L07–L12）

- `observe.rs`：新增公开 `lsp_hover` / `lsp_completion` / `lsp_inlay` /
  `lsp_surface` / `set_surface_query` / `println_spans` /
  `clear_observation_tables` / pub `hover_entry_at`；`note_failed_decl` 公开。
- `surface.rs`：`failed_decl_names` 公开。
- `pattern_match.rs`：模式构造子 hover（无参构造子给值、参数化给 Π 签名，
  def_span 指向 enum case 声明）+ 模式变量绑定处 hover。
- `elaboration.rs`：
  - `let` 绑定名定义处 hover；无注解 `let` 的推断类型 inlay（类型槽 `va`）；
  - 限定构造子 `E.c` 的 hover（成员名 + 整段 span 两条）+ 补全成员名去前缀
    （`Point.mk` 在 `Point.` 后只补 `mk`）；
  - `member_candidates`：Sum 索引参数 / 单构造子 `.mk` 构造子字段 /
    SumCase 字段统一供字段 hover 与 completion；
  - Sum/SumCase 字段命中处补字段定义 hover（def_span 指向构造子绑定器）。

## 2. 按层增量

| 层 | 额外覆盖 |
|---|---|
| L07_sum_type | 共同升级（无 struct/trait 语法，不造伪字段） |
| L08_product_type | struct 字段 hover + 成员补全（`p.x` / `p.` 候选 x,y） |
| L09_mltt | 同 L08（Type N 宇宙下不变） |
| L10_typeclass | + trait 方法使用处 hover（声明签名）、impl 方法名 hover（指向 trait 方法）、trait/inherent 方法补全（`Typ` 世界加 `Synth::receiver_match_count`）；合成实例 def 用 empty_span 防 jump-to-self |
| L11_macro | 同 L10 |
| L12_canonical | 同 L10（`Val` 世界 `Synth::receiver_match_count`；`Val::Lam` 构造子 hover 口径） |

## 3. 测试

每个 `tests/lNN_lsp_surface.rs` 增补 `lsp_surface_upgraded_features`：
模式构造子/模式变量 hover、限定构造子 hover/补全、let 绑定名 hover 与无注解
inlay；L08+ 加 struct 字段 hover/补全；L10+ 加 trait 方法 hover（use/impl）与
补全。全部通过：

```powershell
cargo test --test l07_lsp_surface --test l08_lsp_surface --test l09_lsp_surface \
           --test l10_lsp_surface --test l11_lsp_surface --test l12_lsp_surface \
           lsp_surface_upgraded_features
```

既有 `tests/lNN_lsp_surface.rs` 的全部基线用例保持通过。

## 4. 边界

L07–L12 仍是无 prelude 的参考层（prelude 观察入口只在 L13a 上提供）；
L07–L12 孪生引擎（`bump_spine_iter`）的观察表是既有债务，不在本轮回灌范围。
