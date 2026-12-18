# L13a LSP 观察面现状（2026-12-15）

> 2026-12-18 更新：canonical quickfix 已移植并接入（`docs/l13a-canonical-quickfix-2026-12-18.md`）；
> 下文「quickfix/canonical 未接」等是 12-15 当时的状态。

> 范围：**引擎侧 LSP 观察面**（`surface.rs` / `observe.rs` / 观察 push 站点 /
> prelude 观察入口 / 公开 API）。产品 LSP 服务器现已可通过
> `Engine::L13a` / `TYPORT_LSP_ENGINE=l13a`（扩展设置
> `typort-hdl.cli-server.engine = "l13a"`）整机切到 L13a；接线实现与扩展开关
> 见文末「2026-12-15 续：L13a 引擎接入 LSP」。

## 0. 结论

- 补齐前：L13a 的观察面停留在 **L07/L12 血统**——只有 def/use/local/构造子
  使用处 hover、def 返回类型 / 洞 inlay、enum 限定补全与 Sum 参数补全；缺
  L13 已有的模式构造子/模式变量 hover、成员字段 hover、struct/class 字段
  补全、trait 方法 hover/补全、let 绑定名 hover 与无注解 inlay、元组元素
  hover、限定构造子 hover；公开 API 也只有 `run_with_surface*` 与
  `check_with_surface`，没有 L13 的单通道快照 / 查询口径 / 清表入口；也没有
  「带 prelude 的观察面」入口。
- 补齐后：上述 **L13 引擎侧观察面已对齐**，并在字面量 hover、洞 inlay、
  prelude 段渲染成本控制等方面保持/优于 L13；新增 14 条 `lsp_tests` 回归。
- 未对齐项（诚实清单，§4）：`src/lib.rs` 仍把 L13_namespace 写成唯一 LSP
  引擎；L13a 没有 `package`/`import` 命名空间层，因此跨文件
  references/rename/goto 与 namespace 补全无从提供；L13a 孪生
  （`bump_spine_iter`，`l12-twin` 门控）没有观察表；LSP 面板层
  （doc comment、定义面板、quickfix/canonical）仍在 `src/lib.rs`。

## 1. 本轮补齐的观察面缺口

| 能力 | 补齐前（L13a） | 补齐后（对齐 L13） | 落点 |
|---|---|---|---|
| 模式构造子 hover | 无 | 模式 token → 构造子声明（无参给构造子值、参数化给 Π 签名） | `pattern_match.rs` `walk_con` |
| 模式变量定义处 hover | 无 | 绑定 token → 自身 span，类型 = 匹配类型 | `pattern_match.rs` 各 Bind 分支 |
| let 绑定名 hover | 无 | 定义处/使用处均指向 let 名 token | `elaboration.rs` `check`/`infer_expr` Raw::Let |
| 无注解 let inlay | 无 | 推断值类型 `: T`（锚点 = 绑定名尾） | 同上（用 `va` 类型槽，不是值 `vt`） |
| 限定构造子 hover | 无 | `Enum.case` 整段 + 成员 token 两条条目 | `elaboration.rs` Raw::Obj 限定臂 |
| 成员字段 hover | 无 | `p.x` 的成员 token → 字段声明（Sum 参数、struct/class 构造子字段、SumCase 字段） | `member_candidates` + Obj 三臂 |
| struct/class 字段补全 | 只补 Sum 参数 | 从单构造子 `.mk` 的 Π 链取出字段名（含隐式参数实例化） | `member_candidates` |
| 限定补全成员名 | `Point.mk` 作为候选 | 去前缀后给 `mk`（`Point.` 后补 `mk`） | Raw::Obj 限定臂 |
| trait 方法使用处 hover | 无 | 指向 trait 方法声明；渲染声明签名（`(this: Self) → …`） | `trait_wrap` + `render_trait_method_type` |
| impl 方法名 hover | 无 | 指向 trait 方法声明；渲染 impl 侧签名 | `elaboration.rs` ImplDecl |
| trait/inherent 方法补全 | 无 | 接收者可匹配的 trait 方法（含 `$inherent$`） | `trait_wrap` 入口 |
| 元组元素 hover | 无 | `(e0, e1)` 每个元素一条（类型 = 该位 Π 域），最窄条目获胜 | `elaboration.rs` `is_tuple_mk_head` + App |
| 单通道公开 API | 无（只有内部 `surface()`） | `lsp_hover` / `lsp_completion` / `lsp_inlay` / `lsp_surface` / `set_surface_query` / `println_spans` / `clear_observation_tables` / pub `hover_entry_at` | `observe.rs` |
| prelude 观察入口 | 无 | `run_with_core_prelude_surface` / `run_with_full_prelude_surface` / `check_with_core_prelude_surface` / `check_with_full_prelude_surface` / `run_with_list_surface` / `check_with_list_surface` | `prelude.rs` |

保持 L13a 既有强项（L13 未必有/口径更好）：字符串字面量 hover、洞 inlay
（L13 参考版在该形态上会报未解 meta）、`println_spans` 带渲染串、
`check_issues` 带 decl 下标。

## 2. 观察面契约

- 默认 `run` / `run_with_*_prelude` 不开采集：`lsp_collect=false`，逐字节输出不变、
  零渲染成本。
- `run_with_surface*` / `check_with_surface` / prelude 面入口打开采集；快照
  `LspSurface` 只含 owned 值（`Span<()>` + `String`），不携带 live Val。
- prelude 面入口的装载段把 hover/inlay 查询设成永不命中的哨兵（只记 decl 定位旁表），
  装载后 `clear_observation_tables` + 清 println/check_issues，再切回调用方查询——
  用户快照不含 prelude 条目，但用户对 prelude 定义的使用处 hover 仍有 def_span
  与正确类型。
- `clear_observation_tables` 清 hover/completion/inlay/decl_shapes/ctor_pretty；
  保留 decl 旁表（decl_spans/decl_pretty）与 println/check_issues/failed_decls。

## 3. 测试

```powershell
cargo test --features l13a --lib L13a_hybrid::lsp_tests   # 14 passed
cargo test --features l13a --lib                          # 1453 passed / 0 failed / 19 ignored
cargo test --features twins,l13a --lib L13a_hybrid::lsp_tests  # 14 passed
```

14 条：默认 run 不变 + 快照、查询口径惰性过滤、公开 API 镜像、模式构造子/模式
变量 hover、限定构造子 hover/补全、struct 字段 hover/补全、trait 方法 hover/
补全/impl hover（含 impl 头 trait 名不回指自身）、let 绑定名 hover 与无注解
inlay、元组元素 hover、failed_decls 通道、check_issues 通道、core prelude 观察
面（cross-prelude hover + 继续型错误通道）、full prelude（HDL `UInt`）观察面。

## 4. 已知边界（未做，留给后续 LSP 接线）

1. ~~**产品 LSP 服务器未切换引擎**~~ → **已接为可选引擎**（2026-12-15 续）：
   `Engine::L13a` 已接入 `src/lib.rs` 的 prelude/解析/精化/诊断/hover/
   completion/inlay/goto/references/rename/expandMacro 路由，并由扩展设置
   `typort-hdl.cli-server.engine`（枚举值 `l13a`）和 `TYPORT_LSP_ENGINE=l13a`
   切换。（2026-12-18 更新：默认已改为 L13a，见 docs/l13a-default-engine-2026-12-18.md；
   上面是 12-15 时的状态。）
2. **跨文件 / 命名空间类 LSP 特性**：references/rename/goto 跨文件、import
   别名、namespace 方法补全依赖 L13 的 package/import；L13a 语言面缺此层。
   单文件内的 references/rename/goto 与跨 prelude 的 def_span 已工作，但
   `package`/`import` 文件不能被 L13a 解析（选 l13a 引擎时按 parse/诊断报错，
   不会静默回退到 L13 引擎）。
3. **孪生引擎观察面**：L13a twin（`bump_spine_iter`，`l12-twin` 门控）在
   本仓本来就没有 hover/completion/inlay push 表（与 L13 twin 不同）；本轮
   未补，且 L13a twin 与参考版的转换语义同步仍是既有债务。
4. **LSP 面板与服务器层特性**：doc comment 渲染、定义面板、quickfix/canonical
   重试、formatting、code action、跨文件宏导出等都住在 `src/lib.rs` /
   L13_namespace 的 decl 表上；L13a 侧没有对应接线。
5. **hover 渲染缓存**：L13a 使用 `decl_pretty` 与 `ctor_pretty`；prelude 观察
   入口在装载期不为 prelude def 渲染 `decl_pretty`（用哨兵查询换性能），因此
   用户使用 prelude def 的 hover 走实时渲染（语义正确，少一次缓存命中）。


---

## 2026-12-15 续：L13a 引擎接入 LSP + 插件开关

### 1. 后端接线（`src/lib.rs`）

- `Engine::L13a`：`Engine::lsp_default()` / `from_env()` 识别
  `TYPORT_LSP_ENGINE=l13a`。（2026-12-18 更新：`lsp_default` 与扩展两宿主默认已
  改为 L13a；`from_env` 未动，仍默认 reference。）
- `L13a_hybrid` 模块改为随 lib 常编译（不再要求 `--features l13a` 才进产品）；
  Cargo feature `l13a` 只保留给 `bin/l13a` 判定矩阵入口。
- 常驻 prelude：`L13a_hybrid::prelude::load_prelude_state(include_hdl)` 线程局部
  缓存；每次文件分析克隆 `Infer`/`Cxt`（新增 `Clone for Infer`，保留
  decl 旁表、清空观察/临时状态），用户轮从干净观察面开始。builtin 文档按
  `prelude_files` 同序注册（path_id 0.. 与装载器 file_id 一致）。
- `L13aFileSnapshot`（owned hover/completion/inlay + def 名旁表）接入：
  `hover_entry_owned` / `with_hover_entries` / `with_inlay_entries` /
  `with_completion_entries` / `completion_entries_owned` /
  `inlay_entries_owned` / `all_hover_tables_owned` / `hover_at` 全部按
  引擎分派；L13a hover 定义面板用 decl 旁表 + 类型串（locals 仍只给类型）。
- 诊断：L13a 解析/精化错误（带 span）+ `check_issues` 警告 + `println`
  INFORMATION；失败 decl 记 `failed_decls` 后继续；逐 decl `catch_unwind`
  把内部 panic 转成显式 ERROR 诊断并跳过剩余 decl（不让 LSP 进程崩溃）。
- 宏：`parser_with_macros_full` 返回 `(Result<Decls, ParseError>, exports,
  expansions)`，L13a 引擎把 expansions 转成 `MacroExpansionInfo` 进
  `macro_expansion_map`（expandMacro / goto-macro 可用）；prelude + 打开文件的
  导出宏并入 `l13a_macros`。
- 引用/重命名走同一 `all_hover_tables_owned`，故单文件与跨 prelude 的
  def_span 可用；`remove_file` 在 L13a 下清理 snapshot / 宏展开 / quickfix /
  type_map。

### 2. 扩展开关（`vscode_extension`）

- `package.json`：`typort-hdl.cli-server.engine` 枚举增加 `l13a`，含说明
  （package/import 暂不支持，跨文件项目请用 reference/twin）。
- `serverActions.ts`：`Engine = 'reference' | 'twin' | 'l13a'`；
  `readEngine` 识别 `l13a`（不再把非 twin 一律降级成 reference）；切引擎
  quick pick 增加「L13a」项。
- `extension.ts`：状态栏/工具提示的 `engineTag` 增加 `L13a`；CLI/desktop 与
  wasm 两条启动路径都通过 `TYPORT_LSP_ENGINE` 透传给服务端。

### 3. 验证

```powershell
cargo test --lib l13a_engine_tests                      # 3 passed（core/full prelude）
cargo test --features l13a --lib L13a_hybrid::lsp_tests # 14 passed
cargo test --lib                                        # 1456 passed / 0 failed / 19 ignored
```
