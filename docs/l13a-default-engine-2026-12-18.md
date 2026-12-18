# LSP 默认引擎切到 L13a（2026-12-18）

## 改前是什么

不是 L13a。改前有三层默认：

| 入口 | 未显式设置时 |
|---|---|
| `Engine::lsp_default()`（`typort lsp` 服务端真正的默认） | `Engine::Twin`（`L13_namespace::bump_spine_iter`） |
| VS Code 扩展 desktop/CLI 宿主 `UNSET_ENGINE.cli` | `twin` |
| VS Code 扩展 web/wasm 宿主 `UNSET_ENGINE.wasm` | `reference` |

`Engine::from_env()`（`Backend::new()` 用；CLI / emit / tutorial / 测试套件）默认仍是
`Engine::Reference`，本次**没有改**：它是通用构造器，不是 LSP 默认。

## 改了什么

1. `src/lib.rs::Engine::lsp_default()`：`TYPORT_LSP_ENGINE` 未设或无法识别 → `L13a`；
   显式 `reference` / `twin`（大小写不敏感）仍然生效。映射抽成纯函数
   `lsp_engine_for_env(Option<&str>)` 并加了 `engine_default_tests::
   lsp_default_engine_is_l13a_unless_explicitly_overridden`（不改进程 env，避免并行测试竞态）。
2. VS Code 扩展 `serverActions.ts` 的 `UNSET_ENGINE`：`wasm` 与 `cli` 都改 `l13a`。
   扩展两宿主启动时总会显式传 `TYPORT_LSP_ENGINE`，所以只改 Rust 的 `lsp_default()`
   在 VS Code 里看不到效果，必须同时改这里。
3. `package.json` 的 engine 枚举说明、`vscode_extension/README.md`、`src/L13a_hybrid/README.md`、
   `Cargo.toml`/源码里的默认引擎注释同步；`tests/chain_inheritance.rs`、
   `tests/hdl042_engine_tests.rs`、`tests/l13_twin_examples_gate.rs` 里「孪生是 LSP 默认引擎」
   的旧注释/失败文案也改成「2026-12-18 前是默认，现在是可选引擎」。
4. 明确回退口：`TYPORT_LSP_ENGINE=reference|twin`，或 VS Code 设置
   `typort-hdl.cli-server.engine`（枚举值仍为 `reference` / `twin` / `l13a`）。

## 代价 / 注意

- **L13a 还没有 `package`/`import` 命名空间层**（`docs/l13a-lsp-surface-2026-12-15.md` §4、
  `docs/l13-vs-l13a-feature-gaps-2026-12-17.md`）：跨文件项目要显式选 `reference` 或 `twin`。
  这是本次切默认后最大的行为回归面。
- wasm 之前默认 `reference` 是因为 twin 的常驻状态可能撞 2 GiB 线性内存上限；L13a 是
  逐文件克隆 prelude 的 reference 血统（release 峰值实测约 150–230 MB，见
  `docs/l13a-perf-round3-2026-12-17.md`），不在那个量级，所以两个宿主一起切了。
  注意这是 Windows 原生 release 的数字，不是 wasm 实测。
- 无法识别的 `TYPORT_LSP_ENGINE` 值现在落到 L13a（默认），不再落到 twin；显式拼写
  `twin`/`reference` 才切走。

## 验证

- `cargo test --lib engine_default_tests`（新增 1 条）；
- `cargo test --lib l13a_engine_tests`（L13a 引擎既有 LSP 端到端）；
- `cargo test --test chain_inheritance`（改的只是注释/失败文案，跑一遍确认）；
- `vscode_extension/client`: `npx tsc -b`（如果本机有 node_modules）；
- 没 push，新的 Actions run 尚未发生。

