# L13 Reference 封印（2026-12-23，第一刀）

## 用户决定

> 「接下来不用管 L13，只管 L13a，把 L13 相关的东西都先封印了。」

L13 Reference（`Engine::Reference`，`src/L13_namespace` 的精化引擎）**不再维护**；
只维护 L13a（LSP 默认引擎，2026-12-18 起）。

## 这一刀封印了什么

**测试面全部封存**（Cargo feature `l13-ref`，默认 OFF）：

- `src/L13_namespace/mod.rs` 里 23 个 `#[cfg(test)] mod *_tests` → `#[cfg(all(test, feature = "l13-ref"))]`
  （原本是提交门禁的主体：602 个测试）。
- `src/lib.rs` 的 `namespace_l2_tests`（package/import 命名空间层只在参考引擎实现）。
- 17 个集成 target 整文件 `#![cfg(feature = "l13-ref")]`：
  `twin_engine_tests`、`twin_engine_bench`、`engine_parity_report`、`r1/r3/r4/r5/r7` 回归、
  `round2_engine_tests`、`hdl042_engine_tests`、`l13_twin_examples_gate`、`l13_probe_known19`、
  `p0_known_bug_pins`、`bignum_display`、`error_recovery_backend`、`hdl_completion_tests`、
  `completion_handler_tests`（成员/import 补全只在参考版实现）。
- `tests/l13a_nat_param_freeze_extra_tests.rs` 的 Bits 链断言随 typed core 升级（见下）。

**门禁改口径**：`tools/gate_l13.sh` / `tools/gate_l13.ps1` 不再跑 `--lib L13_namespace::` 和
`hdl042`；改为一条 `cargo test --tests`（全部集成 target，封存件编译成空 crate 不计数），
下限 `GATE_MIN_TESTS` / `-MinTests`（默认 150）。

## 这一刀**没有**封印什么（以及为什么）

引擎代码仍默认编译：`src/L13_namespace` 同时是 **Backend/LSP 的共享管道**
（parser、prelude 表、观察面、诊断、`Backend::process_file` 的部分路径），`Engine::Reference`
与 `typort check` / `typort build` 仍可用。

实测把引擎级也 cfg 掉会立刻暴露一个**运行期 bug**：`Backend` 默认引擎切到 L13a 后，
`typort build` 在**平凡模块**（`y := a`）上就 `lvl2ix: Lvl(0) out of range` panic
（`src/L13a_hybrid/mod.rs:823`）——和 `docs/l13-dangling-typed-struct.md` 记的
def 边界不重化已解 meta 是同一族。**先修这个再看引擎级封印**。

## 顺带修的 L13a 侧回归

`tests/l13a_nat_param_freeze_extra_tests.rs::casts_and_uint_sint_bits_chains_keep_the_instantiated_width`
原本钉的是「Bits 的 `^ & | ^` 链是 4 个 legacy `Expr::binary`」。reduction/Bits 切片把这条链变成
typed core（`eUBin` + `eBitsLit`，宽度全为 16），于是断言更新为**更强的**形状：
`0 legacy binary`、`ubXor×2 / ubAnd×1 / ubOr×1`、`hBits(16)` + `[16]×4`。

## 环境注意（Windows / 本机）

`.cargo/config.toml` 给 MSVC target 加 `-C link-arg=/STACK:67108864`，rustc 因此**按名字调用**
`link.exe`；本机 PATH 上 `C:\Users\...\git-2.53.0\usr\bin\link.exe`（GNU coreutils）排在前面，
于是链接报 `link: extra operand`。修法：显式给 cargo 设

```powershell
$env:CARGO_TARGET_X86_64_PC_WINDOWS_MSVC_LINKER='C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Tools\MSVC\14.44.35207\bin\Hostx64\x64\link.exe'
```

（任何需要重新链接的 `cargo build/test` 都要设；此前门禁能过只是因为目标恰好是缓存的）。

## 复核方式

```text
cargo test --lib                                   # L13a + L06–L12 血统（1076 passed / 13 ignored）
cargo test` --tests                                # 集成面（封存件为空 crate）
cargo test --features l13-ref --lib L13_namespace:: # 打开封印复核参考版（602 items）
```

## 2026-12-26：prelude **内容**也封印（快照机制）

第一刀封印的是**测试面**与门禁口径；引擎代码与 prelude 仍共用，于是 L13a 侧的每一次 prelude 演进都会被封印的
参考引擎重新精化一遍。到 2026-12-26（存储切片 Stage A/B + 宽度签名之后）实测：

| 观测 | 修前 | 修后（prelude 快照） |
|---|---|---|
| `typort check <trivial>`（参考引擎，装 HDL prelude） | >1500 s 仍未返回（一次 2199 s） | ~1 s（快照后实测 82 s → 见下方说明） |
| 单条 classic lib 测试（`L13_namespace::debug_test::let_binder_with_type`） | 575 s | 与其余测试同秒级 |
| `cargo test --lib` 全量 | 挂死/6 CPU-小时 | **1092 passed / 0 failed / 13 ignored，125 s** |

处置：`src/L13_namespace/mod.rs` 的 `PRELUDE_HDL` 改为装载 `src/prelude/hdl_sealed/`（21 个文件，
由 `git show 4d277fad:src/prelude/hdl/<name>.typort` 生成，即**存储 Stage A 之前的最后一刀**）。
L13a 的 prelude（`src/L13a_hybrid/prelude.rs`）继续指向 `src/prelude/hdl/` 活文件。

约定：
- `hdl_sealed/` **不再更新**（它就是封印的一部分，和封印的测试面同口径）；
- 只有**重新开启 Reference 维护**时才同步，并在本文档记录原因与实测；
- 新增/修改 prelude 后，必须确认 `cargo test --lib` 里参考引擎相关测试仍快（>2 分钟即视为退化）；
- 该快照只影响参考引擎/`typort check --engine reference` 与 classic 测试；L13a、`typort build`（默认 L13a）、
  LSP 全部走活 prelude，行为不变。

未解决（诚实记录）：为什么参考引擎精化现代 prelude 会从 ~1 s 退化到 >1500 s，尚未定位到具体构造（探针受限，
profiling 通道 `FUNC_PROF.force_shape` 在 `Val::VSub` 上自身越界 panic）。本刀是**工程处置**（封印内容）而非
根因修复；若将来重开 Reference，第一步应是补全 `force_shape` 数组并按文件/按 decl 定位该退化。
