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
