# L13a：match 分支体多错误汇总（2026-12-17）

> 对齐 L13 的 `accumulated_errors` 口径：一个 match 的多个分支体都有错时，
> 全部报出来（LSP 各一条独立诊断），不再在第一条错误处停。

## 现象 / 之前

`Compiler::compile(&mut self, ...) -> Result<(), Error>`（`src/L13a_hybrid/pattern_match.rs:152`）
逐臂走查后对分支体 `let tm = tm?;`（:269）。只要某一臂 walk / 特化 / 分支体
检查失败，就 `?` 直接返回，后面的臂不再检查；上层只看到一个 Error。
L13 的 `compile` 返回 `Result<Vec<Warning>, Vec<Error>>`，把同次 match 的
错误全部收集，caller 取首条 Err、其余进 `Infer::accumulated_errors`，lib.rs
逐条成独立 Diagnostic。

## 实现（逐步）

1. `Infer.accumulated_errors: Vec<Error>`（mod.rs，`new()` 空、`Clone` 清空——重置
   口径与 L13 一致，逐文件/逐轮 ephemeral）。
2. `Compiler.arm_errors: Vec<Error>`：走查/特化失败与分支体检查失败都
   `push` 进来，**不再提前 return**：
   - `match walked { Err(e) => { pending_pos.clear(); arm_errors.push(e); }, Ok(...) => ... }`
     （原 `match walked?`）；
   - 分支体 `infer.check(...)` 的 `Err(e)` 也 push；只有在 `Ok` 时才
     `self.pats.push((detail, tm))` 和 `shadowed = true`（与 L13 的 `continue` 前
     置等价：失败的 catch-all 臂不再遮蔽后面的臂）。
   - 臂边界原有的 `self.sub = sub_snap; self.solvable = solvable_snap; cur_path.clear()`
     现在对失败臂也照常执行（多错继续扫描必须保持 σ/可解集回滚）。
3. `compile` 末尾：若 `arm_errors` 非空，按顺序取首条 `Err(first)`，
   其余 `infer.accumulated_errors.extend(...)` 并立即返回（不在有臂级错误时做
   嵌套覆盖探测——L13 也是错误优先、覆盖 warning 不叠加）。无臂级错误时，
   既有的结构错误（覆盖缺失/不可达/无法判定）路径与文案不变。
4. `src/lib.rs elaborate_l13a`：每 decl 处理完（含 Err 路径），
   `for e in infer.accumulated_errors.drain(..) { err_items.push((e.0, e.1.or(fallback), ERROR)) }`；
   于是首条 + 其余各成独立诊断。`run` 仍返回首条 Err（同 L13）、
   `check_with_surface` 的 `Option<Error>` 形态不变。

## 为什么不改结构错误路径

L13a 的 `Compiler.errors: Vec<String>`（覆盖缺失 / 分支不可达 / 无法判定）原来
就收集成一条多行 `Error(errors.join("\n"), first_span)`。本轮只把**臂级**
（walk / 特化 / 分支体）错误拆成 `Vec<Error>`，不改结构错误文案和顺序，
避免改变既有诊断文本与测试期望。若有臂级错误，按 L13 的规则跳过嵌套覆盖
探测（原实现同样在第一个臂级错误处早退，嵌套探测不会跑）。

## 回归

- `L13a_hybrid::tests::test_match_branch_body_errors_are_accumulated`：两个分支
  体都返回 String（Nat 期望）——首条 Err 含 `can't unify`，`accumulated_errors`
  恰 1 条且也含 `can't unify`；两条错误 span 各自的 start/end 不同。
- `l13a_engine_tests::l13a_engine_match_branch_errors_are_all_reported`：通过
  `Backend`（`Engine::L13a`）`process_file` 后，同一个 match 的 2 条 ERROR
  诊断都发布，range 不同。
- `cargo test --features l13a --lib` → **1519 passed / 0 failed / 19 ignored**
  （原 1517 → 加 2 条新测试）。
- `probe_all_examples_full_prelude` → 32/32 passed（无回归）。
