# L13a Nat 参数冻结：方案 A 实现与验证（完成）

> 2026-12-21 · worktree `F:\projects\hermes\ezl-natfix`（branch `natfix`，HEAD `d97c0df6`，**未 commit**）
> 任务 `task-3`。根因/复现见同目录 `l13a-nat-param-freeze-analysis.md` / `-repro.md`。

## 0. 结果

- `cargo test --test l13a_nat_param_freeze_tests` → **5 passed / 0 failed**（4 条原失败转绿 + golden 保持）。
- 16 个 L13a 回归 suite → **全部 ok，0 failed**（28 tests 逐条见 §5）。
- `cargo test --lib L13a` → **210 passed; 0 failed; 6 ignored**。
- `cargo test --lib registers_example_full_prelude` → ok（07-registers 恢复 127 行）。

## 1. 最终改动（文件 + 函数）

### 1.1 `src/L13a_hybrid/mod.rs`

- `TraitMetaInfo { goal: VTy, scope: CxtScope, template: Option<Vec<(Lvl, usize)>> }`（`MetaEntry` 旁）：
  trait 期望 meta 的创建处**原 trait Sum goal**（`solve_trait` 要按 `Val::Sum` 头判形，
  不能用闭合后的 Π 型代替）+ 创建处局部作用域快照 + 解模板。
- `Infer.trait_meta: Vec<Option<TraitMetaInfo>>`，与 `meta` 下标对齐：`new_meta` push None、
  `meta_restore` truncate、`Clone` clone；`elaboration.rs` 的 raw-apply 回滚点也同步 truncate。
- `fresh_meta`：trait 分支即时 `solve_trait` 尝试保留；失败后**不再 `Tm::Meta(m)`**，与普通 meta
  同路：`quote(a, cxt.lvl) → close_meta_ty → new_meta(eval(closed)) →
  Tm::AppPruning(Meta(m), cxt.pruning)`；并写 `trait_meta[m] = { goal, scope, template: None }`。
- `trait_template_apply` + `subst_lvls_once` / `subst_sp_once` / `subst_env_once`：
  **不 force** 的模板代入。出现处 spine → map = 创建处 Lvl→spine 值；把 `Solved` 里的
  创建处 open val 的 free Rigid 一次性替换成当前 spine 值（β 的 simultaneous 代入）。
- `force` 的 `Val::Flex(m, sp)` 已解支路：若该 meta 有 template → `trait_template_apply`，
  否则走原来的 `v_app_sp`（普通闭 λ 解）。
- `eval` 的 `Tm::AppPruning(t, pr)`：若 `t = Tm::Meta(m)` 且 m 有 template，则先用
  `v_app_pruning(env, Flex(m, []), pr)` 取出现点 spine，再 `trait_template_apply`；
  普通 meta 照旧。`v_meta` 不改（模板 open val 直接返回，由上面两条路径消费）。
- `solve_abs` 仍保留（普通合一 + trait 的 nonlinear 回退）。

### 1.2 `src/L13a_hybrid/unification.rs`

- 抽 `solve_abs(decl, m, pren, prune_non_linear, mty, rhs)`：`solve_with_pren` 的后半
  （prune_ty → occ=Some(m) → rename → lams → eval → `Solved(闭 λ, mty)`）两处共用。
- `solve_multi_trait`：pending 改 idx + 每轮重读 `self.meta[idx]`（已解 ⇒ continue，不覆盖递归解）；
  - 有 `trait_meta` 的 meta：`cxt.with_saved_scope(info.scope)` 作 cxt、传**原 Sum goal** 调
    `solve_trait`；成功后 `solve_trait_meta`；
  - 无侧表的 meta：保留旧路径（`solve_trait(cxt, ty)` 成功即 `Solved(val, ty)`）——A 之后
    fresh_meta 不再造裸 Sum 的 Unsolved，这一路通常立刻 `Ok(None)`。
- 新增 `solve_trait_meta`：
  1. 创建处 env 下 eval `AppPruning(Meta(m), scope.pruning)` 得 `Val::Flex(m, sp)`（即出现点
     spine，`v_app_pruning` 同口径，不另造映射）；
  2. `invert(decl, scope.lvl, spine)` → `(pren, prune_non_linear)`；
  3. **normal 情形**：不 rename/quote，`template = pren.ren 的 (Lvl→dom 下标) 表`（按 level 排序），
     `overwrite_meta(m, Solved(val /*创建处 open val*/, mty))`；
  4. **prune_non_linear Some 的罕见情形**：回退 `solve_abs`（rename→lams→eval 闭 λ，见 §4 风险）。

### 1.3 `src/L13a_hybrid/cxt.rs`

- `CxtScope { env, lvl, locals, pruning }` + `Cxt::scope_snapshot()` + `Cxt::with_saved_scope(&scope)`。
  **不存 decl**：`Cxt.decl` 是共享 `Rc<Decls>`，长期留在 meta 表会让 `decl_insert_mut` 的
  `Rc::make_mut` 退化为每个 def 深拷整表；求解时用当前 cxt 的 decl/名字表重挂创建处 scope。

### 1.4 `src/L13a_hybrid/elaboration.rs`

- raw-apply 回滚点 `self.meta.truncate(meta_before)` 同步 `trait_meta.truncate(meta_before)`。

## 2. 正确性（不变量 / 为什么是根治）

- 所有 meta（含 trait 期望）的 `MetaEntry::Unsolved(ty)` 都是创建处局部望远镜的闭 Π：
  `fresh_meta` 对 trait 目标也走 `close_meta_ty`，出现处一律 `AppPruning(Meta(m), cxt.pruning)`
  ——「没有 spine 的裸 meta」不存在了。
- trait meta 的原 Sum goal 与创建处作用域在侧表：`solve_trait` 的形判（`Val::Sum`）不受闭合 Π
  影响；实例在**创建处 env** 里 eval（`with_saved_scope`），不再拿当前（可能 lvl=0）的 cxt 求值。
- trait 成功解 = 「创建处 open val（以创建处 Bind 的 Rigid 为自由变量）+ (Lvl→spine 下标) 模板」
  或（非线性回退）闭 λ；两者在出现点都按同一条 spine 还原：
  标准 o 值 = 闭 λ 施加 spine（β） == 模板的 `subst_lvls_once(map, val)`。
- 因此「定义处 Rigid 原样冻结在 `Solved` 里、调用点空 spine 原样返回」按构造不可能；不是对
  UInt/Nat 的特判。
- 模板的 `(Lvl→spine 下标)` 来自 `invert` 的 `ren`（`ren.insert(x.0, dom)`，dom=0 是 spine tail=最外层 λ），
  与 `solve_with_pren` 的 rename 用同一套下标；spine 短/长不匹配时 `vs.get(idx)` 得 None（返回
  None → 调用方走 v_app_sp；当前不会发生，只是防御）。

## 3. 关键试错记录（为什么最终不是「rename→lams→eval」）

1. 第一版方案 A（闭 Π + AppPruning + `solve_abs(rename→lams→eval)`）让 4 条原失败变绿，
   但引发新回归：固定宽度 regNext 也丢 reg；`07-registers` 101/127 行；
   `registers_example_full_prelude` 失败；`parameterized_width_operators...` stack overflow。
2. 差分（baseline copy vs 修复版，同源 p7 probe）：trait 解与基线 val quote **逐字节一致**
   （fixed 解去 λbn 壳 == baseline val，len 12533）；spine/scope 正确（scope 9 locals 唯一 Bind=bn，
   spine=[Rigid(0)]；解 body 不用该 Var）。
3. evalwatch：修复版真实 `m.create` 调用 per-group `newUIntRegNamed` 的 eval 从 20→15（-5），
   createSignalExpr 522→516；即 **`mkReg` 方法体没被重新求值**，但它返回的 zz_expr 又是对的。
4. 根因：`rename(val)` 的 `Val::Lam` 臂会 `closure_apply(closure, vvar(cod))` 递归 rename 体 ——
   **在求解那一刻就 force 了字典方法体**（mkReg 内的 `createSignalExpr`→`change_mutable` 副作用在
   check 期提前执行；之后 `Solved` 里存的是 eval 后的规范 quote Tm，实际调用时 `newUIntRegNamed` 已
   被 δ 内联，`Tm::Decl` 不再出现 → 副作用不再发生）。
5. 改成模板（open val + level→spine 映射）后，先用 `Subst`/`frcs` 做 level 替换 →
   `parameterized_width_operators` stack overflow：`Subst::lookup_hit` 对「解值提到任一被解 level」
   会再包 VSub 递归重写；spine 值常含被映射 level 的刚性（同层调用点）→ 无限递归（tpl-watch:
   6332 次 apply 中 3318 次 self-mention）。
6. 最终：手写**一次性（simultaneous）level 替换** `subst_lvls_once`（不重写被换入值，闭包只替 env；
   Rigid 命中时如带 spine 则 v_app 施加 spine；Match 的 scrutinee/pending 替、分支 Tm 不动）。
   之后 stack overflow 消失，所有 suite 绿。

## 4. 剩余风险 / 注意

- **prune_non_linear Some 的回退**仍走 `solve_abs`（rename→lams→eval，会 force 字典方法体）；
  正常 trait 字典的 spine 都是线性 Bind（invert 中全 rigid 且唯一），此路极少见。若出现同类
  副作用回归，优先查这里（可把模板扩成带 `None`/sentinel 槽的映射）。
- `MetaEntry::Unsolved` 类型从 trait Sum 变 Π 的所有消费方已 audit：`solve_multi_trait`（侧表
  goal）、`first_unsolved_hole_meta...`（显示）、`prune_ty`（吃 Π）、`check_universe`（显示错文案）、
  `observe` 只判 Unsolved 变体。其它读点无 shape 依赖。
- 模板只按 `pren.ren`（invert 的 ren 键是 u32 level 原始值）；去重/nonlinear 走回退。
- 性能：模板替换每次 force/eval 出现点做一次 subst（含浅层 Val clone）；未做基准。原来若
  走闭 λ 也会有类似成本；warm suite 时间与基线同量级（16 suite 全过，未比对时长）。
- 旁表内存：trait_meta/trait template 与 meta 同寿命（不随 solve 清除——`meta_restore` 回滚
  后仍需 goal）；clone 复制。
- **twin**：`L13a_hybrid::bump_spine_iter` 在 `#[cfg(feature = "l12-twin")]` 里（默认不编译），
  本次未同步；它缺失与参考版同步的大量新特性（gated），L13a twin parity 非验收面。未运行
  `--features l12-twin`。
- `tests/known_bug_pins.rs` 的 HDL004 pin 用 `Backend::new`（`Engine::from_env()`，env 未设时为
  **Reference 引擎**，不经过本 diff）。本环境单独跑 hdl004_pin 时固定宽度 control 子测试 stack
  overflow（0xc00000fd）；这是 Reference 路径、与本次 L13a 改动无关（未改那部分代码）。未在
  验收 suite 列表里。
- 未跑 `cargo test --lib test_examples_hdl_dir`（题面注明 known stack overflow，非本 fix 范围）。
- 未改测试（`tests/l13a_nat_param_freeze_tests.rs` 等原样）。

## 5. 测试结果（2026-12-21，最终代码）

`cargo test --test l13a_nat_param_freeze_tests` → 5 passed / 0 failed：
`lvl2ix_two_line_generic_add_repro`, `generic_add_one_chain_does_not_freeze_the_nat_param`,
`box_sz_instance_nat_param_is_instantiated_at_runtime`, `parameterized_module_reg_next_keeps_its_width`,
`adder_tree_example_output_unchanged`。

`cargo test --lib L13a` → 210 passed; 0 failed; 6 ignored。
`cargo test --lib registers_example_full_prelude` → 1 passed。

16 个 L13a suite（`cargo test --test ... --no-fail-fast`，全 0 failed）：

| suite | passed |
|---|---|
| hdl_typed_core_tests | 5 |
| hdl_typed_core_edge_tests | 2 |
| hdl_shift_proof_tests | 3 |
| hdl_typed_core_cirkey_tests | 1 |
| hdl_contract_proof_tests | 1 |
| hdl_hierarchy_core_tests | 1 |
| hdl_inline_hierarchy_tests | 1 |
| hdl_hierarchy_builder_tests | 1 |
| hdl_uint_more_tests | 1 |
| hdl_sint_ops_tests | 1 |
| hdl_sint_proof_tests | 1 |
| hdl_sint_extras_tests | 3 |
| hdl_compose_proof_tests | 1 |
| hdl_param_adder_tests | 2 |
| hdl_divmod_proof_tests | 3 |
| hdl_l13a_examples_gate | 1 |

（输出备份：`target/natfix-probe/suites.out`、`libsuite.out`，ignored。）

## Lead 追加（verifier 发现后修）：template 纳入 meta undo 轨迹

verifier 指出 `trait_meta.template` 未进 `meta_undo`：`meta_restore` 把已解 trait meta 逆放回 `Unsolved` 后
template 仍留 `Some`；若该槽之后经普通 unify/solve 以闭 λ 解，force 的 template 分支会拿旧模板套在
非 template 形式的解上。修法：`meta_undo` 的条目扩成 `(usize, MetaEntry, Option<Vec<(Lvl, usize)>>)`，
`overwrite_meta` 推入旧 template、`meta_restore` 逆放时一并还原；`solve_trait_meta` 里调换顺序，
先 `overwrite_meta`（此时记录的还是改前 template）再 `trait_meta[m].template = Some(tpl)`。

改后复跑：freeze 5 passed；16 L13a suites + freeze + extra 全 ok（28 + 5 + 6）；`cargo test --lib L13a` 210 passed, 6 ignored；
`cargo test --test known_bug_pins hdl004_pin_frozen_width_in_param_module_warns` ok（同一个 filter 还包含的旧 Reference 对照 pin 在本环境仍 stack overflow，是本环境既有）。
