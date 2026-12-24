# L13a `build`/`emit` 打印路径 `lvl2ix` panic —— 交专家的问题记录

> 状态：**已修**（2026-12-24 同日）。根因**不是** §6 猜测的 `lookup_hit` 兜底，而是**声明期检查 def 体时真的
> 执行了 effectful builtin，把含 `Rigid(0)` 的开放值写进了设计状态全局**（`[leak]` 差分实测）；修法与验收
> 见文末 §11 与 `docs/l13-dangling-typed-struct.md` §「2026-12-24 修复：检查期 effect 不是程序状态」。
> 下面 §1–§10 保留原排查记录（六次失败尝试）作为完整档案。

日期 2026-12-24，HEAD `d7027e73`（本文档随该提交）。所有结论都有实验支撑。

---

## 1. 最小复现

**项目**（`Typort.toml` 只允许 `[project]` 的 `name` / `sources` / `top`）：

```toml
[project]
name = "demo"
top = "smoke"
```

**`src/smoke.typort`**（注意：连模块体都是最平凡的一条赋值）：

```typort
module smoke {
    input a = UInt[8]
    output y = UInt[8]
    y := a
}
```

**运行**：

```powershell
$env:TYPORT_LSP_ENGINE='l13a'
typort build
```

**结果**（HEAD，未改任何代码时）：

```text
thread '<unnamed>' panicked at src\L13a_hybrid\mod.rs:823:5:
lvl2ix: Lvl(0) out of range at Lvl(0)
Error: Elaboration(["…/src/smoke.typort: internal error: L13a println rendering panicked: lvl2ix: Lvl(0) out of range at Lvl(0)", …])
```

注意两点：

1. **同一个模块用 `l13a check` 完全正常** —— 问题在 build/emit 的**打印**路径，不在 elaborator。
2. panic 现在被 `lib.rs` 的 `catch_unwind`（`607a6a68`）转成 ERROR 诊断，**不再杀掉 worker**；CLI 以 exit 1 结束。
3. 默认引擎仍是 Reference（`Engine::from_env`），所以**普通用户不会被影响**；只有显式 `TYPORT_LSP_ENGINE=l13a` 才会走进这条路径。

## 2. 调用栈与直接原因

```text
cli.rs  big-stack worker
  -> cli.rs  run_build
  -> emit.rs:163  emit_design（向源文件追加一行 `println(designVL(smoke.create.tree))` 再重跑）
  -> lib.rs:3324  process_file
  -> lib.rs:1737  infer.nf(cxt.decl(), &cxt.env, t)   // 打印渲染，Lvl(0)
  -> mod.rs  quote -> quote_arm -> lvl2ix(Lvl(0), Lvl(0))
```

`quote` 入口 `l = env.len() = 0`；被 quote 的值深处含一个**空 spine 的 `Val::Rigid(Lvl(0), [])`**，
越界即触发 `mod.rs:823` 的 `assert!(x.0 < l.0)`。

## 3. 值的形状（`nf` 追踪实测）

```text
[nf] l=Lvl(0) instr = App(Decl("designVL"),
        App(App(Let("$tree" @ …, 
              Pi("Self" @ …, Impl, AppPruning(Meta(MetaVar(22533)), []),
              Pi("$$" @ …, Impl, App(Decl("$trait_name$smoke"), Var(Ix(0)), Impl), …))))
[nf] meta 22533 SOLVED = U(0)                // 隐式类型参数，正常
[nf] value chain root = Decl(string_concat) spine=2
-> panic
```

读法：

- `smoke.create.tree` 被 elaboration 展开成 **class-as-trait 字典**调用（`$trait_name$smoke`），
  外面套 `designVL`。
- 求值结果是**卡住的 prim 应用** `string_concat`（`designVL` 的体就是它），其第 2 个实参（设计记录）
  里含 **`Match(… Rigid(0) …)`**。更早的路径扫描给出 offender 路径：
  `sp>Match>Match>…>Obj(expr)>Match>Obj(defs)>…>Obj(name)` / `…>Obj(data)` / `…>Obj(num)`。
- 也就是说：**某个对 `bn`（模块的隐式 `BindingName`）的 match 没被求值，直接留在值里**。

## 4. rigid 的身份（旁路表实测）

在类体处理的 `bn` 绑定处给 rigid 打标签（临时诊断，已移除），越界时打印：

```text
[who] quote l=Lvl(0) Rigid(Lvl(0)) spine=0 origins_total=1 same_lvl=["smoke.bn"]
```

**全进程只创建过 1 个 0 层 rigid，就是 `module smoke` 的隐式 `bn`**（`elaboration.rs` 类体处理里
`bn_val = Some(Val::Rigid(a_cxt.lvl, …))` 那行）。

## 5. 已排除的六个假设（每个都有实验，全部无效）

| # | 假设 | 做的实验 | 结果 |
|---|---|---|---|
| 1 | def 体的 `Tm::Meta` 携带冻结值 | 在 def 边界加 `zonk_tm`（已解 meta 展开成该层级的 term） | panic 不变 |
| 2 | 声明期「Module 自检 pass」写全局 | (a) pass 外围快照/回滚整张 `mutable_map`；(b) env 开关整段跳过该 pass | 两种都 panic 不变 |
| 3 | `bbRegisterLast` 写 `BlackBoxRegistry` | 删掉该写入（注册表已无 prelude 读者） | panic 不变 |
| 4 | `ModuleRegistry` 中立轮登记（FIRST-WINS 让冻结 def 赢） | 新增 `str_is_ground` prim + `checkModuleTreeAllIf(t, reg)`：中立轮不登记 | panic 不变 |
| 5 | 类体声明期写全局 | 整段类体处理包 `mutable_map` 快照/回滚 | panic 不变 |
| 6 | （容器扫描）`BlackBoxRegistry` 持有它 | 越界时扫 decl 表 + 全局表 | 只命中 `BlackBoxRegistry`，但它不是打印值的来源（见 #3） |

配套观察（相位实验，`L13A_WHO_HOLDS` 门控）：

```text
[phase] register ModuleRegistry at phase=class-body    // 多次，且在 selfcheck 之前
[phase] register ModuleRegistry at phase=selfcheck
[who] quote ... same_lvl=["smoke.bn"]                 // panic 紧跟 class-body 登记之后
```

即 `class-body` 相位确实会跑模块宏体并登记；但把整段类体处理做成 throwaway（#5）仍无效 ——
说明**登记不是必须的**，打印值不是从登记表读出来的。

## 6. 现在的怀疑（唯一还值得先做的测量）

`bn` 的**正常**合成路径是正确的：`insert_go`（`elaboration.rs:193`）对 `BindingName` 类型隐参直接合成
`BindingName.mk "<当前绑定名>"`（顶层为空串），不造 meta、不插入索引。

因此这个 `Rigid(0)` **不是通过 `insert_go` 进来的**。最可能是 `mod.rs` 的 `lookup_hit` 兜底：

```rust
// mod.rs:551
self.lookup_hit(x).unwrap_or_else(|| Val::vvar(x))   // vvar = Val::Rigid(x, [])
```

它把「**闭包环境里查不到的层级**」**静默物化成 rigid** —— 正好给出空 spine 的 `Val::Rigid(0, [])`。
如果某条 `closure_apply` 把闭包应用到了比自己创建时更浅的层级，就会便宜地产生这个值，
且**任何全局/登记表层面的修复都不会有效**（与六次实验完全吻合）。

### 建议的第一次测量（只加诊断，不改语义）

在 `lookup_hit` 的兜底处加 env-gated 打印：`x`、当前闭包 env 长度、该闭包的创建 env 长度；
并在所有 `closure_apply` 调用点断言「闭包 env 长度 ≥ 应用层级」。

- 若坐实 → 修法：**兜底不许静默造 rigid**（硬错误或带来源的显式 rigid），并修掉层级不一致的那条调用路径。
- 若未坐实 → 下一个嫌疑是 `subst_sp` / `wrap_sp`（`mod.rs` 的 spine 替换族）在 0 层遇到 `Rigid` 时的行为。

## 7. 验收标准（修好之后）

1. `TYPORT_LSP_ENGINE=l13a typort build`（§1 的复现项目）**exit 0**，生成 `module smoke`，stderr 无 `lvl2ix`。
2. 加一条集成回归测试（建议 `tests/l13a_build_engine_tests.rs`）：用 `env!("CARGO_BIN_EXE_typort")`，
   **在子进程上**设 `TYPORT_LSP_ENGINE=l13a`（不要 `std::env::set_var`，测试并行会互相污染），
   断言 exit 0 / `.v` 含 `module smoke` / stderr 无 `lvl2ix`、`panicked`。
   注意：test profile 下这个 repro 约 50–70 s（dev profile 要几分钟且吃几 GB）。
3. `cargo test --lib` 保持 **1076 passed / 0 failed / 13 ignored**。
4. `cargo test --tests` 保持全绿（封存的 L13 Reference 套件是空 crate，不计数）。

## 8. 环境注意（会浪费专家时间的两点）

1. **链接器**：`.cargo/config.toml` 对 MSVC target 加 `-C link-arg=/STACK:67108864`，rustc 因此**按名字**调
   `link.exe`；本机 PATH 上 `…/git-2.53.0/usr/bin/link.exe`（GNU coreutils）排在前面，一切重新链接的构建都会报
   `link: extra operand`。修法（两个门禁脚本已内置自动探测）：

   ```powershell
   $env:CARGO_TARGET_X86_64_PC_WINDOWS_MSVC_LINKER='C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Tools\MSVC\14.44.35207\bin\Hostx64\x64\link.exe'
   ```

2. **L13 已封印**：`Engine::Reference` 与 `src/L13_namespace` 的引擎代码仍在（Backend/LSP 共享管道在里面），
   但**参考版测试面全部封存**（Cargo feature `l13-ref`，默认 off）：`cargo test --lib L13_namespace::` 现在是空集。
   门禁是 `cargo test --lib`（1076）+ `cargo test --tests`。详见 `docs/l13-ref-sealed.md`。

## 9. 相关代码位置（符号锚点，比行号可靠）

| 位置 | 作用 |
|---|---|
| `src/L13a_hybrid/mod.rs` `lvl2ix` / `quote_arm` 的 `Val::Rigid` 臂 | 越界断言点 |
| `src/L13a_hybrid/mod.rs` `lookup_hit` 兜底（`unwrap_or_else(|| Val::vvar(x))`） | 静默造 rigid 的嫌疑点 |
| `src/L13a_hybrid/mod.rs` `force` 的 `Val::Flex` 臂 | meta 展开（`meta_expanding` 栈） |
| `src/L13a_hybrid/elaboration.rs` `insert_go` 的 `is_binding_name_ty` 分支 | `bn` 的正常合成路径 |
| `src/L13a_hybrid/elaboration.rs` 类体处理（`class_param_vals` / `bn_val` / 自检 pass / `ImplDecl` 生成） | rigid 绑定与类体求值 |
| `src/prelude/hdl/hdl-macros.typort` 的 `module` / `blackbox` 宏体 | 宏展开在类体内跑，写 `ModuleTree`/`ModuleRegistry` |
| `src/prelude/hdl/hdl-verilog.typort` 的 `designVL` | 打印入口（`string_concat` 体） |
| `src/emit.rs` `emit_design` | 追加 `println(designVL(...))` 再重跑的 build 路径 |

## 10. 一句话总结

> 打印（`nf` 的 quote）时，被打印的模块记录里残留着一个**对模块隐式 `bn` 的未求值 match**，
> 而这个 `bn` 是 0 层 rigid。它不是从任何全局/登记表读出来的（六次实验已排除），
> 而是**求值过程中被静默物化**出来的 —— 最可能是 `lookup_hit` 的 `vvar` 兜底在闭包层级错配时造出的值。

## 11. 修复记录（2026-12-24，同日）

### 根因（决定性测量）

§6 的 `lookup_hit` 兜底假设**不成立**。在 Def 臂 `check` 前后对 `mutable_map` 做快照/差分
（env-gated `L13A_RIGID_TRACE=1`），repro 直接给出写入点：

```text
[leak] def `registerModuleTree` check wrote global `ModuleRegistry` with Rigid(0) at .data[1].data[1].scrut.datahit
[leak] def `bbRegisterLast` check wrote global `BlackBoxRegistry` with Rigid(0) at .data[0].data[0].data[0]hit
[leak] def `whenBegin` check wrote global `WhenStack` with Rigid(0) at .data[0].data[0]hit
```

机制：`check` 为了算类型必须求值 `let` 绑定/应用；def 参数在检查上下文里是 rigid（顶层第一参数 =
`Rigid(0)`），于是检查 `registerModuleTree` 体时真的执行了 `change_mutable_default("ModuleRegistry", …)`，
把 `headModuleDef(t.data)` 的卡住投影写进全局。`designVL` 随后读这个全局 → 在 `l = 0` 的 `quote` 里越界。

### 修法

检查期全局写入 throwaway：`Infer::check_globals_snapshot` / `check_globals_restore`，三处调用点（def 体
检查、class Phase A 字段检查、声明期 Module 自检 pass）；保留 `CheckIssues` 与 `ModuleSigs` 两个检查器
输出/历史通道。设计说明与边界见 `docs/l13-dangling-typed-struct.md`。

### §7 验收标准的实测结果

1. `TYPORT_LSP_ENGINE=l13a typort build`（§1 repro）→ **exit 0**，生成 `module smoke`，stderr 空。
   修复后 test profile 下整条命令约 **1 s**（修复前实测 **87.8 s**，大部分花在 panic 之前对污染记录的渲染展开上）。
2. 集成回归 `tests/l13a_build_engine_tests.rs`（`CARGO_BIN_EXE_typort` + 子进程 env；test profile 约 1 s），
   另加 lib 单元回归 `test_check_time_global_writes_are_discarded`。
3. `cargo test --lib` = **1077 passed / 0 failed / 13 ignored**（基线 1076 + 新单元回归）。
4. `cargo test --tests` = **154 个 `test result` 行全部 ok，合计 5117 passed / 0 failed**（含新集成回归）。

### 没有改的东西

- 运行时 effect（`create_global` / `change_mutable*` / def-replay）语义不变；
- `lvl2ix` 的 panic 守卫保留（内部不变量破坏仍必须响亮失败，不静默降级为 `Ix(0)`）；
- L13 参考版与孪生 `bump_spine_iter` 未改（参考版同类 `DanglingLevel` 仍未修，见 `docs/l13-ref-sealed.md`）；
- §1 的「默认引擎仍是 Reference」结论不变——本修复只解锁 L13a 的 build/emit 路径。

### 新暴露的既有问题（不属于本修复）

L13a 的 emit 路径此前一直 panic，从未被比对过输出。修复后 `typort emit examples/hdl/09-hierarchy.typort
 --top myAdder[8]`：Reference 输出 8 位端口（`input wire [7:0] a`），L13a 输出 1 位（`input wire a`）。
这是 prelude 自己报 HDL004 的「宽度非 ground ⇒ 退化成 1 bit（frozen width，见
`docs/l13-typeclass-instance-nat-param-bug.md`）」行为，与本修复无关，是 L13a 待修的独立缺口。

## 12. 后续（同日）：参数化模块的静默 1 位端口 → 出码前显式拒绝

`4a975f27` 修好 build 后，第一次 L13a emit 暴露了一个**既有的独立缺口**（不是该修复引入的）：
参数化模块（`module m[w: Nat]`）的端口宽度在声明期就被冻在端口 `Expr` 里，
`width_range` 数不出 `succ` 链 → 返回空串 → 端口**静默降成 1 位**。
与 `docs/l13-typeclass-instance-nat-param-bug.md` 同一族；固定宽度模块不受影响。

**对照实验**（同一份源码、同一引擎，只有端口宽度写法不同）：

```text
module fixedPort[w: Nat] { input a = UInt[8] …  }   ->  input wire [7:0] a    正确
module paramPort[w: Nat] { input a = UInt[w] …  }   ->  input wire a          1 位
```

### 落地的止损（堵静默）

- `hdl-check.typort` 新增 `designWidthGuard(t: ModuleTree)`：复用既有的 `widthProbe` / `widthScanAll`
  扫描**头部 def + 注册表里所有 def** 的宽度携带声明；任一宽度 `nat_is_ground` 为 false 就返回一行拒绝原因，
  否则返回 `"OK"`。
- `src/emit.rs`：`emit_design` 的追加请求先打 `designWidthGuard(...)`，输出不是 `"OK"` 就
  `Err(EmitError::Elaboration(["refusing to emit Verilog: …"])`，**不写文件**。

实测：

| 场景 | 结果 |
|---|---|
| L13a + `paramPort[w]`（端口用 `w`） | **exit 1**，消息点名 `module paramPort: signal `a` … docs/…` |
| L13a + 固定宽度 | exit 0，输出不变 |
| Reference + `paramPort[w]` | exit 0，输出 `input wire [7:0] a`（参考版本来就对） |

门禁：`cargo test --lib` 1077 passed / 0 failed / 13 ignored；`cargo test --tests` 全绿。

### 仍然待做的根治

拒绝出码只是把「静默错码」变成「显式失败」。真正的根治要让**meta 解能表达「随消费点参数化」**
（Term/延迟形态），即 `MetaEntry::Solved(Rc<Val>)` 接口的扩展 —— 与 `docs/l13-typeclass-instance-nat-param-bug.md`
「根治需要…」一节的结论一致。修好之后，`paramPort[w]` 在 L13a 上应直接输出 `[7:0]`，本守卫自然放行。
