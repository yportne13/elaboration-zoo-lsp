# L13a Nat 参数冻结修复：独立验证报告（task-4）

> 2026-12-21 · worktree `F:/projects/hermes/ezl-natfix`（branch `natfix`，HEAD `d97c0df6` + 未提交修复）
> 验证者：`natfix-verify` · 任务 `task-4`
> 背景文档：`docs/l13a-nat-param-freeze-analysis.md`、`-impl.md`、`-repro.md`（未改）。

## 0. 结论

- 必跑命令全绿：freeze 回归 **5 passed / 0 failed**；16 个 L13a suite **28 passed / 0 failed**；
  `cargo test --lib L13a` **210 passed / 6 ignored / 0 failed**。
- 新写 `tests/l13a_nat_param_freeze_extra_tests.rs` **6 passed / 0 failed**，覆盖 6 组对抗样例：
  嵌套泛型 + 多个 trait 字典、cast/SInt/Bits 链、参数化 module + regNext + create[8]、
  Box/Sz 多宽度精确值、Boolean 返回的多方法 trait + 双 impl、lvl>0 旧“静默错位”场景。
  逐组都在 pre-fix 基线 L13a 上对照过（见 §3）。
- diff 审计：新增行无 `//#[trusted]`、`axiom`、特判 UInt/Nat、`L13A_*`/env 调试、`eprintln`、
  `unsafe`、`panic!` 等；`git diff --check` 干净。机制是通用的 trait meta 闭合/模板，不是特判。
- 过期 pin 已翻：`tests/known_bug_pins.rs::hdl004_pin_frozen_width_in_param_module_warns`
  改走 `Engine::L13a`，钉 `create[8]` 的 reg/端口位宽 + 无 ERROR。该测试翻转后
  **1 passed / 0 failed**。
- 没有发现 blocker。剩余风险与可疑点见 §6：HDL004 gate 残留误报（已按 lead 口径不写成“无 HDL004”），
  以及 `trait_meta.template` 未纳入 meta undo-log 等读码发现（未构造出触发）。

## 1. 最终命令与数字

以下数字都是在 lead 22:50 删掉 `L13A_EVAL_WATCH` 遗留插桩**之后**的最终状态上重跑得到的
（2026-12-21 约 23:35）。所有命令 cwd = `F:/projects/hermes/ezl-natfix`。

| 命令 | 结果 |
|---|---|
| `cargo test --test l13a_nat_param_freeze_tests` | **5 passed; 0 failed; 0 ignored**，3.44s |
| `cargo test --test l13a_nat_param_freeze_extra_tests` | **6 passed; 0 failed; 0 ignored**，3.36s（rustfmt 后最后一次）|
| `cargo test --test known_bug_pins hdl004_pin_frozen_width_in_param_module_warns -- --exact` | **1 passed; 0 failed; 7 filtered out**，1.21s |
| `cargo test --lib L13a` | **210 passed; 0 failed; 6 ignored; 1343 filtered out**（共 216 条），3.43s |
| 16 个 L13a suite（逐一 `--no-fail-fast`） | **28 passed; 0 failed; 0 ignored**（逐 suite 见下表） |
| `git diff --check` | 无输出，exit 0 |

### 16 个 L13a suite（final 复跑）

| suite | passed | suite | passed |
|---|---:|---|---:|
| hdl_typed_core_tests | 5 | hdl_typed_core_edge_tests | 2 |
| hdl_shift_proof_tests | 3 | hdl_typed_core_cirkey_tests | 1 |
| hdl_contract_proof_tests | 1 | hdl_hierarchy_core_tests | 1 |
| hdl_inline_hierarchy_tests | 1 | hdl_hierarchy_builder_tests | 1 |
| hdl_uint_more_tests | 1 | hdl_sint_ops_tests | 1 |
| hdl_sint_proof_tests | 1 | hdl_sint_extras_tests | 3 |
| hdl_compose_proof_tests | 1 | hdl_param_adder_tests | 2 |
| hdl_divmod_proof_tests | 3 | hdl_l13a_examples_gate | 1 |

合计 5+3+2+1+1+1+1+1+1+1+1+3+1+2+3+1 = **28 passed，0 failed**（与 impl 报告的逐 suite 数字一致）。
各 suite 用时 1.6s–19.2s（`hdl_l13a_examples_gate` 19.22s 最长），输出备份在
`target/natfix-verify/final-suites.out` / `final-freeze.out` / `final-extra.out` / `final-pin.out` / `final-lib.out`（ignored）。

## 2. 独立重跑说明

- 原 5 条 `l13a_nat_param_freeze_tests.rs` 未改；4 条原红 + 1 条 adder-tree golden 全绿。
- 16 suite 全量重跑（不是只挑失败项）；`--no-fail-fast`。
- 禁跑的全库 `cargo test` 未跑；`known_bug_pins` 也未整套跑（见 §5）。
- 首次重新编译（cargo test 要编译 20+ 个 bin）约 2m17s；最终状态增量重跑很快，上表用的都是 final 数字。
- 初始一次 freeze 重跑（lead 删 debug 前）也是 5 passed（3.68s）；数字与 final 一致。

## 3. 对抗样例（`tests/l13a_nat_param_freeze_extra_tests.rs`，6 条）

共同 helper：`run_with_full_prelude`（`catch_unwind` 把 panic 变可读失败）+ `Backend::new_with_engine(Engine::L13a)` 的
真 LSP 诊断路径。对照方式：用 `target/natfix-baseline`（pre-fix 源码副本，未动 src）在
`target/natfix-verify/baseline-target` 编了一个 **baseline `l13a.exe`**，对同一 source 跑
`l13a check <file> --full-prelude --json`（`target/debug/l13a.exe` 是修复版），逐条对照。

| # | 测试 | 修复后（断言） | 基线 L13a（同 source） |
|---|---|---|---|
| 1 | 嵌套泛型 + Add/Compare/Equal 多字典，宽度 12/5 | 4 行；`UInt[12]`/`UInt[5]` 各 `ubAdd`×6；Bool 行 `eUCmp([w])`、`eAnd`/`eOr`/`eEq` | `Err: panic lvl2ix: Lvl(0) out of range` |
| 2 | `a.asUInt` cast 链 + SInt 链 + Bits 链，宽度 16 | 3 行；`UInt[16]`×2 ubAdd + `eSIntToBits([16])`×2；`SInt[16]`×2 sbAdd；`Bits[16]` 4×`Expr::binary` | `Err: panic lvl2ix` |
| 3 | 参数化 module 链式 op + regNext + `create[8]` | 端口/reg 全 [7:0]；`reg [7:0] d;`；`assign y = ((a + 1) + 1);` 等；无 ERROR、无 HDL004 | `Err: panic lvl2ix` |
| 4 | 纯 Typort Box/Sz，Box[3]/[5]/[0] | 精确 `2\n4\n0` | 三行都是 `match ?21150 { case zero => 0; case succ(k) => k }` |
| 5 | Score trait：Boolean 返回 + 两方法 + 两个 impl | `Boolean::true`,`3`,`Boolean::false`,`0` | `match ?21150 {...Boolean...}` / `match ?21159 {...}` |
| 6 | lvl>0 旧静默错位（`probe(x: Nat): UInt[8] = f[8](...)`） | `println(probe)` → `x => UInt[8]::...`；`probe 3` → `UInt[8]::...` | 仅 `println(probe)`：Ok 且 `x => UInt[x]::...`（无 panic，错值）；加 `probe 3` → Err lvl2ix |

### 3.1 嵌套泛型 def + 多个 trait 约束

```typort
def inner[w: Nat](a: UInt[w], b: UInt[w]): UInt[w] = (a + b) + 1
def outer[w: Nat](a: UInt[w], b: UInt[w]): UInt[w] = (inner(a, b) + inner(b, a)) + 2
def cmp[w: Nat](a: UInt[w], b: UInt[w]): Bool = ((a < b) && (a === b)) || (b < a)
println(outer[12] (...))  println(outer[5] (...))  println(cmp[12] (...))  println(cmp[5] (...))
```

外层 generic 调内层 generic；Add（内/外层）、Compare（`<`）、Equal（`===`）以及比较结果上的
Bool `&&`/`||` 都在同一 source 里，且同一泛型 def 在 12/5 两个宽度各实例化一次。
修复后 4 行分别以 `UInt[12]::UInt.mk(`、`UInt[5]::...`、`Bool::Bool.mk(...)` 开头；两个
`outer` 行 `UBinOp::ubAdd` 都恰为 6（inner 2×2 + outer 2），`hBits(12)`/`hBits(5)` 随宽度变，
`cmp` 行有 `eUCmp([12])`/`eUCmp([5])` + `eAnd`/`eOr`/`eEq`。无 `?`。基线同 source：lvl2ix panic。
（若修复是“把 8 写死”或只处理单层，这一条会红。）

### 3.2 cast 链、SInt 链、Bits 链（宽度 16）

```typort
def cast[w: Nat](a: SInt[w], b: UInt[w]): UInt[w] = (a.asUInt + a.asUInt) + b
def schain[w: Nat](a: SInt[w], b: SInt[w]): SInt[w] = (a + 1) + b
def bchain[w: Nat](a: Bits[w], b: Bits[w]): Bits[w] = ((a ^ b) & a) | (b ^ a)
```

修复后：`cast[16]` 是 `UInt[16]::UInt.mk(`，`UBinOp::ubAdd`×2、`eSIntToBits([16]`×2、`hBits(16)`；
`schain[16]` 是 `SInt[16]::SInt.mk(`，`SBinOp::sbAdd`×2、`hSInt(16)`；
`bchain[16]` 是 `Bits[16]::Bits.mk(`，`Expr::binary`×4（`^,&,|,^` 保留）。无 `?`。基线同 source lvl2ix panic。

### 3.3 参数化 module：链式 op + regNext 宽度 + `create[8]`

```typort
module m[w: Nat] {
    input a = UInt[w]   input b = UInt[w]   input s = SInt[w]
    output y = UInt[w]  output z = SInt[w]  output f = Bool  output r = UInt[w]
    let d = regNext(a)
    y := (a + 1) + 1    z := (s + 1) + 1    f := (a < b) && (a === b)    r := d
}
println(moduleTreeVL(m.create[8].tree))
```

断言（实际输出逐条含）：`  input wire [7:0] a,`、`  input wire [7:0] b,`、
`  input wire signed [7:0] s,`、`  output wire [7:0] y,`、`  output wire signed [7:0] z,`、
`  output wire f,`、`  output wire [7:0] r,`、`  reg [7:0] d;`、
`  assign y = ((a + 1) + 1);`、`  assign z = ((s + 1) + 1);`、
`  assign f = ((a < b) && (a == b));`、`  assign r = d;`；且不存在 `  reg d;` 行、输出不含 HDL004。
同时走 `Engine::L13a` Backend：ERROR 为空，WARNING 无 HDL004。
（这一 source 没有 ground 位宽信号 → 旧 HDL004 gate 关闭；gate 的问题见 §5。）
基线同 source：`Err: panic lvl2ix`。

### 3.4 纯 Typort Box/Sz（多宽度精确值）

```typort
struct Box[width: Nat] { n: Nat }
trait Sz[T] { def sz: Nat }
impl[w: Nat] Sz[Box[w]] for Box[w] { def sz: Nat = match w { case zero => zero; case succ(k) => k } }
def f[w: Nat](b: Box[w]): Nat = b.sz
println(main)   // Box[3] -> 2
println(main5)  // Box[5] -> 4
println(main0)  // Box[0] -> 0
```

修复后 `out.trim() == "2\n4\n0"` 逐字节断言（不是 `contains("2")`——旧输出 `match ?21150` 自身含 2）。
基线：三行都是 `match ?21150 { case zero => 0; case succ(k) => k }`（悬空 meta，verdict Ok）。
三个宽度一起跑说明结果是按调用点 w 实例化的，不是把 3→2 写成常量。

### 3.5 另一个 trait 字典：Boolean 返回 + 多方法 + 两个 impl

```typort
trait Score[T] { def good: Boolean; def score: Nat }
impl[w: Nat] Score[Box[w]] for Box[w] { ... match w ... }
impl Score[Nat] for Nat { def good: Boolean = true; def score: Nat = 9 }
def check_good[w: Nat](b: Box[w]): Boolean = b.good
def check_score[w: Nat](b: Box[w]): Nat = b.score
```

`Score` 有两个方法（一个返回 Boolean、一个返回 Nat）；实例有 Box[w] 与 Nat 两个。
`check_good/check_score` 是两个 generic def（分别调一个方法），用 Box[4]/Box[1]/Box[0] 实例化：
修复后输出 `Boolean::true`、`3`、`Boolean::false`、`0`（逐行 `assert_eq!`），无 `?`。
基线：`match ?21150 { case zero => Boolean::false; ... }` 与 `match ?21159 { ... 0 ... }`（verdict Ok，错值）。
注意“两方法放同一表达式”见 §6.4：那是 baseline 也有的旧限制，不在本测试里。

### 3.6 lvl>0：旧 bug 的“静默错位”版（不 panic，而是错值）

```typort
def f[w: Nat](a: UInt[w]): UInt[w] = (a + a) + a
def probe(x: Nat): UInt[8] = f[8] (UInt.mk(None, literal(0)))
println(probe)
println(probe 3)
```

旧 bug 下，`println(probe)` 的 quote 在 lvl=1 的 lambda 体内发生，冻结的 `Rigid(0)` 被当成了
外层 binder `x`，**不 panic**：实测 baseline `verdict=Ok`，输出 2040 字符，前缀
`x => UInt[x]::UInt.mk(...` 且里面是整套 `match x { ... }` 的冻结匹配。
修复后第一行是 `x => UInt[8]::UInt.mk(`；第二行 `probe 3` 是 `UInt[8]::UInt.mk(`（基线这个
应用在 lvl0 引号化时直接 `Err: panic lvl2ix`）。测试断言：第一行 `UInt[8]` 开头、
`!out.contains("UInt[x]")` / `!out.contains("hBits(x)")` / `!out.contains("match x")`、
`probe 3` 不以 `UInt[3]` 开头、两行 `ubAdd` 各 2、无 `?`。

## 4. diff 审计（`src/L13a_hybrid` 4 文件）

最终 diff（`git diff --numstat`）：`cxt.rs +38/-0`、`elaboration.rs +1/-0`、`mod.rs +175/-5`（含 lead 删 debug 后）、
`unification.rs +133/-22`；合计 4 files，+347/-27。另有 `tests/known_bug_pins.rs` +65/-7 与新增
`tests/l13a_nat_param_freeze_extra_tests.rs`。

- **新增行 debug/作弊扫描（case-sensitive）**：
  `git diff -U0 -- src/L13a_hybrid` 的 347 条 `+` 行中，匹配
  `L13A_|eprintln|trusted|axiom|dbg!|env::var|std::env|println!|unsafe|todo!|unreachable!|panic!`
  → **0 条**。注意：PowerShell 的 `Select-String` 默认不区分大小写，不加 `-CaseSensitive`
  时只会命中 diff 的 `+++ b/src/L13a_hybrid/...` 文件头（文件名里 `L13a_` 形状），不是代码。
- diff 里唯一一条 `eprintln!` 是 **context 行**（旧的 `force-expand meta ...`，在
  `LOOP_DEBUG` 分支里，HEAD 原有，不是新增）。
- 仓库里原本就有的 `L13A_UNIFY_DBG` / `L13A_SUM_DBG` / `L13A_VAL_DIFF` 等 env 调试开关
  都在 HEAD 上已存在，**不是这次 diff 的新增行**；lead 在 22:50 另外删掉了一条遗留的
  `L13A_EVAL_WATCH` 插桩（非新增逻辑），删后最终状态已重新 build 并复跑全部数字。
- 新增行里出现 `Nat`/`UInt`/`width` 的只有 4 条**注释**（“Nat 参数冻结修复”等说明），
  非注释代码 0 条：**没有 UInt/Nat 特判**。机制对任意 trait goal 都走同一条
  `fresh_meta → close_meta_ty + AppPruning → solve_trait_meta` 路径。
- 无新增 `unsafe`、`todo!`、`unreachable!`、`panic!`；`git diff --check` 干净。
- `trait_meta` 侧表对齐（读码审计）：只有 `new_meta` 里 `push(None)`；`Clone` 复制；
  `meta_restore` 的 `truncate(snap.meta_len)` 与 elaboration raw-apply 回滚点的
  `truncate(meta_before)` 都同步了 `trait_meta`；grep 未找到其它直接改 `self.meta` 长度的点
  （`overwrite_meta` 是唯一槽覆写入口）。**但** `template` 没进 undo-log，见 §6.2。
- 机制一句话：`fresh_meta` 的 trait 分支不再返回裸 `Tm::Meta`，改为与普通 meta 同形的
  close_meta_ty 闭 Π + `AppPruning`；原 Sum goal + 创建处 scope 快照进 `trait_meta`；
  `solve_trait_meta` 以创建处 env eval 出实例后，用 invert 的 `(Lvl→spine 下标)` 模板
  + `subst_lvls_once` 一次性 level 替换在出现点还原（非线性 spine 走 `solve_abs` 闭 λ 回退）；
  `solve_abs` 从 `solve_with_pren` 抽出共用。没有对宽度值做特判。

## 5. HDL004 pin 翻转（`tests/known_bug_pins.rs`）

### 5.1 翻转前它为什么跑不了

原 `hdl004_pin_frozen_width_in_param_module_warns` 用 `analyze` → `Backend::new` →
`Engine::from_env()`。当时 `TYPORT_LSP_ENGINE` 为空 → **Engine::Reference**（不含本修复）。
单跑它（`cargo test --test known_bug_pins hdl004_pin_frozen_width_in_param_module_warns -- --exact --nocapture`）：

- `thread 'hdl004_pin_frozen_width_in_param_module_warns' ... has overflowed its stack`
- exit code `-1073741571` = `0xC00000FD` (STATUS_STACK_OVERFLOW)，`running 1 test` 后就没结果。

即 Reference 路径在本环境跑不了（不是测试断言失败）。

### 5.2 同 source 在 L13a 上的实测（修复后）

原 source 原样（含 `let fix = UInt[8]`，无 `println`）→ `l13a check --full-prelude` 修复版：
`verdict=Ok`，但仍有 3 条 HDL004：

```
[hdl][warning] HDL004 [p4] a: width is not a ground number ...
[hdl][warning] HDL004 [p4] y: width is not a ground number ...
[hdl][warning] HDL004 [p4] d: width is not a ground number ...
```

原因是 `hdl-check.typort::ruleWidthGround` 的 gate：`let fix = UInt[8]` 在**符号宽度树（Phase A）**里
也算 ground → gate 打开 → 对符号宽度 a/y/d 仍报 HDL004。原 source 加
`println(moduleTreeVL(p4.create[8].tree))` 后的实测：`create[8]` 树里已经全是 ground 宽度，
Verilog 为 `input wire [7:0] a,` / `output wire [7:0] y` / `reg [7:0] d;` / `assign y = d;`
（`wire [7:0] fix;` 也在），但 Phase A 的 HDL004 仍同样 3 条（+ HDL002/HDL042）。
• 修复后 HDL004 不再是“位宽真的退化”的警报，而是 gate 启发式在符号宽度树上的残留误报 —— 属于另案，
  本 fix 不声称修掉，也**不能**写成“无 HDL004”。
• 基线 L13a（d97c0df6）同 source：`Err: panic: lvl2ix: Lvl(0) out of range at Lvl(0)`。

### 5.3 改了什么（只动 pin 相关）

1. `use elaboration_zoo_lsp::{Backend, Engine};`（原来只 Backend）。
2. 在 `analyze` 后加一个本地 helper `analyze_l13a`：`Backend::new_with_engine(client, Engine::L13a)`
   → `load_prelude` → `process_file` → 按 uri 过滤收集 `(infos, warns, errs)`。
   **没有改**其它钉共用的 `analyze`。
3. pin source 末尾追加 `println(moduleTreeVL(p4.create[8].tree))`（其余 source 原样）。
4. 断言按 lead 口径（注释的“以实测为准缩小断言范围”）翻转：`errs.is_empty()` +
   `create[8]` 的 `input wire [7:0] a,` / `output wire [7:0] y` / `reg [7:0] d;`，并反向断言
   `!tree.contains("  reg d;")`。**不再断言 HDL004**（不写“无 HDL004”）；注释里如实记录 gate 误报。
5. 保存旧注释，追加“翻转记录（2026-12-21 …）”；函数名 `..._warns` 保留（方便追溯）。
6. 没有动其它 pin / 其它测试。

实测：`cargo test --test known_bug_pins hdl004_pin_frozen_width_in_param_module_warns -- --exact`
→ `test hdl004_pin_frozen_width_in_param_module_warns ... ok`；**1 passed; 0 failed; 7 filtered out; 1.21s**。
（未跑 `known_bug_pins` 其余测试——它们走 Reference 的 `analyze`，本环境可能 stack overflow，且不在本 slice 范围。）

## 6. 剩余风险 / 可疑点

1. **HDL004 gate 仍会对符号宽度树误报**（§5.2）。修复后 `create[8]` 的位宽已正确，但原 pin source
   的 `let fix = UInt[8]` 打开 gate → a/y/d 三条 HDL004 仍出现，文案仍说 “degrades to 1 bit”。
   属于 `ruleWidthGround` 的 gate 启发式另案；不改，但用户可见误导仍在。
2. **`trait_meta.template` 未进 meta undo-log（读码发现，未构造出触发）**：`meta_restore` 先逆放
   `meta_undo` 的 `self.meta[i] = old`（可把已解的 trait meta 恢复回 `Unsolved`），随后只
   `trait_meta.truncate(snap.meta_len)`；对**快照前就存在**的 meta 槽，`template` 仍是旧的 `Some(...)`。
   之后若在再次求解前 eval `Tm::AppPruning(Meta(m), pr)`，`has_tpl` 分支会拿
   `v_meta(m) = Flex(m, [])` 调 `trait_template_apply` → `subst_lvls_once` 得到空 spine 的 Flex，
   **丢掉出现点 spine**（退化成旧裸 meta 形态），直到该 meta 再被 `solve_trait_meta` 重解设置新模板。
   建议：把 template 也记入 undo log 或在 restore 时清 `None`。现有 suites 未打到此路径。
3. **`prune_non_linear Some` 的回退**仍走 `solve_abs`（rename→lams→eval；impl §3/§4 自述会 force
   字典方法体、可能副作用提前）。无测试构造出非线性 spine，回退路径没有回归覆盖。
4. **两个 baseline 也有的旧限制**（不是本 fix 引入，Score 测试因此避开了）：
   - 同一表达式里调用两个 trait 方法：`b.good && (b.score == 3)`（Score[Box[4]]）→
     `Err`（error 文本以 `(let $score: ...` 的截断项开头）。baseline 同 Err，修复版同 Err。
   - 显式字典泛型 `def generic_good[T][s: Score[T]](x: T): Boolean = s.good x` 对 `5` 的调用
     → 输出 `?21171.good 5`（未解 meta）；baseline 同样 `?21171.good 5`。
     说明显式字典 + 多 impl 的隐式实例搜索另有旧问题，不在本次改动范围。
5. **twin 未同步 / 未验证**：`L13a_hybrid::bump_spine_iter` 在 `#[cfg(feature = "l12-twin")]` 里，
   `--features l12-twin` 没跑；L13a twin parity 不是本 slice 验收面。
6. **性能未基准**：每个 trait meta 的 force/eval 多了一次 `subst_lvls_once`（浅 clone）；没有
   benchmark，warm suite 时间与基线同量级与否未测。
7. **覆盖边界**：宽度只测了 5/8/12/16；没有非线性 spine、snapshot rollback、prune_ty 相关、
   深层嵌套 >2 层的样例；lvl>0 只测了一个形态（外层 binder 是 Nat 的 `probe`）。
8. `solve_trait_meta` 的 `debug_assert!(false, "trait meta probe was not an unsolved Flex")`
   是内部不变式护栏（只有 probe 不是 Flex 才走到，属 bug 才触发）；debug/test build 会 panic。
   未观测到。
9. 未跑全库 `cargo test`（按规则会 stack overflow）；未跑 `known_bug_pins` 其他钉。

## 7. 复现材料（`target/` 下，ignored）

- 最终输出备份：`target/natfix-verify/final-{freeze,extra,pin,lib,suites}.out`。
- 对抗 source：`target/natfix-verify/srcN2.typort`（嵌套）、`srcC.typort`（cast/SInt/Bits）、
  `srcB.typort`（Box/Sz）、`srcS.typort`（Score）、`lvlprobe1.typort`（仅 println(probe) 的
  基线静默错位证据）、`lvlprobe2.typort`（probe + probe 3）。
- baseline 对照：从 `target/natfix-baseline`（pre-fix 源码副本）用
  `cargo build --features l13a --bin l13a --target-dir F:/projects/hermes/ezl-natfix/target/natfix-verify/baseline-target`
  构建；输出 *fixed*.json / *baseline*.json 在同目录。
- 相关 `l13a check … --full-prelude --json` 命令：`target/natfix-verify/*.json`。

## 8. 本次 task-4 写集

- 新增 `tests/l13a_nat_param_freeze_extra_tests.rs`（6 tests）。
- 修改 `tests/known_bug_pins.rs`（仅 HDL004 pin：import Engine + 本地 `analyze_l13a` helper + 该 pin 的断言/注释/source）。
- 新增本文件 `docs/l13a-nat-param-freeze-verify.md`。
- 未改 `src/**`、未改其他 test/doc；未 git commit。
