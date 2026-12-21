# L13a Nat 类型参数冻结：回归复现清单

- 日期：2026-12-21
- worktree：`F:/projects/hermes/ezl-natfix`（branch `natfix`，`git rev-parse HEAD` = `d97c0df61e278aa330f7f25e0582b4cd726e26dc` = `d97c0df6`）
- 新测试：`tests/l13a_nat_param_freeze_tests.rs`（L13a only，5 条 `#[test]`）
- 运行：`cargo test --test l13a_nat_param_freeze_tests`
- 当前结果：**4 failed / 1 passed**。4 条按预期红（复现 bug），1 条 golden 绿；修好后 4 条**不改断言**转绿，golden 保持绿。

> 这些是「修复后契约」测试（post-fix contract），不是把 bug 行为钉成期望。
> HEAD 上红本身是复现证据：`lvl2ix` panic、悬空 `?meta` 泄漏、HDL004 宽度退化。
> **撤销条件**：根因修复落地后，4 条红测应无改断言转绿；若仍红，说明修复未覆盖该路径，
> 不得放宽断言来「修测试」。同理，第 5 条 golden 若变红，说明修复改变了既有示例输出。

## 0. 运行结果（HEAD d97c0df6）

~~~
cargo test --test l13a_nat_param_freeze_tests
~~~

~~~
running 5 tests
test lvl2ix_two_line_generic_add_repro ... FAILED
test generic_add_one_chain_does_not_freeze_the_nat_param ... FAILED
test box_sz_instance_nat_param_is_instantiated_at_runtime ... FAILED
test parameterized_module_reg_next_keeps_its_width ... FAILED
test adder_tree_example_output_unchanged ... ok

test result: FAILED. 1 passed; 4 failed; 0 ignored; 0 measured; 0 filtered out; finished in 4.35s
~~~

测试进程用 `--test-threads=4`。首次编译约 4m33s（`cargo test` 还要构建各 bin），测试本体 4.35s。

失败位置（`--nocapture` 关键行）：

1. `lvl2ix_two_line_generic_add_repro`：
   - `src/L13a_hybrid/mod.rs:804:5: lvl2ix: Lvl(0) out of range at Lvl(0)`
   - 测试 helper 捕获后报：`L13a panicked while elaborating (lvl2ix Nat-param freeze symptom): lvl2ix: Lvl(0) out of range at Lvl(0)`
2. `generic_add_one_chain_does_not_freeze_the_nat_param`：同 1 的 `lvl2ix` panic。
3. `box_sz_instance_nat_param_is_instantiated_at_runtime`：`assertion left == right failed ... got: "match ?21150 { case zero => 0; case succ(k) => k }\n"`（right 是 `2`）。
4. `parameterized_module_reg_next_keeps_its_width`：`regNext must declare an 8-bit register:` 后接 HDL004 warning + `reg d;` 的 module 输出。

> 取证备注：跑 `cargo test` 时同 worktree 的 `natfix-root` 正在做根因分析，
> `git status` 里 `src/L13a_hybrid/mod.rs` / `unification.rs` 有未提交的临时
> 调试代码（打印/扫描插桩，非语义改动）；`HEAD` 仍是 `d97c0df6`。下面 CLI 实测用的是 18:23 在干净树
> 上构建的 `target/debug/l13a.exe`，4 个失败位置与 cargo test 一致。

## 1. 复现清单（每条对应一条 `#[test]`）

| # | `#[test]` | 现在（HEAD）实际 | 修后期望 |
|---|---|---|---|
| 1 | `lvl2ix_two_line_generic_add_repro` | `Err(panic: lvl2ix: Lvl(0) out of range at Lvl(0))` | `Ok`；UInt[8] 值 2 个 `UBinOp::ubAdd`；`assign y = ((a + a) + a);` |
| 2 | `generic_add_one_chain_does_not_freeze_the_nat_param` | 同 1 的 `lvl2ix` panic | `Ok`；`assign y = ((a + 1) + 1);` |
| 3 | `box_sz_instance_nat_param_is_instantiated_at_runtime` | `match ?21150 { case zero => 0; case succ(k) => k }` | `2` |
| 4 | `parameterized_module_reg_next_keeps_its_width` | HDL004 警告 + `reg d;`（1 位） | 无 HDL004；`reg [7:0] d;` |
| 5 | `adder_tree_example_output_unchanged` | 现在通过（golden） | 逐字节不变（934 B） |

### 1.1 场景 1：两行 lvl2ix 复现（`lvl2ix_two_line_generic_add_repro`）

测试源（前两行是两行复现原文，后面追加 module 段做稳定的 `moduleTreeVL` 断言）：

~~~typort
def f[w: Nat](a: UInt[w]): UInt[w] = (a + a) + a
println(f[8] (UInt.mk(None, literal(0))))

module lvl2ixMod[w: Nat] {
    input a = UInt[w]
    output y = UInt[w]
    y := f(a)
}
println(moduleTreeVL(lvl2ixMod.create[8].tree))
~~~

不加 module 段、只有前两行的源也实测同样 panic（CLI 输入：`target/natfix_repro.typort`）。

现在实际（`l13a check <src> --full-prelude --json`，退出码 1）：

~~~
verdict = Err
error   = panic: lvl2ix: Lvl(0) out of range at Lvl(0)
output  = (空)
~~~

panic 点：`src/L13a_hybrid/mod.rs:804`（HEAD；加插桩后为 :833）
`assert!(x.0 < l.0, "lvl2ix: {x:?} out of range at {l:?}")`（`Lvl(0)` 越界）。

修后期望 / 断言：

- 直接 `println(f[8] (UInt.mk(None, literal(0))))` 的首行以 `UInt[8]::UInt.mk(` 开头，
  且含恰好 2 个 `UBinOp::ubAdd`（两个 `+` 都被降为 typed node）。
- 输出不含 `?`（悬空 meta 不得泄漏）。
- `moduleTreeVL` 段含 `input wire [7:0] a,`、`output wire [7:0] y`、
  `assign y = ((a + a) + a);`，且以 `module lvl2ixMod (` 开头。
- `Engine::L13a` 的 ERROR 诊断为空。

**同源固定宽度对照**（现在已 `Ok`，用来校准期望）：把 `f` 定义为
`def f(a: UInt[8]): UInt[8] = (a + a) + a` 后，值输出为单行、1259 字符，前缀
`UInt[8]::UInt.mk(Option[String]::None, Expr::tcore(...`，`UBinOp::ubAdd` ×2；
module 输出与上面同样的 4 行 `assign` 形式（104 字符）。所以这些断言不是凭空写的新 pretty 格式。

### 1.2 场景 2：`(a + 1) + 1` 泛型变体（`generic_add_one_chain_does_not_freeze_the_nat_param`）

~~~typort
def f[w: Nat](a: UInt[w]): UInt[w] = (a + 1) + 1
println(f[8] (UInt.mk(None, literal(0))))

module plusOneMod[w: Nat] {
    input a = UInt[w]
    output y = UInt[w]
    y := f(a)
}
println(moduleTreeVL(plusOneMod.create[8].tree))
~~~

现在实际：同 1，`Err(panic: lvl2ix: Lvl(0) out of range at Lvl(0))`。

修后断言：与 1 同构——值首行为 `UInt[8]::UInt.mk(...` 且 `UBinOp::ubAdd` ×2、
不含 `?`；module 输出含 `input wire [7:0] a,` / `output wire [7:0] y` /
`assign y = ((a + 1) + 1);`；`Engine::L13a` ERROR 诊断为空。
固定宽度对照 `(a + 1) + 1` 的 module 输出现在是 `assign y = ((a + 1) + 1);`。

### 1.3 场景 3：纯 Typort Box/Sz 的 meta 泄漏（`box_sz_instance_nat_param_is_instantiated_at_runtime`）

测试源（纯 Typort，无 HDL `UInt`）：

~~~typort
struct Box[width: Nat] {
    n: Nat
}
trait Sz[T] {
    def sz: Nat
}
impl[w: Nat] Sz[Box[w]] for Box[w] {
    def sz: Nat = match w {
        case zero => zero
        case succ(k) => k
    }
}
def f[w: Nat](b: Box[w]): Nat = b.sz
def main: Nat = let b: Box[3] = Box.mk zero; f b
println(main)
~~~

> 注：任务里的一行版 `trait Sz[T] { def sz: Nat }` / `impl ... { ... }` 直接喂解析器会
> `parse error: leftover token impl @ 62;66`（缺 decl 换行）。这里改成多行块后能解析，
> 并复现同一个 meta 泄漏，输出与任务给的 `match ?21150 ...` 完全一致。

现在实际（`verdict = Ok`，但输出是错的）：

~~~
match ?21150 { case zero => 0; case succ(k) => k }
~~~

修后期望：`out.trim() == "2"`，且不含 `?`。

**为什么不用 `contains("2")`**：旧输出 `?21150` 里本身就含字符 `2`，`contains("2")`
会在坏输出上假绿。所以断言是 `out.trim() == "2"`（等价于 `out == "2\n"`）。

### 1.4 场景 4：参数化 module 的 regNext 宽度（`parameterized_module_reg_next_keeps_its_width`）

~~~typort
module m[w: Nat] {
    input a = UInt[w]
    output y = UInt[w]
    let d = regNext(a)
    y := d
}
println(moduleTreeVL(m.create[8].tree))
~~~

现在实际（`verdict = Ok`，但带 warning 且位宽丢了）：

~~~
[hdl][warning] HDL004 [m] d: width is not a ground number — the signal degrades to 1 bit in the generated Verilog (frozen width, see docs/l13-typeclass-instance-nat-param-bug.md)
module m (
  input wire [7:0] a,
  output wire [7:0] y,
  input wire clk
);
  reg d;
  assign y = d;
  always @(posedge clk) begin
    d <= a;
  end
endmodule
~~~

修后期望 / 断言：

- 有一行恰好是 `  reg [7:0] d;`（`regNext` 建的寄存器保留 module 宽度）；
  不存在 `  reg d;` 这行。
- 输出不含 `HDL004`，且 `Engine::L13a` 的诊断里没有含 `HDL004` 的 WARNING。
- 端口/驱动仍正确：`input wire [7:0] a,`、`output wire [7:0] y`、`assign y = d;`。
- `Engine::L13a` ERROR 诊断为空。

背景见 `docs/l13-typeclass-instance-nat-param-bug.md` 的「复现 B」与
`src/prelude/hdl/hdl-signals.typort` 的 `RegNext[UInt[w]]`
（`newUIntRegNamed(name, w)` 里 `w` 冻结成非 ground）。

### 1.5 场景 5：`examples/hdl/13-adder-tree.typort` golden（`adder_tree_example_output_unchanged`）

修复前后都应通过。**现在通过**，把当前 L13a full-prelude 输出 934 字符 / UTF-8 944 B（36 行，含末尾换行）
原样嵌进测试的 `ADDER_TREE_GOLDEN`，`assert_eq!(out, ADDER_TREE_GOLDEN)`。
输出由 `l13a check examples/hdl/13-adder-tree.typort --full-prelude --json` 的 `output`
逐字节取得（不是拿 CLI 的带前缀文本拼的）。断言还要求 L13a ERROR 诊断为空。
这个 golden 是「修复不得扰动既有 `13-adder-tree` 输出」的护栏，不是失败复现。

## 2. 断言 / helper 设计

- `l13a_output(src)`：`catch_unwind(AssertUnwindSafe(|| L13a_hybrid::prelude::run_with_full_prelude(src, 0)))`。
  - `Ok(Ok(out))` → 返回；
  - `Ok(Err(e))` → `panic!("L13a returned Err instead of output: {}", e.0)`；
  - `Err(payload)` → `panic!("L13a panicked while elaborating (lvl2ix Nat-param freeze symptom): ...")`。
- `l13a_diagnostics(src)`：真 LSP 入口
  `Backend::new_with_engine(CapturingClient::default(), Engine::L13a)` → `load_prelude()`
  → `process_file(&uri, src, Some(1))`（也包 `catch_unwind`）→ 按 uri 过滤
  `Diagnostic`，`assert_no_error_diagnostics` 只筛 `DiagnosticSeverity::ERROR`。
- 断言选择：
  - 场景 1/2：直接值输出只断言结构性特征（前缀 `UInt[8]::UInt.mk(`、`UBinOp::ubAdd`
    ×2、无 `?`），不去 pin 1.2 KB 的整段 normal form；稳定的 `moduleTreeVL` 输出
    （`assign y = ...` + 端口宽度）做主要断言。
  - 场景 3：`trim() == "2"`（不用 `contains("2")`，见 1.3）。
  - 场景 4：按整行匹配 `  reg [7:0] d;`，并同时断言坏形态 `  reg d;` 不存在；
    `HDL004` 文本 + 诊断两条都查。
  - 场景 5：整段 golden 逐字节 `assert_eq!`。

## 3. `run_with_full_prelude` 与 panic 的行为（实测确认）

- 签名 `pub fn run_with_full_prelude(src: &str, path_id: u32) -> Result<String, Error>`，
  `Error(pub String, pub Option<Span<()>>)`；**它只捕获 `Result` 错误，不 `catch_unwind`**。
  `lvl2ix` 的 `assert!` 会沿调用栈 unwind 出来（libtest 测试线程会把它记为测试 failed）。
- `l13a` CLI 自己把整个 `run_with_full_prelude` 包在 `catch_unwind` 里，才得到
  `Err(panic: lvl2ix: Lvl(0) out of range at Lvl(0))` 这条文案（`src/bin/l13a.rs` `run_l13a`）。
- 所以测试里 `l13a_output` 显式 `catch_unwind`：现在红在预期文案；修后
  `Ok` 时还能继续走 Backend 诊断断言（不会在第一个 panic 处直接把整个测试进程带崩）。
- `Backend::process_file` 的 L13a 路径（`lib.rs::elaborate_l13a`）对每个 decl 的
  `infer` 有 `catch_unwind` → `internal error: L13a elaboration panicked: ...` ERROR 诊断；
  但 `println` 的 `infer.nf(...)` heavy 渲染在 catch 之外。测试 helper 同样再包一层
  `catch_unwind`，若 panic 变成可读的测试失败而不是静默。

## 4. 复现用本地 probe（`target/natfix-probe/`，未入库）

本次实测用的临时源都在 ignored 的 `target/natfix-probe/`（`s1_combined.typort`、
`s2_combined.typort`、`s3_box_sz.typort`、`s4_regnext.typort`、
`probe_fixed.typort`、`probe_mod1_fixed.typort`、`probe_mod2_fixed.typort`），
不进 git。每个场景的源已原样嵌在测试文件（见上）。CLI 命令形如：

~~~powershell
.\target\debug\l13a.exe check .\target\natfix-probe\s1_combined.typort --full-prelude --json
~~~

（上面的 CLI 实测用的是 18:23 在干净树构建的 exe；之后的 `cargo test` 会重建 exe。`--full-prelude` 对应 full prelude 35 文件，
`--json` 的 `output` / `error` 用作上面的逐字实测。）
