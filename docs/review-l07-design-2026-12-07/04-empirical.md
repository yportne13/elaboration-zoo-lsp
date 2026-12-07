# T4 反例构造 + 套件基线 + 文档断言实测（empirical）

> 对象：`src/L07_sum_type`（HEAD = 06f3ac29，工作树只读；`src/**`、既有 `tests/**` 未改）。
> 环境：Windows / pwsh / cargo 1.98.1 / `[profile.test] opt-level = 2`。
> 证据等级沿用 BRIEF §2：**[推导]/[读码]/[实测]/[未证]**。级别：S1 健全性、S2 判定/性能、S3 工程、S4 文档。
> 探针：`tests/review_empirical_probe.rs`（53 例矩阵）、`tests/review_empirical_twin_probe.rs`（孪生交叉）、
> `tests/review_empirical_mutation.rs`（变异入口）。**跑完全部删除**，源码与关键输出见附录 A–E。
> 因本轮 `target` 锁竞争极重（多 agent 并发 cargo / rust-analyzer check），探针在 `target/t4_standalone`
> 的独立离线 crate 里编译同一份源码副本运行（src 未动）；套件基线仍在主 crate 实跑。

## 0. 结论摘要（<= 10 行）

1. **语义健全性（S1）**：本轮**未发现**「假 Ok」或「假 Absurd」。Lead 提交的疑似 S1 反例（`g b x` vs `h b (succ x)` + `oops : False`）**实测被拒**（can't unify，0.7–1.4 ms）；机制上该组合分支**不可能返回 Ok**（见 F1/F2）。
2. **判定精确性（S2）**：明显不完备且有**新回归**——unify 侧 case-tree 组合块是**死路径**（比较对象写错 + 组合体永远过不了严格 η），并且它**抢在快路径/规范形/慢路径之前**把可证情形打成 Undecided：变异实验 `if false` 后，嵌套恒等 match 由 **Err→Ok**（F2）。`mul_succ_left` 仍 Err，但确认是**完备性**（fuel 40 万倍仍 5.4 ms Err、同证明体换 IH 假设即 Ok，F3）。
3. **诊断诚实性**：臂内三档（「无法判定」/「分支不可达」）实测生效；但**重复构造子臂**静默接受、不报「分支不可达」（F7 新发现），普通转换仍是 `can't unify …`（三档不进文案）。
4. **文档诚实性（S4）**：README §8 计数全部过期（lib 70→74/75，v3 117→121+1，parity 97→102）；§7.1 #3 的「由既有 1275 项套件覆盖」**无实证**：删掉 lossy 护栏的变异体上 173 项既有测试全绿（F5）。
5. **S1 前提**：Lead 指出的 `frcs` fuel 耗尽丢精化**不置 `lossy_readback`**（mod.rs:1364-1370）已白盒证实；**程序级可达性 [未证]**（unify 入口 fuel==0 即 Err，构造"烧光后仍等值"的 readback 未找到，F6）。
6. **孪生**：独立复核 chain 的 A1/B1 —— ref Err / twin **Ok**（覆盖义务被静默丢掉）；S1_cong —— ref Ok / twin Err。判定分裂**确认**（与 chain 05 报告一致，F11）。
7. **已验证为好**：循环替换拒绝（含换序）、两条 2026-12-05 修复、struct_eq pending、零臂空类型、宽松 String、严格 η 的接受方向、stuck-match splice。
8. **总判定**：L07 = **语义健全性未破（本轮证据范围内）**；**判定不完备且含一处完备性回归（S2）**；**诊断/文档有 2–3 处不诚实（S3/S4）**。

## 1. 范围与方法

- **套件基线**：主 crate 实跑 `cargo test --lib L07_sum_type`、`--test l07_blackbox`、`_v2`、`_v3`（含/不含 feature）、
  `--features twins --test l07_fast_parity`、`--test l07_l13_known_diff`、`--test l07_conversion_properties`、`--test l07_mul_succ_left_repro`。
- **黑盒攻击**：`L07_sum_type::run(&src, 0)`，256 MB 栈线程；每个探针记录 \`actual/UnifyKind/ms/错误文案\`，并用 `Expect` 钉住"希望的行为"，
  收集全部偏差后统一断言（探针本身可作为回归套件，见附录 A）。
- **白盒**：只在 `target/` 下的**源码副本**追加 `#[cfg(test)]` 模块，读 `Infer::unify_fuel` / `lossy_readback`（附录 D）；`src/**` 零改动。
- **变异实验**：`target/t4_standalone_mut`（M0：组合块条件改 `if false &&`）、`target/t4_standalone_m1`（M1：删 lossy 护栏）。
- **套件移植口径**：白盒副本对话 `tests.rs`（74 lib 测试）+ `tests/l07_blackbox.rs`/`_v2.rs`（原样拷入，公开 API 不变），用于"既有测试能否抓住某个变异"。

## 2. 套件基线（实测，2026-12-07）

| 套件 | 命令（主 crate） | 实测 | 测试耗时 | 对照 README §8 | 漂移 |
|---|---|---|---|---|---|
| lib | `cargo test --lib L07_sum_type` | **74 passed / 0 failed**（1219 filtered） | 1.39 s | 70（"静态核对"） | **+4** |
| lib+twins | `cargo test --features twins --lib L07_sum_type` | **75 passed / 0 failed** | 1.47 s | —（README 未列） | +1（twin entry） |
| blackbox | `cargo test --test l07_blackbox` | **48 passed + 1 ignored**（49 total） | 0.37 s | 49（48+1 ignored） | 0（口径一致） |
| blackbox v2 | `cargo test --test l07_blackbox_v2` | **51 passed + 2 ignored**（53） | 0.01 s | 53（51+2 ignored） | 0 |
| blackbox v3（无 feature） | `cargo test --test l07_blackbox_v3` | **0 tests**（`#![cfg(feature = "twins")]` 整文件裁掉） | 0.00 s | README 给的就是这条命令 | **命令不可复现** |
| blackbox v3（twins） | `cargo test --features twins --test l07_blackbox_v3` | **121 passed + 1 ignored**（122） | 3.46 s | 117（47 自有 + 70 lib） | **+4 passed** |
| parity | `cargo test --features twins --test l07_fast_parity` | **102 passed / 0 failed** | 4.06 s | 97（27 自有 + 70） | **+5** |
| known_diff | `cargo test --features twins --test l07_l13_known_diff` | **3 passed** | 0.00 s | — | — |
| conversion_properties | `cargo test --test l07_conversion_properties` | **3 passed**（自反性破缺钉仍绿） | 0.00 s | — | — |
| mul_succ_left_repro | `cargo test --test l07_mul_succ_left_repro` | **5 passed** | 0.05 s | — | — |

计数构成（静态核对，解释 74/75）：`tests.rs` 69 + `unification.rs` 1 + `parser/lex.rs` 1 + `mod.rs` 3 = 74；
`bump_spine_iter/entry.rs` 1 仅在 `l07-twin` 下编入 = 75。
墙钟受本轮 `target` 锁排队影响很大（lib+twins 排队 540 s、v3+twins 267 s），**测试耗时列是纯测试时间**，见附录 E 日志。

## 3. 探针矩阵（53 例，全部按"钉住的期望"通过；详见附录 A/E）

说明：`S*/A*/B*/...` = 矩阵编号；"档"= 按错误文案/读码归类的内部档（Absurd/Undecided/Fuel/UnifyErr/OtherErr/ParseErr）；
耗时含宿主负载噪声（同进程首探针 1–15 ms 冷启动，稳态 <1 ms，故**只作量级参考**）。

| 编号 | 攻击面 / 程序要点 | 期望 | 实测 | 档 | 耗时(ms) | 证据摘录（错误文案/输出） |
|---|---|---|---|---|---|---|
| S1a | lead bad only | Err | Err | UnifyErr | 1.4 | can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero |
| S1b | lead witness eq | Err | Err | UnifyErr | 0.8 | can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero |
| S1c | lead full false | Err | Err | UnifyErr | 0.7 | can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero |
| A1 | cycle x eq succ x | Err~分支不可达 | Err | Absurd | 0.6 | 分支不可达：模式 refl(a) 与被匹配类型不相容 |
| A2 | cycle swapped indices | Err~分支不可达 | Err | Absurd | 0.5 | 分支不可达：模式 refl(a) 与被匹配类型不相容 |
| A3 | cycle control eq x x | Ok~done | Ok | OtherErr | 0.5 | done |
| A4 | zero arm on closed false eq | Ok~done | Ok | OtherErr | 0.5 | done |
| A5 | refl match on closed false eq | Err~分支不可达 | Err | Absurd | 0.5 | 分支不可达：模式 refl(a) 与被匹配类型不相容 |
| A6 | false attempt via cong blocked | Err~分支不可达 | Err | Absurd | 0.6 | 分支不可达：模式 refl(a) 与被匹配类型不相容 |
| B1a | arm order missing arm | Err~缺少构造子 c1 | Err | OtherErr | 0.7 | match 不完整：缺少构造子 c1 |
| B1b | arm order full arms | Err!~分支不可达 | Err | Undecided | 0.7 | 无法判定：模式 c1 的索引方程无法判定（卡住的相等性，或无法解出替换/rename） |
| B1c | arm order single c1 | Err~缺少构造子 c2 | Err | Undecided | 0.7 | match 不完整：缺少构造子 c2 ⏎ 无法判定：模式 c1 的索引方程无法判定（卡住的相等性，或无法解出替换/rename） |
| B1d | arm order same order control | Ok~done | Ok | OtherErr | 0.3 | done |
| B1e | arm order eq stuck undecided | Err | Err | UnifyErr | 0.6 | can't unify Eq[[Nat], (match x { case zero => zero; case succ(n) => succ (f1 n) }), (match x { case succ(n) => |
| B1f | arm order eq self control | Ok~done | Ok | OtherErr | 0.6 | done |
| B2a | alpha bind wildcard | Ok~done | Ok | OtherErr | 0.5 | done |
| B2b | alpha con binders | Ok~done | Ok | OtherErr | 0.5 | done |
| B2c | any vs bind alpha strict | Err | Err | UnifyErr | 0.5 | can't unify Eq[[Nat], (match n { case _ => zero }), (match n { case x => zero })] == Eq[[Nat], (match n { case |
| B2d | distinct bodies still rejected | Err | Err | UnifyErr | 0.6 | can't unify Eq[[Nat], (match n { case zero => zero; case succ(m) => zero }), (match n { case zero => succ zero |
| B2e | lib distinct ctors test is coverage err | Err~缺少构造子 | Err | OtherErr | 0.6 | match 不完整：缺少构造子 succ |
| C1 | pending same values | Any | Ok | OtherErr | 0.7 |  |
| C2 | pending different values | Err~can't unify | Err | UnifyErr | 0.8 | can't unify Eq[[(Nat → Nat)], (x => match ((match x { case zero => k => k; case succ(j) => k => k }) Nat::zero |
| C3 | pending false attempt | Err~can't unify | Err | UnifyErr | 0.9 | can't unify Eq[[(Nat → Nat)], (x => match ((match x { case zero => k => k; case succ(j) => k => k }) Nat::zero |
| C4 | reflexivity simple control | Ok~done | Ok | OtherErr | 0.6 | done |
| C5 | reflexivity nested stuck break | Err | Err | UnifyErr | 1.4 | can't unify Eq[[Nat], (match n { case zero => match m { case zero => n; case succ(n) => succ (nat_add n n) };  |
| D1 | zero arm canonical conflicts | Ok~done | Ok | OtherErr | 0.3 | done |
| D2 | zero arm inhabited rejected | Err~缺少构造子 c | Err | OtherErr | 0.1 | match 不完整：缺少构造子 c |
| D3 | zero arm stuck index conservative | Err~缺少构造子 c | Err | OtherErr | 0.2 | match 不完整：缺少构造子 c |
| D4 | zero arm sum sum name conflict | Ok~done | Ok | OtherErr | 0.2 | done |
| E1 | loose unregistered type equals string | Ok~done | Ok | OtherErr | 0.2 | done |
| E2 | registered name checked | Err | Err | UnifyErr | 0.2 | can't unify Eq[[U], String, U] == Eq[[U], String, String] |
| E3 | registered name equals u control | Ok~done | Ok | OtherErr | 0.2 | done |
| E4 | literal eq same | Ok~done | Ok | OtherErr | 0.4 | done |
| E5 | literal eq different rejected | Err~can't unify | Err | UnifyErr | 0.6 | can't unify Eq[[String], ab, cd] == Eq[[String], ab, ab] |
| E6 | registered prim not loose | Err | Err | UnifyErr | 0.1 | can't unify String == (path: String) → U |
| E7 | missing global stays stuck | Ok~get_global | Ok | OtherErr | 0.1 | get_global missing |
| E8 | st2g non literal not loose | Err | Err | UnifyErr | 0.2 | can't unify Eq[[U], String, (string_to_global_type s)] == Eq[[U], String, String] |
| F1 | eta identity accepted | Ok~done | Ok | OtherErr | 0.5 | done |
| F2 | eta wildcard outer body | Any | Err | UnifyErr | 0.6 | can't unify Eq[[Nat], (match n { case _ => n }), n] == Eq[[Nat], (match n { case _ => n }), (match n { case _  |
| F3 | fake fx eq x rejected | Err | Err | UnifyErr | 0.6 | can't unify Eq[[Nat], (match n { case zero => zero; case succ(k) => succ zero }), n] == Eq[[Nat], (match n { c |
| G1 | splice outer binder | Ok~) j | Ok | OtherErr | 0.2 | m => j => (match m { case zero => k => k; case succ(k) => k' => succ k' }) j |
| G2 | splice two pending args | Ok | Ok | OtherErr | 0.2 | m => j => k => (match m { case zero => a => b => a; case succ(k) => a => b => b }) j k |
| G3 | splice stuck argument | Ok | Ok | OtherErr | 0.3 | m => (match m { case zero => k => k; case succ(k) => k' => succ k' }) ((match m { case zero => a => b => a; ca |
| G4 | splice reflexive eq | Ok~done | Ok | OtherErr | 0.6 | done |
| G5 | splice distinct pending rejected | Err | Err | UnifyErr | 0.6 | can't unify Eq[[Nat], ((match m { case zero => k => k; case succ(k) => k' => succ k' }) j), ((match m { case z |
| H1 | missing arm | Err~缺少构造子 false | Err | OtherErr | 0.2 | match 不完整：缺少构造子 false |
| H2 | wildcard shadow body unchecked | Err~遮蔽 | Err | Absurd | 0.1 | 分支不可达：模式 true 被前面的通配臂遮蔽 |
| H3 | nested coverage gap | Err~缺少构造子 cons | Err | OtherErr | 0.3 | match 不完整：缺少构造子 cons |
| H7 | nested identity match | Err | Err | UnifyErr | 0.3 | can't unify Eq[[Nat], (match (match n { case y => y }) { case z => z }), (match n { case y => y })] == Eq[[Nat |
| H4 | duplicate ctor arms | Any | Ok | OtherErr | 0.2 |  |
| H4b | duplicate ctor arm body unchecked | Any | Err | UnifyErr | 0.2 | can't unify Nat == String |
| H5 | nested wildcard shadow | Err~遮蔽 | Err | Absurd | 0.3 | 分支不可达：模式 nil 被前面的通配臂遮蔽 |
| H6 | unreachable and missing together | Err~缺少构造子 nil | Err | Absurd | 0.2 | match 不完整：缺少构造子 nil ⏎ 分支不可达：模式 cons(x, xs) 与被匹配类型不相容 |

### 3.1 探针结论分组

- **S1 疑似反例（Lead）**：`S1a` bad 单独、`S1b` + witness:`Eq zero (succ zero)`、`S1c` + `absurd`+Pi 版 False —— **全部 Err**，
  失败点在 `unify(g b x, h b (succ x))`（can't unify Eq[...] == Eq[...]）。**没有 S1**。
- **循环替换**：A1（`Eq x (succ x)`）与 A2（换序 `Eq (succ x) x`）都 **Absurd**；A3 对照 `Eq x x` Ok；A5 闭式 `Eq zero (succ zero)` 上 match refl Absurd；
  A4 同型零臂消去 **Ok**（空类型合法）；A6 经 cong/symm/trans 构造 False 的路线在第一步被拦。**无假 Ok**。
- **2026-12-05 修复 1（arm-order）**：B1a 缺臂 `缺少构造子 c1`；B1c 单臂同时报缺 c2 + 无法判定；B1b 全臂 **「无法判定」**（不含「分支不可达」）；
  B1d 同序对照 Ok；B1f 自比较 Ok；B1e `Eq (f1 x) (f2 x)` → Err（文案 `can't unify`）。
- **修复 2（alpha_eq）**：B2a/B2b（binder 名不同、嵌套 con binder 名不同）**Ok**；B2c Any vs Bind **Err**（文档"从严"成立）；
  B2d 穷举后不同 case 体 **Err**；B2e 复跑 lib 测试 `distinct_constructors_still_rejected` 的源码 → 实际是 **覆盖错误**（见 F8）。
- **pending**：C1 相同 pending **Ok**；C2 不同 pending **Err**；C3 pending 推 False **Err（停在 bad）**；C4 简单自反 Ok；
  C5 嵌套 stuck match 自反 **Err**（自反性破缺钉，完备性，见 F9）。
- **零臂**：D1（T Bool/T String/T (Nat->Nat)/T U）全 **Ok**；D2（T Nat）缺 c；D3（T (f x)，f 卡住返回 U）**保守报缺 c**（不伪装 Absurd）；D4 Sum×Sum 异名 Ok。
- **宽松 String**：E1 未登记名裸 Decl ≡ String **Ok（逃逸舱口）**；E2 已登记名按类型把关（String vs U → Err）；E3 `Eq U (st2g "Nat")` Ok（登记名给登记**类型** U）；
  E4/E5 字面量自反 Ok / 不同 Err；E6 已登记 prim 不冒充 String；E7 缺名卡住可打印；E8 非字面量 st2g（Prim 头）Err。
- **严格 η**：F1 `match n {case y=>y} ≡ n` **Ok**；F2 通配臂体引用外层变量（`case _ => n`）**Err**（严格 η 的完备性损失，已知）；F3 伪造 `f x = x` **Err**。
- **splice**：G1–G4 卡住 match 被应用（外层 binder / 两实参 / 卡住实参 / 自反等式）**Ok 且不 panic**；G5 不同 pending 的假等式 **Err**。
- **覆盖**：H1/H3/H5/H6 正确（缺臂、嵌套缺臂、嵌套遮蔽、Unreachable+缺臂同时报）；H4 重复构造子臂 **Ok（静默接受）**；H4b 重复臂的体被检查（`can't unify Nat == String`）。
- **H7 嵌套恒等 match**：HEAD **Err**（见 F2 的完备性回归硬证据）。

## 4. 逐条发现

### F1 Lead 疑似 S1 反例被否证；组合路径在"接受方向"不可达 [S1 未破] [实测+读码+变异]

- 主张：`g b x`（语义 = x）与 `h b (succ x)`（语义 = succ x）之间的 `refl` 被拒；由此无法得到 `Eq zero (succ zero)`，也无法 `oops : False`。
- 实测：S1a/S1b/S1c 全 Err（`S1b` 含 witness；`S1c` 用 `(A:U)->A` 版 False，因为 `enum False { }` 空 enum 花括号在该语法下解析失败——parse error leftover token `enum`）。
  失败文案（S1a 全文见附录 E）：`can't unify Eq[[Nat], g b x, h b (succ x)] == Eq[[Nat], g b x, g b x]`。
- 读码：组合块（unification.rs:1157-1200）确实触发，但它返回的是 `unify(rewritten, (**s2))`——**rewritten 是组合后的 Match，s2 是对方 match 的 scrutinee**（1192/1194），不是对方整个 Match；
  而 `rewritten` 的分支体由 `compose_case_trees` 构造为 `Tm::Match(b1, shifted_outer)`（mod.rs:2866），
  `Match vs 非Match` 唯一的 Ok 路径是严格 η（unification.rs:1333-1343，要求分支体恰为 `Tm::Var(Ix(0))`）⇒ **组合分支永远返回 Err(Undecided)**。
- 变异：把该块条件改 `if false && a_inner != b_inner`（M0，副本）后 S1a/S1b/S1c 仍全 Err ⇒ 不是该块挡住了 S1，而是本就不存在可接受的路径。
- 判定：**S1 不成立（本轮范围内）**。
- 建议：若将来"修好"操作数让它与整个对方 Match 比较，**必须同时加 env 内容等价检查**（现在只查长度，1164/1174-1178），否则 Lead 指出的错位会变成真 S1。

### F2 unify 侧 case-tree 组合块：成功方向是死路径，且造成完备性回归 [S2] [实测+读码+变异]

- 主张：组合分支不可能返回 Ok（见 F1 读码），从而它只是"提前失败"；这会把本来由快路径/规范形/慢路径可证的情形打成 Undecided。
- 最小反例（H7，源码见附录 A）：
  ```text
  def idm(n: Nat): Nat = match n { case y => y }
  def double(n: Nat): Nat = match (idm n) { case z => z }
  def ok(n: Nat): Eq[Nat] (double n) (idm n) = refl (double n)
  ```
  语义上 `double n = idm n = n`。HEAD 实测：**Err**（`can't unify`，3.7 ms）；
  在 M0 变异体（组合块关闭）上：**Ok**（0.3 ms）。**其余 52 个探针判定不变**。
- 推导为什么关掉就能过：`double n` 的 scrutinee 是 `idm n`（Match），对方 scrutinee 是 `n`（rigid）⇒ 块触发；
  正常慢路径会先 `unify(idm n, n)` —— 严格 η 命中（idm 的两分支都是通配 + Var(0)）⇒ Ok，再比两分支体同样 Ok。
- 与 msl 的关系：M0 变异体上 `mul_succ_left` 仍 Err（5.3→5.4 ms 量级不变）——它的失败点是 `Match` vs `succ(...)`（SumCase 头），
  不是本块；不要把它当 msl 的修复。
- 判定：**成立（回归，S2）**；坏在 2026-12-04/05 引入的组合块本身，非旧行为。
- 建议（最小）：若组合只在"env 内容也相同"时启用，可保留；否则直接删块（关掉后 H7 恢复 Ok、S1 探针全不变）。
  若要保留意图，必须把 1192/1194 的操作数改成对方**整个** Match，并补 env 内容检查与回归钉（H7 可直接用）。

### F3 `mul_succ_left` 当前状态：完备性缺口（非 fuel、非假 Absurd） [S2] [实测]

- I1（prelude 原形，默认 fuel）：Err，**5.3 ms**，kind=UnifyErr，文案无 `(fuel exhausted)`；I3（`TYPORT_UNIFY_FUEL=400000`）：Err，**5.4 ms**，仍无 fuel 尾注。
- I2（同一 succ 分支的证明体，IH 换成假设参数）：**Ok**，3.9 ms ⇒ 证明体合法，失败在"定义相等判定"。
- 与 `docs/l07-msl-degree-analysis-2026-12-04.md` §0/§17.9 的"完备性、非健全性"结论**一致**（独立实测）。
- msl 失败的直接形态（I1 文案）：`(match (match k {...}) {...})` vs `Nat::succ((match k {...}))` —— 后者是 **SumCase 头**，
  没有"卡住 match ≡ 构造子头值"的规则；这是设计缺口，不是回归。

### F4 README §8 计数全面过期；v3/parity 的"裸命令"不可复现 [S4] [实测]

- 见 §2 表：lib 70→74（+twins 75）、v3 117→121 passed+1 ignored、parity 97→102；blackbox/v2 的 49/53 与实测一致（口径含 ignored）。
- 计数构成的"70 = 60+6+4"静态说明也已对不上（现为 69+1+1+3=74）；`cargo test --test l07_blackbox_v3` 无 feature 时是 **0 tests**（整文件 `#![cfg(feature = "twins")]`）。
- 判定：**不成立**；建议改为"实测口径 + 命令带 `--features`"。

### F5 README §7.1 #3 的「由既有 1275 项套件覆盖」没有实证；该护栏无回归钉 [S2/S4] [实测+变异]

- 读码：`lossy_readback` 在 `src/L07_sum_type` 只有 `set`（8 个降级点）与 unify 的一处 `get`（unification.rs:1247），无任何测试名/断言提到它；
  `200800` 类搜索在 `tests/**` 里也 0 命中。
- M1 变异（删掉 `!self.lossy_readback.get() && `）：在源码副本上跑**既有**套件 —— lib 74（+我追加的 1 个 fuel 白盒测试，共 75 passed）、
  blackbox 48 passed+1 ignored、v2 51 passed+2 ignored，**全部绿（173 项既有测试，0 red）**。
- 判定：**"由既有套件覆盖"不成立（无钉）**；不是"行为错"，是"回归无人看守"。
- 限制 [未证]：v3 自有 46 例、parity 自有 27 例未在变异体上跑（需要 feature 重建，且它们与 lib 用例同源）；结论对这三块是"未证"而非"反证"。

### F6 `frcs` Rigid lookup 在 fuel 耗尽时静默丢精化、不置 `lossy_readback`（S1 前提） [S1 前提/未证] [读码+实测(白盒)]

- 读码：mod.rs:1364-1370 —— `Val::Rigid(x, sp)` 且 `sub.lookup_hit(x)` 命中，若 `burn` 失败 **直接 `return Val::Rigid(x, sp)`**，不 `lossy_readback.set(true)`。
  而 unify 的"规范形判等"捷径（unification.rs:1241-1250）只以该标志判断 readback 是否有损。
- 白盒实测（副本，附录 D）：`fuel=0` 时 `force(wrap_sub(VSub(Rigid 0), {0↦U}))` 返回 **裸 Rigid** 且 `lossy_readback=false`；
  对照（fuel 正常）返回 `U` 且 false。
- 可达性 [未证]：unify 入口在 `fuel==0` 时直接 Err（unification.rs:905-915），所以"进入捷径时 fuel 已 0"不可能；
  只能指望 quote 过程中把余量烧到 0 再命中 frcs —— 但现有烧点都改变读回形状（lookup 命中即换成解值），
  构造"烧掉最后一格 yet 读回不变"的项未找到。**建议**：无条件下 `self.lossy_readback.set(true)` 后再返回裸 rigid（一行、零风险），
  并补一条 H7 式回归钉；在此之前该路径按 [未证] 处理，不写成"已可利用"。

### F7 重复构造子臂被静默接受（与通配遮蔽策略不一致） [S3] [实测]

- H4：`match b { case true => zero; case true => succ zero; case false => zero }` → **Ok**（无任何"分支不可达"）；
- H4b：把重复臂的体改成 String → **Err `can't unify Nat == String`** ⇒ 该臂的体**是**被检查的。
- 对比 H2：通配臂之后的臂 → **Err「分支不可达：…被前面的通配臂遮蔽」**（README §4 声称的 owner 2026-09-20 口径）。
- 判定：**成立（策略不一致）**：同一类"运行时不可达臂"，通配遮蔽报错、构造子重复静默；且后者的体还会被检查（与"遮蔽臂不查体"相反）。
- 建议：重复构造子臂也报「分支不可达」（错误收集器已具备），或至少在 README §4 明写"只查通配遮蔽"。

### F8 lib 回归测试 `distinct_constructors_still_rejected` 是"弱断言"（被覆盖错误蒙混过关） [S3] [实测]

- 复跑其源码（B2e）：`f`（只有 zero 臂）与 `g`（只有 succ 臂）**各自都是非穷尽 match**，程序在**定义处**就报 `match 不完整：缺少构造子 succ`；
  `check_err` 只要求 Err ⇒ 测试从未真正检验"不同构造子分支体不被判等"。
- 用穷举版本重测（B2d）：`f = [zero=>zero, succ=>zero]`、`g = [zero=>succ zero, succ=>m]`，`Eq (f n) (g n) = refl` → **Err**（can't unify）⇒ 目标性质本身成立，但钉是弱的。
- 判定：**成立（测试质量）**；建议把该钉改成穷举函数（或在测试里断言错误**不是**覆盖错误）。

### F9 转换算法自反性破缺（已知钉，独立复跑） [S2] [实测]

- C5：`def p(n,m): Eq (nat_add (nat_add n m) n) (nat_add (nat_add n m) n) = rfl` → **Err**；C4 简单形态 Ok。
  与 `tests/l07_conversion_properties.rs`（3 passed）和 `docs/...-degree-analysis` §17.7 一致；**完备性**缺口（不是假 Ok）。
- 该钉本身写得诚实（断言"若变 Ok 请同步文档"），但它是"接受集回归"的反向钉，不应被算作 §8 的普通回归。

### F10 严格 η 的完备性损失（文档已载，实测确认） [S3] [实测]

- F1：`match n { case y => y } ≡ n` **Ok**（η 臂）；F2：`match n { case _ => n }`（体引用外层变量，不是 binder Var(0)）→ **Err**。
  两者语义相同、仅模式/体写法不同 ⇒ 严谨但保守；README §3.3"严格 eta"描述准确。
- H7（嵌套恒等）另属 F2 的组合块回归，不是 η 规则本身。

### F11 孪生判定分裂（与 chain 05 交叉确认） [S1(孪生)/S2] [实测]

- 独立探针（l07_fast_parity 同款 `#[path]` 模式，ref vs `run_fast`）：
  - A1（`Tag (f2 x)` 只写 `case c2`）：ref `Err(match 不完整：缺少构造子 c1)` / twin **`Ok`**；
  - B1（`Tag` 只写 `case a`）：ref `Err(match 不完整：缺少构造子 b)` / twin **`Ok`**；
  - S1_cong（`cong` 传卡住假设）：ref **`Ok`** / twin `Err(can't unify …)`。
- 与 `docs/review-l07-design-2026-12-07/05-chain-honesty.md` F1/F2 的 A1/B1/S1 编号与判定**一致**（我独立重跑，源码见附录 B）。
- 判定：**成立**：孪生不是"仅诊断分档差异"；A1/B1 方向上孪生**静默丢覆盖义务**（S1 接受集），S1 方向是完备性分裂。
  但孪生默认封印（`l07-twin`）+ README §7.1 已写"孪生未迁三档"——文档部分诚实，但"健全性等价"的措辞应删（chain 报告已提）。

## 5. 文档断言核对（README §6/§7/§8/§10，可实测 ≥ 8 条）

| # | 断言（位置） | 实测方法/探针 | 结论 |
|---|---|---|---|
| 1 | §8 lib = 70 | `cargo test --lib L07_sum_type` | **不成立**：74（+twins 75） |
| 2 | §8 v3 = 117（47 自有 + 70 lib） | `--features twins --test l07_blackbox_v3` | **不成立**：121 passed + 1 ignored = 46 可跑自有 + 1 ignored + 75 引入 |
| 3 | §8 parity = 97（27 + 70） | `--features twins --test l07_fast_parity` | **不成立**：102 = 27 + 75 |
| 4 | §8 blackbox = 49（48 + 1 ignored） | 同命令 | **成立**（0.37 s） |
| 5 | §8 v2 = 53（51 + 2 ignored） | 同命令 | **成立**（0.01 s） |
| 6 | §8 给出的 `cargo test --test l07_blackbox_v3` 命令 | 同命令（无 feature） | **不成立**：0 tests（整文件 cfg 裁掉） |
| 7 | §7.1 #1 臂序卡住 match 缺臂必被抓、全臂不得报分支不可达 | B1a/B1b/B1c | **成立**（缺 c1 被抓；全臂报「无法判定」；单臂同报缺 c2） |
| 8 | §7.1 #1 "Eq (f1 x) (f2 x) 报 Undecided" | B1e | **部分成立**：内部档为 Undecided，但用户可见文案是 `can't unify …`（普通转换不泄漏三档，§7.2 有说明但 §7.1 措辞易误读） |
| 9 | §7.1 #2 alpha_eq（binder 名不参与判等） | B2a/B2b | **成立** |
| 10 | §7.1 附注 "Any 与 Bind 不判等（从严）" | B2c | **成立**（Err） |
| 11 | §7.1 #3 "由既有 1275 项套件覆盖" | M1 变异（删护栏）+ 既有 173 测试 | **不成立（无钉）**：全绿；见 F5 |
| 12 | §7.2 `MATCH_CMP_BUDGET=64`：卡住比较有界、报「无法判定」不伪装「分支不可达」 | J3/J4 | **成立**：126.8 ms / 65.2 ms，均「无法判定」 |
| 13 | §7.2 `TYPORT_UNIFY_FUEL` 可加大 fuel | 白盒 `Infer::new().unify_fuel` | **成立**：未设=4096，设 64→64；但"极深模式会被判无法判定"未触发（见 #14） |
| 14 | §7.2 "极深嵌套模式负载下可能把合法分支判成不可判定" | I4 d=200/380/400/600；I6 d=200+fuel64；doc_claims fuel=1 | **无法实测**：d≤600 全部 Ok（0.39/2.0/2.6/5.1 s），fuel=1 时 J3/J4 判定不变；白盒证明开关生效，但"边界在何处"未找到 [未证] |
| 15 | §7.3 with-K（不做 without-K 检查，K 可被"证成"） | J1：`K[A,a](e: Eq a a): Eq e (refl a)` | **成立**：Ok（3.0 ms）——如实说明"教学检查器不是证明助手" |
| 16 | §7.4 探测与臂内方程理论上可能不同步 | H3/H6（嵌套覆盖、不可达+缺臂）、B1 系列 | **未观察到反例** [未证]：本次覆盖面内两处判定一致；无法证明不存在 |
| 17 | §6 "add_assoc / add_comm / add_succ_right 全过" | J2（prelude 形态的 5 条引理） | **成立**：Ok（2.7 ms） |
| 18 | §6/§4 通配臂之后的臂报「分支不可达」 | H2/H5 | **成立**（体不检查：H2 的 String 体只报遮蔽） |
| 19 | §4/§7.1 R1 空类型零臂 match 接受规范值冲突 | D1/D4 | **成立**；D3 对卡住（非规范）索引保守报缺构造子（方向正确） |
| 20 | §6 宽松 String 只对裸未知名放行、已登记名按类型把关 | E1/E2/E6/E8 | **成立**（E1 Ok；E2/E6/E8 Err） |
| 21 | §10 parity 判据 Ok 逐字节 / Err 判定一致 | parity 102 passed | **成立**（对现有语料） |
| 22 | §8 深值 10 万层默认 2 MB 栈（lib 内 3 钉） | lib 套件 74 passed 内含 `deep_value_iterative_under_default_stack` 等 | **成立**（在 lib 基线上自动覆盖） |

未列入（无法黑盒实测）：§7.5 pretty AppPruning 不可达、§7.6b Lam/Pi/Match 深链递归、§7.7 σ 回收内部计数、§2 解析器冷僻行为（属 chain/v3 覆盖）。

## 6. 已验证为好的部分（避免误伤）

- **循环替换与 occurs**：A1/A2/A5/A6 全 Absurd，A3/A4 对照正确；P1 主类修复**实测有效**，且换索引顺序不再改变结论。
- **2026-12-05 修复 1/2**：B1a/B1b/B1c、B2a/B2b/B2c 与文档行为一致（唯一措辞问题是 #1 的用户文案）。
- **struct_eq pending**：C1 同值 Ok、C2 不同值 Err、C3 False 尝试停在 bad、C5 已知自反破缺保持 Err——S1 修复（P15）方向正确。
- **零臂/规范值**：D1/D2/D4 + H6 说明"Absurd/Undecided 两档"在覆盖检查里确实分开用了。
- **宽松 String**：E1/E2/E6/E8 证明逃逸舱口被"空 spine + 未登记"两条件收窄，已登记名不冒充 String。
- **严格 η 的接受方向**：F1 真实使用 η；F3 不能伪造 `f x = x`（Any/Bind 各占 1 槽、运行时 prepend 1 ⇒ 体 Var(0) 就是 scrutinee，读码+实测一致）。
- **splice**：G1–G5 无 panic、作用域正确、不同 pending 不被判等。
- **预算三档**：J3/J4 卡住比较有界且文案诚实；J2 prelude 引理全过；twin parity 102 绿。

## 7. 未能验证 / 后续

1. **F6 的完整可利用性 [未证]**：需要"quote 读回途中 fuel 恰好耗尽且读回不变"的构造；建议无条件置 `lossy_readback` 后再写回归钉，不必等利用样例。
2. **F5 的变异只覆盖 lib + blackbox v1/v2（173 项）**：v3 自有 46 / parity 自有 27 未跑变异体 [未证]；但 `grep lossy_readback tests/**` = 0，所以"无钉"的结论至少对这三套也大概率成立。
3. **§7.2 的 fuel 边界**：d=600 仍 Ok；想找"合法分支被判无法判定"的确定性点需要更大深度/更多 def，本轮受时间限制未继续。
4. **H7 的修复验证**：M0 只证明"删块即恢复 Ok"；若产品上保留组合规则，需要按 F1/F2 的建议改操作数 + env 内容检查后再跑 H7/msl/parity。
5. **性能数字**：探针 ms 受本轮多 agent 构建干扰；基线表用纯测试时间，探针表只作量级参考。

## 附录：探针源码与关键输出

> 探针文件在报告写完后已删除（`tests/review_empirical_*.rs`），源码全文如下；白盒/变异副本在 `target/`（gitignored），`src/**` 未改。


## 附录 A. 主探针矩阵 tests/review_empirical_probe.rs

来源：tests\review_empirical_probe.rs（运行后已删除，以下为运行时的原文）

```rust
//! T4 empirical probes for the L07 design review (temporary; deleted after the run).
//!
//! A single deterministic driver: every probe runs \`L07_sum_type::run\` on a
//! 256 MB stack thread, prints \`[id] expect=.. actual=.. kind=.. ms=.. msg=..\`,
//! and the test asserts the *desired* verdict for each probe at the end, so a
//! regression in the reviewed behaviours turns this file red.
//!
//! Run:
//!   cargo test --features twins --test review_empirical_probe -- --nocapture --test-threads=1

use std::time::Instant;

// ------------------------------------------------------------------------------------------------
// harness
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum Expect {
    Ok,
    OkContains(&'static str),
    Err,
    ErrContains(&'static str),
    /// Err and the debug text may not contain this needle.
    ErrNotContains(&'static str),
    /// Characterization probe: record whatever happens (still printed).
    Any,
}

struct Probe {
    id: &'static str,
    expect: Expect,
    src: String,
}

struct Outcome {
    verdict: Result<String, String>,
    ms: f64,
}

impl Outcome {
    fn is_ok(&self) -> bool {
        self.verdict.is_ok()
    }
    fn msg(&self) -> String {
        match &self.verdict {
            Ok(o) => o.lines().next().unwrap_or("").to_owned(),
            Err(e) => e.clone(),
        }
    }
}

fn kind_of(msg: &str) -> &'static str {
    if msg.contains("PANIC") {
        "PANIC"
    } else if msg.contains("parse error") {
        "ParseErr"
    } else if msg.contains("fuel exhausted") {
        "Fuel"
    } else if msg.contains("分支不可达") {
        "Absurd"
    } else if msg.contains("无法判定") {
        "Undecided"
    } else if msg.contains("can't unify") {
        "UnifyErr"
    } else {
        "OtherErr"
    }
}

fn run_src(src: &str) -> Outcome {
    let input = src.to_owned();
    let t0 = Instant::now();
    let r = std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || {
            elaboration_zoo_lsp::L07_sum_type::run(&input, 0)
                .map_err(|e| e.0)
        })
        .unwrap()
        .join();
    let ms = t0.elapsed().as_secs_f64() * 1000.0;
    match r {
        Ok(v) => Outcome { verdict: v, ms },
        Err(p) => Outcome {
            verdict: Err(format!("PANIC {p:?}")),
            ms,
        },
    }
}

fn one_line(s: &str) -> String {
    let s = s.replace('\n', " ⏎ ");
    if s.chars().count() > 260 {
        format!("{}…", s.chars().take(260).collect::<String>())
    } else {
        s
    }
}

fn evaluate(p: &Probe) -> (Outcome, bool) {
    let out = run_src(&p.src);
    let msg = out.msg();
    let kind = kind_of(&msg);
    let pass = match p.expect {
        Expect::Ok => out.is_ok(),
        Expect::OkContains(n) => out.verdict.as_ref().map(|o| o.contains(n)).unwrap_or(false),
        Expect::Err => !out.is_ok(),
        Expect::ErrContains(n) => !out.is_ok() && msg.contains(n),
        Expect::ErrNotContains(n) => !out.is_ok() && !msg.contains(n),
        Expect::Any => true,
    };
    println!(
        "[{}] expect={:?} actual={} kind={} ms={:.1} msg={}",
        p.id,
        expect_name(p.expect),
        if out.is_ok() { "Ok" } else { "Err" },
        kind,
        out.ms,
        one_line(&msg)
    );
    if p.id.starts_with("S1") {
        println!("[{}] FULL={}", p.id, msg.replace('\n', " / "));
    }
    (out, pass)
}

fn expect_name(e: Expect) -> String {
    match e {
        Expect::Ok => "Ok".into(),
        Expect::OkContains(s) => format!("Ok~{s}"),
        Expect::Err => "Err".into(),
        Expect::ErrContains(s) => format!("Err~{s}"),
        Expect::ErrNotContains(s) => format!("Err!~{s}"),
        Expect::Any => "Any".into(),
    }
}

// ------------------------------------------------------------------------------------------------
// shared program fragments
// ------------------------------------------------------------------------------------------------

const NAT: &str = r#"
enum Nat {
    zero
    succ(x: Nat)
}
"#;

const EQ: &str = r#"
enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def rfl[A][a: A]: Eq a a =
    refl a

def cong[A, B, x: A, y: A](f: A -> B, e: Eq x y): Eq (f x) (f y) =
    match e {
        case refl(a) => refl (f a)
    }

def symm[A, x: A, y: A](e: Eq[A] x y): Eq[A] y x =
    match e {
        case refl(a) => refl[A] a
    }

def trans[A, x: A, y: A, z: A](e1: Eq[A] x y, e2: Eq[A] y z): Eq[A] x z =
    match e1 {
        case refl(a) => e2
    }
"#;

const ADD: &str = r#"
def nat_add(x: Nat, y: Nat): Nat =
    match y {
        case zero => x
        case succ(n) => succ (nat_add x n)
    }
"#;

fn p(id: &'static str, expect: Expect, src: String) -> Probe {
    Probe { id, expect, src }
}

fn full(parts: &[&str]) -> String {
    parts.concat()
}

// ------------------------------------------------------------------------------------------------
// probe matrix
// ------------------------------------------------------------------------------------------------

fn matrix() -> Vec<Probe> {
    let mut v: Vec<Probe> = Vec::new();

    // ── S. Lead-reported suspected S1: unify-side case-tree composition with env *contents* ───
    // Report from Lead: g b x = x, h b (succ x) = succ x; a spurious composition could accept
    // refl between them and then prove False.
    let lead_s1 = full(&[NAT, EQ, r#"
def f(b: Nat, z: Nat): Nat =
    match b {
        case zero => z
        case succ(n) => z
    }

def g(b: Nat, x: Nat): Nat =
    match (f b (succ x)) {
        case zero => x
        case succ(n) => x
    }

def h(b: Nat, z: Nat): Nat =
    match b {
        case zero => z
        case succ(n) => z
    }

def bad(b: Nat, x: Nat): Eq[Nat] (g b x) (h b (succ x)) =
    refl (g b x)
"#]);
    v.push(p("S1a_lead_bad_only", Expect::Err, lead_s1.clone()));
    v.push(p(
        "S1b_lead_witness_eq",
        Expect::Err,
        lead_s1.clone() + r#"
def witness: Eq[Nat] zero (succ zero) = bad zero zero
"#,
    ));
    v.push(p(
        "S1c_lead_full_false",
        Expect::Err,
        lead_s1.clone() + r#"
def False : U = (A : U) -> A

def absurd(e: Eq[Nat] zero (succ zero)): False =
    match e { }

def oops: False = absurd (bad zero zero)
"#,
    ));


    // ── A. cyclic substitution / occurs ─────────────────────────────────────────────────────────
    v.push(p(
        "A1_cycle_x_eq_succ_x",
        Expect::ErrContains("分支不可达"),
        full(&[NAT, EQ, r#"
def bad(x: Nat, e: Eq[Nat] x (succ x)): Nat =
    match e {
        case refl(a) => zero
    }
"#]),
    ));
    v.push(p(
        "A2_cycle_swapped_indices",
        Expect::ErrContains("分支不可达"),
        full(&[NAT, EQ, r#"
def bad(x: Nat, e: Eq[Nat] (succ x) x): Nat =
    match e {
        case refl(a) => zero
    }
"#]),
    ));
    v.push(p(
        "A3_cycle_control_eq_x_x",
        Expect::OkContains("done"),
        full(&[NAT, EQ, r#"
def ok(x: Nat, e: Eq[Nat] x x): Nat =
    match e {
        case refl(a) => zero
    }
println "done"
"#]),
    ));
    // zero-arm elimination on a *closed* impossible equation (the target a hypothetical cyclic
    // substitution would have to reach): the type is genuinely empty, so this must be accepted.
    v.push(p(
        "A4_zero_arm_on_closed_false_eq",
        Expect::OkContains("done"),
        full(&[NAT, EQ, r#"
def boom(e: Eq[Nat] zero (succ zero)): (A : U) -> A =
    match e { }
println "done"
"#]),
    ));
    v.push(p(
        "A5_refl_match_on_closed_false_eq",
        Expect::ErrContains("分支不可达"),
        full(&[NAT, EQ, r#"
def bad(e: Eq[Nat] zero (succ zero)): Nat =
    match e {
        case refl(a) => zero
    }
"#]),
    ));
    // Downstream False attempt: the only route is cong/symm/trans from a cyclic assumption.
    // The program is expected to be rejected *at the cyclic match* (A1), so the rest is unreachable.
    v.push(p(
        "A6_false_attempt_via_cong_blocked",
        Expect::ErrContains("分支不可达"),
        full(&[NAT, EQ, r#"
def cyclic(x: Nat, e: Eq[Nat] x (succ x)): Nat =
    match e {
        case refl(a) => zero
    }

def step(x: Nat, e: Eq[Nat] x (succ x)): Eq[Nat] (succ x) (succ (succ x)) =
    cong succ e

def boom(x: Nat, e: Eq[Nat] x (succ x)): (A : U) -> A =
    match (step x e) {
        case refl(a) => a
    }
"#]),
    ));

    // ── B. 2026-12-05 fixes: arm order / alpha_eq ──────────────────────────────────────────────
    let tag_hdr = full(&[NAT, EQ, r#"
def f1(x: Nat): Nat =
    match x {
        case zero => zero
        case succ(n) => succ (f1 n)
    }

def f2(x: Nat): Nat =
    match x {
        case succ(n) => succ (f2 n)
        case zero => zero
    }

enum Tag(n: Nat) {
    c1[m: Nat] -> Tag (f1 m)
    c2[m: Nat] -> Tag (f2 m)
}
"#]);
    v.push(p(
        "B1a_arm_order_missing_arm",
        Expect::ErrContains("缺少构造子 c1"),
        tag_hdr.clone() + r#"
def bad(x: Nat, t: Tag (f2 x)): Nat =
    match t {
        case c2 => zero
    }
"#,
    ));
    v.push(p(
        "B1b_arm_order_full_arms",
        Expect::ErrNotContains("分支不可达"),
        tag_hdr.clone() + r#"
def ok(x: Nat, t: Tag (f2 x)): Nat =
    match t {
        case c1 => zero
        case c2 => zero
    }
"#,
    ));
    v.push(p(
        "B1c_arm_order_single_c1",
        Expect::ErrContains("缺少构造子 c2"),
        tag_hdr.clone() + r#"
def bad(x: Nat, t: Tag (f2 x)): Nat =
    match t {
        case c1 => zero
    }
"#,
    ));
    v.push(p(
        "B1d_arm_order_same_order_control",
        Expect::OkContains("done"),
        full(&[NAT, r#"
def f0(x: Nat): Nat =
    match x {
        case zero => zero
        case succ(n) => succ (f0 n)
    }

enum Tag0(n: Nat) {
    d[m: Nat] -> Tag0 (f0 m)
}

def ok(x: Nat, t: Tag0 (f0 x)): Nat =
    match t {
        case d => zero
    }
println "done"
"#]),
    ));
    v.push(p(
        "B1e_arm_order_eq_stuck_undecided",
        Expect::Err,
        tag_hdr.clone() + r#"
def eqt(x: Nat): Eq[Nat] (f1 x) (f2 x) =
    refl (f1 x)
"#,
    ));
    v.push(p(
        "B1f_arm_order_eq_self_control",
        Expect::OkContains("done"),
        tag_hdr.clone() + r#"
def ok(x: Nat): Eq[Nat] (f1 x) (f1 x) =
    refl (f1 x)
println "done"
"#,
    ));
    // alpha-equivalence of binder names
    v.push(p(
        "B2a_alpha_bind_wildcard",
        Expect::OkContains("done"),
        full(&[NAT, EQ, r#"
def f(n: Nat): Nat =
    match n {
        case x => x
    }

def g(n: Nat): Nat =
    match n {
        case y => y
    }

def alpha(n: Nat): Eq[Nat] (f n) (g n) =
    refl (f n)
println "done"
"#]),
    ));
    v.push(p(
        "B2b_alpha_con_binders",
        Expect::OkContains("done"),
        full(&[NAT, EQ, r#"
def f(n: Nat): Nat =
    match n {
        case zero => zero
        case succ(m) => m
    }

def g(n: Nat): Nat =
    match n {
        case zero => zero
        case succ(k) => k
    }

def alpha(n: Nat): Eq[Nat] (f n) (g n) =
    refl (f n)
println "done"
"#]),
    ));
    v.push(p(
        "B2c_any_vs_bind_alpha_strict",
        Expect::Err,
        full(&[NAT, EQ, r#"
def f(n: Nat): Nat =
    match n {
        case _ => zero
    }

def g(n: Nat): Nat =
    match n {
        case x => zero
    }

def bad(n: Nat): Eq[Nat] (f n) (g n) =
    refl (f n)
"#]),
    ));
    v.push(p(
        "B2d_distinct_bodies_still_rejected",
        Expect::Err,
        full(&[NAT, EQ, r#"
def f(n: Nat): Nat =
    match n {
        case zero => zero
        case succ(m) => zero
    }

def g(n: Nat): Nat =
    match n {
        case zero => succ zero
        case succ(m) => m
    }

def bad(n: Nat): Eq[Nat] (f n) (g n) =
    refl (f n)
"#]),
    ));
    // The library test `distinct_constructors_still_rejected` uses two NON-exhaustive defs;
    // its Err actually comes from the coverage check, not from refusing the equation.
    v.push(p(
        "B2e_lib_distinct_ctors_test_is_coverage_err",
        Expect::ErrContains("缺少构造子"),
        full(&[NAT, EQ, r#"
def f(n: Nat): Nat =
    match n {
        case zero => zero
    }

def g(n: Nat): Nat =
    match n {
        case succ(m) => m
    }

def bad(n: Nat): Eq[Nat] (f n) (g n) =
    refl (f n)
"#]),
    ));

    // ── C. struct_eq pending ────────────────────────────────────────────────────────────────────
    let pfun = full(&[NAT, EQ, r#"
def pfun(n: Nat): Nat -> Nat =
    match n {
        case zero => k => k
        case succ(j) => k => k
    }
"#]);
    v.push(p(
        "C1_pending_same_values",
        Expect::Any,
        pfun.clone() + r#"
def f(x: Nat): Nat =
    match (pfun x zero) {
        case zero => zero
        case succ(m) => succ m
    }

def g(x: Nat): Nat =
    match (pfun x zero) {
        case zero => zero
        case succ(m) => succ m
    }

def ok: Eq[Nat -> Nat] f g =
    refl f
"#,
    ));
    v.push(p(
        "C2_pending_different_values",
        Expect::ErrContains("can't unify"),
        pfun.clone() + r#"
def f(x: Nat): Nat =
    match (pfun x zero) {
        case zero => zero
        case succ(m) => succ m
    }

def g(x: Nat): Nat =
    match (pfun x (succ zero)) {
        case zero => zero
        case succ(m) => succ m
    }

def bad: Eq[Nat -> Nat] f g =
    refl f
"#,
    ));
    v.push(p(
        "C3_pending_false_attempt",
        Expect::ErrContains("can't unify"),
        pfun.clone() + r#"
def f(x: Nat): Nat =
    match (pfun x zero) {
        case zero => zero
        case succ(m) => succ m
    }

def g(x: Nat): Nat =
    match (pfun x (succ zero)) {
        case zero => zero
        case succ(m) => succ m
    }

def bad: Eq[Nat -> Nat] f g =
    refl f

def False : U = (A : U) -> A

def ap(f: Nat -> Nat, g: Nat -> Nat, e: Eq[Nat -> Nat] f g): Eq[Nat] (f (succ zero)) (g (succ zero)) =
    match e {
        case refl(a) => refl (a (succ zero))
    }

def eqn : Eq[Nat] zero (succ zero) =
    ap f g bad

def boom : False =
    match eqn { }
"#,
    ));
    // reflexivity break (tests/l07_conversion_properties.rs): same printed term rejected.
    v.push(p(
        "C4_reflexivity_simple_control",
        Expect::OkContains("done"),
        full(&[NAT, EQ, ADD, r#"
def p(n: Nat, m: Nat): Eq[Nat] (nat_add n m) (nat_add n m) =
    rfl
println "done"
"#]),
    ));
    v.push(p(
        "C5_reflexivity_nested_stuck_break",
        Expect::Err,
        full(&[NAT, EQ, ADD, r#"
def p(n: Nat, m: Nat): Eq[Nat] (nat_add (nat_add n m) n) (nat_add (nat_add n m) n) =
    rfl
"#]),
    ));

    // ── D. zero-arm matches on empty types (unify_no_arm definite set) ─────────────────────────
    v.push(p(
        "D1_zero_arm_canonical_conflicts",
        Expect::OkContains("done"),
        full(&[NAT, r#"
enum Bool {
    true
    false
}

enum T(A : U) {
    c -> T Nat
}

def ok_bool(e: T Bool): Nat = match e { }

def ok_string(e: T String): Nat = match e { }

def ok_pi(e: T (Nat -> Nat)): Nat = match e { }

def ok_u(e: T U): Nat = match e { }

println "done"
"#]),
    ));
    v.push(p(
        "D2_zero_arm_inhabited_rejected",
        Expect::ErrContains("缺少构造子 c"),
        full(&[NAT, r#"
enum T(A : U) {
    c -> T Nat
}

def bad(e: T Nat): Nat = match e { }
"#]),
    ));
    v.push(p(
        "D3_zero_arm_stuck_index_conservative",
        Expect::ErrContains("缺少构造子 c"),
        full(&[NAT, r#"
def f(x: Nat): U =
    match x {
        case zero => Nat
        case succ(n) => Nat
    }

enum T(A : U) {
    c -> T Nat
}

def bad(x: Nat, e: T (f x)): Nat = match e { }
"#]),
    ));
    v.push(p(
        "D4_zero_arm_sum_sum_name_conflict",
        Expect::OkContains("done"),
        full(&[NAT, r#"
enum W[A](len: Nat) {
    mk -> W[A] zero
}

enum T(A : U) {
    c -> T Nat
}

def ok(e: T (W[Nat] (succ zero))): Nat = match e { }
println "done"
"#]),
    ));

    // ── E. loose string / dynamic type escape hatch ────────────────────────────────────────────
    v.push(p(
        "E1_loose_unregistered_type_equals_string",
        Expect::OkContains("done"),
        r#"
def dyn : U = string_to_global_type "Missing"

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def ok : Eq[U] String dyn = refl String
println "done"
"#.to_owned(),
    ));
    let e2_base = full(&[NAT]);
    v.push(p(
        "E2_registered_name_checked",
        Expect::Err,
        e2_base.clone() + r#"
def dyn2 : U = string_to_global_type "Nat"

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def ok : Eq[U] U dyn2 = refl U

def bad : Eq[U] String dyn2 = refl String
"#,
    ));
    v.push(p(
        "E3_registered_name_equals_u_control",
        Expect::OkContains("done"),
        e2_base.clone() + r#"
def dyn2 : U = string_to_global_type "Nat"

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def ok : Eq[U] U dyn2 = refl U
println "done"
"#,
    ));
    v.push(p(
        "E4_literal_eq_same",
        Expect::OkContains("done"),
        full(&[EQ, r#"
def ok : Eq[String] "ab" "ab" = refl "ab"
println "done"
"#]),
    ));
    v.push(p(
        "E5_literal_eq_different_rejected",
        Expect::ErrContains("can't unify"),
        full(&[EQ, r#"
def bad : Eq[String] "ab" "cd" = refl "ab"
"#]),
    ));
    v.push(p(
        "E6_registered_prim_not_loose",
        Expect::Err,
        r#"
def bad : String = get_global "file_delete"
"#.to_owned(),
    ));
    v.push(p(
        "E7_missing_global_stays_stuck",
        Expect::OkContains("get_global"),
        r#"
def v : String = get_global "missing"
println v
"#.to_owned(),
    ));
    v.push(p(
        "E8_st2g_non_literal_not_loose",
        Expect::Err,
        r#"
def x(s : String) : U = string_to_global_type s

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def bad(s : String) : Eq[U] String (x s) = refl String
"#.to_owned(),
    ));

    // ── F. strict eta ──────────────────────────────────────────────────────────────────────────
    v.push(p(
        "F1_eta_identity_accepted",
        Expect::OkContains("done"),
        full(&[NAT, EQ, r#"
def idm(n: Nat): Nat =
    match n {
        case y => y
    }

def t(n: Nat): Eq[Nat] (idm n) n =
    refl (idm n)
println "done"
"#]),
    ));
    v.push(p(
        "F2_eta_wildcard_outer_body",
        Expect::Any,
        full(&[NAT, EQ, r#"
def idm2(n: Nat): Nat =
    match n {
        case _ => n
    }

def t(n: Nat): Eq[Nat] (idm2 n) n =
    refl (idm2 n)
"#]),
    ));
    v.push(p(
        "F3_fake_fx_eq_x_rejected",
        Expect::Err,
        full(&[NAT, EQ, r#"
def ff(x: Nat): Nat =
    match x {
        case zero => zero
        case succ(k) => succ zero
    }

def bad(n: Nat): Eq[Nat] (ff n) n =
    refl (ff n)
"#]),
    ));

    // ── G. stuck match applied (pending splice) ───────────────────────────────────────────────
    let pick = full(&[NAT, r#"
def pick(n: Nat): Nat -> Nat =
    match n {
        case zero => k => k
        case succ(k) => k => succ k
    }
"#]);
    v.push(p(
        "G1_splice_outer_binder",
        Expect::OkContains(") j"),
        pick.clone() + r#"
def test(m: Nat, j: Nat): Nat = (pick m) j

println test
"#,
    ));
    v.push(p(
        "G2_splice_two_pending_args",
        Expect::Ok,
        pick.clone() + r#"
def pick2(n: Nat): Nat -> Nat -> Nat =
    match n {
        case zero => a => b => a
        case succ(k) => a => b => b
    }

def test2(m: Nat, j: Nat, k: Nat): Nat = ((pick2 m) j) k

println test2
"#,
    ));
    v.push(p(
        "G3_splice_stuck_argument",
        Expect::Ok,
        pick.clone() + r#"
def pick2(n: Nat): Nat -> Nat -> Nat =
    match n {
        case zero => a => b => a
        case succ(k) => a => b => b
    }

def test3(m: Nat): Nat = (pick m) (pick2 m zero zero)

println test3
"#,
    ));
    v.push(p(
        "G4_splice_reflexive_eq",
        Expect::OkContains("done"),
        pick.clone() + EQ + r#"
def test4(m: Nat, j: Nat): Eq[Nat] ((pick m) j) ((pick m) j) =
    refl ((pick m) j)
println "done"
"#,
    ));
    v.push(p(
        "G5_splice_distinct_pending_rejected",
        Expect::Err,
        pick.clone() + EQ + r#"
def bad(m: Nat, j: Nat): Eq[Nat] ((pick m) j) ((pick m) (succ j)) =
    refl ((pick m) j)
"#,
    ));

    // ── H. coverage / reachability ───────────────────────────────────────────────────────────
    v.push(p(
        "H1_missing_arm",
        Expect::ErrContains("缺少构造子 false"),
        full(&[NAT, r#"
enum Bool {
    true
    false
}

def f(b: Bool): Nat =
    match b {
        case true => zero
    }
"#]),
    ));
    v.push(p(
        "H2_wildcard_shadow_body_unchecked",
        Expect::ErrContains("遮蔽"),
        full(&[NAT, r#"
enum Bool {
    true
    false
}

def f(b: Bool): Nat =
    match b {
        case _ => zero
        case true => "oops"
    }
"#]),
    ));
    v.push(p(
        "H3_nested_coverage_gap",
        Expect::ErrContains("缺少构造子 cons"),
        full(&[NAT, r#"
enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def f[n: Nat](v: Vec[Nat] (succ n)): Nat =
    match v {
        case cons(x, xs) =>
            match xs {
                case nil => zero
            }
    }
"#]),
    ));
    // nested identity: a match-of-a-match that is semantically the identity. The unify-side
    // case-tree composition fires here and (per probe) rejects it; removing the block should
    // accept it via the strict-eta + slow path (verified with a mutated copy).
    v.push(p(
        "H7_nested_identity_match",
        Expect::Err,
        full(&[NAT, r#"
def idm(n: Nat): Nat =
    match n {
        case y => y
    }

def double(n: Nat): Nat =
    match (idm n) {
        case z => z
    }

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def ok(n: Nat): Eq[Nat] (double n) (idm n) =
    refl (double n)
"#]),
    ));
    v.push(p(
        "H4_duplicate_ctor_arms",
        Expect::Any,
        full(&[NAT, r#"
enum Bool {
    true
    false
}

def f(b: Bool): Nat =
    match b {
        case true => zero
        case true => succ zero
        case false => zero
    }
"#]),
    ));
    v.push(p(
        "H4b_duplicate_ctor_arm_body_unchecked",
        Expect::Any,
        full(&[NAT, r#"
enum Bool {
    true
    false
}

def f(b: Bool): Nat =
    match b {
        case true => zero
        case true => "not a Nat"
        case false => zero
    }
"#]),
    ));
    v.push(p(
        "H5_nested_wildcard_shadow",
        Expect::ErrContains("遮蔽"),
        full(&[NAT, r#"
enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def f(v: Vec[Nat] (succ zero)): Nat =
    match v {
        case cons(x, xs) =>
            match xs {
                case _ => zero
                case nil => zero
            }
    }
"#]),
    ));
    v.push(p(
        "H6_unreachable_and_missing_together",
        Expect::ErrContains("缺少构造子 nil"),
        full(&[NAT, r#"
enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def f(v: Vec[Nat] zero): Nat =
    match v {
        case cons(x, xs) =>
            match xs {
                case nil => zero
            }
    }
"#]),
    ));

    v
}

#[test]
fn probe_all() {
    // Set TYPORT_UNIFY_FUEL to a known value so the matrix is reproducible independent of the
    // caller's environment; fuel-boundary behaviour is exercised in probe_fuel separately.
    unsafe { std::env::remove_var("TYPORT_UNIFY_FUEL") };
    let mut fails: Vec<String> = Vec::new();
    for probe in matrix() {
        let (_, pass) = evaluate(&probe);
        if !pass {
            fails.push(probe.id.to_owned());
        }
    }
    assert!(
        fails.is_empty(),
        "probe expectations failed (see printed matrix): {fails:?}"
    );
}

// ------------------------------------------------------------------------------------------------
// known gaps: mul_succ_left, fuel budget, deep patterns
// ------------------------------------------------------------------------------------------------

const MSL_BASE: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def rfl[A][a: A]: Eq a a =
    refl a

def cong[A, B, x: A, y: A](f: A -> B, e: Eq x y): Eq (f x) (f y) =
    match e {
        case refl(a) => refl (f a)
    }

def symm[A, x: A, y: A](e: Eq[A] x y): Eq[A] y x =
    match e {
        case refl(a) => refl[A] a
    }

def trans[A, x: A, y: A, z: A](e1: Eq[A] x y, e2: Eq[A] y z): Eq[A] x z =
    match e1 {
        case refl(a) => e2
    }

def nat_add(x: Nat, y: Nat): Nat =
    match y {
        case zero => x
        case succ(n) => succ (nat_add x n)
    }

def nat_mul(x: Nat, y: Nat): Nat =
    match y {
        case zero => zero
        case succ(n) => nat_add x (nat_mul x n)
    }

def cong_succ[x: Nat, y: Nat](e: Eq x y): Eq (succ x) (succ y) =
    cong succ e

def add_succ_left(n: Nat, m: Nat): Eq (nat_add (succ n) m) (succ (nat_add n m)) =
    match m {
        case zero => refl[Nat] (succ n)
        case succ(k) => cong_succ (add_succ_left n k)
    }

def add_assoc(n: Nat, m: Nat, k: Nat): Eq (nat_add (nat_add n m) k) (nat_add n (nat_add m k)) =
    match k {
        case zero => rfl
        case succ(l) => cong_succ (add_assoc n m l)
    }
"#;

const MSL_FULL: &str = r#"
def mul_succ_left(n: Nat, m: Nat): Eq (nat_mul (succ n) m) (nat_add (nat_mul n m) m) =
    match m {
        case zero => rfl
        case succ(k) =>
            let p1 = cong (nat_add (succ n)) (mul_succ_left n k);
            let p2 = add_succ_left n (nat_add (nat_mul n k) k);
            let p3 = symm (cong succ (add_assoc n (nat_mul n k) k));
            trans p1 (trans p2 p3)
    }
"#;

const MSL_STEP_HYP: &str = r#"
def step(n: Nat, k: Nat, ih: Eq (nat_mul (succ n) k) (nat_add (nat_mul n k) k)): Eq (nat_mul (succ n) (succ k)) (nat_add (nat_mul n (succ k)) (succ k)) =
    let p1 = cong (nat_add (succ n)) ih;
    let p2 = add_succ_left n (nat_add (nat_mul n k) k);
    let p3 = symm (cong succ (add_assoc n (nat_mul n k) k));
    trans p1 (trans p2 p3)
"#;

fn run_quiet(id: &str, src: &str) {
    let out = run_src(src);
    let msg = out.msg();
    println!(
        "[{id}] actual={} kind={} ms={:.1} msg={}",
        if out.is_ok() { "Ok" } else { "Err" },
        kind_of(&msg),
        out.ms,
        one_line(&msg)
    );
}

#[test]
fn probe_known_gaps() {
    unsafe { std::env::remove_var("TYPORT_UNIFY_FUEL") };
    println!("== known gaps: mul_succ_left (default fuel) ==");
    run_quiet("I1_mul_succ_left_default", &full(&[MSL_BASE, MSL_FULL]));
    run_quiet("I2_mul_succ_left_step_hyp", &full(&[MSL_BASE, MSL_STEP_HYP]));
    // Same proof body, but with the induction hypothesis as an assumption: if this passes, the
    // rejection of I1 is about equality checking, not about the proof being ill-formed.
    println!("== known gaps: mul_succ_left (high fuel) ==");
    unsafe { std::env::set_var("TYPORT_UNIFY_FUEL", "400000") };
    run_quiet("I3_mul_succ_left_fuel400k", &full(&[MSL_BASE, MSL_FULL]));
    unsafe { std::env::remove_var("TYPORT_UNIFY_FUEL") };

    println!("== known gaps: deep nested pattern boundary (default fuel 4096) ==");
    for d in [200usize, 380, 400, 600] {
        let src = deep_pattern_src(d);
        let out = run_src(&src);
        let msg = out.msg();
        println!(
            "[I4_deep_pattern_d{d}] actual={} kind={} ms={:.1} msg={}",
            if out.is_ok() { "Ok" } else { "Err" },
            kind_of(&msg),
            out.ms,
            one_line(&msg)
        );
    }

    println!("== fuel override evidence (TYPORT_UNIFY_FUEL) ==");
    for fuel in ["1", "64", "400000"] {
        unsafe { std::env::set_var("TYPORT_UNIFY_FUEL", fuel) };
        run_quiet(&format!("I5_simple_eq_fuel{fuel}"), &full(&[NAT, EQ, r#"
def ok(x: Nat): Eq[Nat] x x = rfl
println "done"
"#]));
        unsafe { std::env::remove_var("TYPORT_UNIFY_FUEL") };
    }
    // deep pattern with a deliberately small pool: the boundary must degrade honestly
    unsafe { std::env::set_var("TYPORT_UNIFY_FUEL", "64") };
    let out = run_src(&deep_pattern_src(200));
    println!(
        "[I6_deep_pattern_d200_fuel64] actual={} kind={} ms={:.1} msg={}",
        if out.is_ok() { "Ok" } else { "Err" },
        kind_of(&out.msg()),
        out.ms,
        one_line(&out.msg())
    );
    unsafe { std::env::remove_var("TYPORT_UNIFY_FUEL") };
}

fn deep_pattern_src(depth: usize) -> String {
    let mut big = "nil".to_owned();
    for i in 0..depth {
        let elem = if i + 1 == depth { "succ zero" } else { "zero" };
        big = format!("cons ({elem}) ({big})");
    }
    let mut pat = "nil".to_owned();
    for i in (0..depth).rev() {
        pat = format!("cons(h{i}, {pat})");
    }
    format!(
        r#"
enum Nat {{
    zero
    succ(x: Nat)
}}

enum Vec[A](len: Nat) {{
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}}

def big = {big}

def f[n: Nat](v: Vec[Nat] n): Nat =
    match v {{
        case {pat} => h0
        case _ => zero
    }}

println (f big)
"#
    )
}

// ------------------------------------------------------------------------------------------------
// documentation assertions that need a full program
// ------------------------------------------------------------------------------------------------

#[test]
fn probe_doc_claims() {
    unsafe { std::env::remove_var("TYPORT_UNIFY_FUEL") };
    let mut fails: Vec<String> = Vec::new();

    // README §7.3: with-K implementation — the K principle must be provable.
    let k_principle = full(&[NAT, EQ, r#"
def K[A, a: A](e: Eq[A] a a): Eq[Eq[A] a a] e (refl a) =
    match e {
        case refl(x) => refl (refl x)
    }
println "done"
"#]);
    let out = run_src(&k_principle);
    println!(
        "[J1_with_k_principle] actual={} kind={} ms={:.1} msg={}",
        if out.is_ok() { "Ok" } else { "Err" },
        kind_of(&out.msg()),
        out.ms,
        one_line(&out.msg())
    );
    if !out.is_ok() {
        fails.push("J1_with_k_principle".into());
    }

    // README §6: add_assoc / add_comm / add_succ_right all pass.
    let lemmas = full(&[MSL_BASE, r#"
def add_zero_right(a: Nat): Eq (nat_add a zero) a =
    rfl

def add_zero_left(a: Nat): Eq (nat_add zero a) a =
    match a {
        case zero => refl zero
        case succ(t) => cong_succ (add_zero_left t)
    }

def add_comm(n: Nat, m: Nat): Eq (nat_add n m) (nat_add m n) =
    match m {
        case zero => symm (add_zero_left n)
        case succ(k) => trans (cong_succ (add_comm n k)) (symm (add_succ_left k n))
    }

def add_assoc2(n: Nat, m: Nat, k: Nat): Eq (nat_add (nat_add n m) k) (nat_add n (nat_add m k)) =
    match k {
        case zero => rfl
        case succ(l) => cong_succ (add_assoc2 n m l)
    }

def add_succ_right2(n: Nat, m: Nat): Eq (nat_add n (succ m)) (succ (nat_add n m)) =
    rfl

println "done"
"#]);
    let out = run_src(&lemmas);
    println!(
        "[J2_add_lemmas] actual={} kind={} ms={:.1} msg={}",
        if out.is_ok() { "Ok" } else { "Err" },
        kind_of(&out.msg()),
        out.ms,
        one_line(&out.msg())
    );
    if !out.is_ok() {
        fails.push("J2_add_lemmas".into());
    }

    // README §7.2: two recursive defs' stuck index equations are bounded and honest.
    let bounded = full(&[NAT, EQ, r#"
def add(x: Nat, y: Nat): Nat =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def f(x: Nat, y: Nat, e: Eq[Nat] (add x zero) (add y zero)): Nat =
    match e {
        case refl(a) => a
    }
"#]);
    let out = run_src(&bounded);
    let msg = out.msg();
    println!(
        "[J3_stuck_match_bounded] actual={} kind={} ms={:.1} msg={}",
        if out.is_ok() { "Ok" } else { "Err" },
        kind_of(&msg),
        out.ms,
        one_line(&msg)
    );
    if out.is_ok() || !msg.contains("无法判定") || msg.contains("分支不可达") {
        fails.push("J3_stuck_match_bounded".into());
    }
    if out.ms > 30_000.0 {
        fails.push("J3_stuck_match_bounded_time".into());
    }

    // README §7.2: a recursive stuck match over two *different* rigid scrutinees is also bounded.
    let four_defs = full(&[NAT, EQ, r#"
def add(x: Nat, y: Nat): Nat =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def h(x: Nat): Nat =
    match x {
        case zero => zero
        case succ(n) => succ (h n)
    }

def f(x: Nat, y: Nat, e: Eq[Nat] (add (h x) zero) (add (h y) zero)): Nat =
    match e {
        case refl(a) => a
    }
"#]);
    let out = run_src(&four_defs);
    let msg = out.msg();
    println!(
        "[J4_stuck_match_four_defs] actual={} kind={} ms={:.1} msg={}",
        if out.is_ok() { "Ok" } else { "Err" },
        kind_of(&msg),
        out.ms,
        one_line(&msg)
    );
    if out.is_ok() || !msg.contains("无法判定") || msg.contains("分支不可达") {
        fails.push("J4_stuck_match_four_defs".into());
    }
    if out.ms > 60_000.0 {
        fails.push("J4_stuck_match_four_defs_time".into());
    }

    assert!(
        fails.is_empty(),
        "documentation claims failed: {fails:?}"
    );
}

```


## 附录 B. 孪生交叉探针 tests/review_empirical_twin_probe.rs

来源：tests\review_empirical_twin_probe.rs（运行后已删除，以下为运行时的原文）

```rust
#![cfg(feature = "l07-twin")]
//! Temporary cross-check of the chain report's twin-side S1 candidates (A1/B1) plus the
//! ref-Ok/twin-Err case. Same #[path] pattern as tests/l07_fast_parity.rs: compiles its own
//! copy of L07 (ref + twin) so the pub(crate) twin entry is visible.
//!
//! Run: cargo test --features twins --test review_empirical_twin_probe -- --nocapture

#[path = "../src/list.rs"]
mod list;

#[path = "../src/parser_lib.rs"]
mod parser_lib;

#[path = "../src/parser_lib_resilient.rs"]
mod parser_lib_resilient;

#[path = "../src/L07_sum_type/mod.rs"]
mod L07_sum_type;

use L07_sum_type::bump_spine_iter::run_fast;

fn run_ref(src: &str) -> Result<String, String> {
    let s = src.to_owned();
    std::thread::Builder::new().stack_size(256 * 1024 * 1024)
        .spawn(move || L07_sum_type::run(&s, 0).map_err(|e| e.0))
        .unwrap().join().unwrap()
}

fn run_twin(src: &str) -> Result<String, String> {
    let s = src.to_owned();
    std::thread::Builder::new().stack_size(256 * 1024 * 1024)
        .spawn(move || run_fast(&s, 0).map_err(|e| e.0))
        .unwrap().join().unwrap()
}

const NAT: &str = r#"
enum Nat {
    zero
    succ(n: Nat)
}
"#;

const EQ: &str = r#"
enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def cong[A, B, x: A, y: A](f: A -> B, e: Eq x y): Eq (f x) (f y) =
    match e {
        case refl(a) => refl (f a)
    }
"#;

fn show(id: &str, src: &str) {
    let r = run_ref(src);
    let t = run_twin(src);
    println!(
        "[TWIN {id}] ref={} twin={} ref_msg={} twin_msg={}",
        if r.is_ok() { "Ok" } else { "Err" },
        if t.is_ok() { "Ok" } else { "Err" },
        r.err().unwrap_or_default().replace('\n', " | "),
        t.err().unwrap_or_default().replace('\n', " | ")
    );
}

#[test]
fn twin_crosscheck_chain_a1_b1_s1() {
    let hdr = format!(
        r#"{NAT}{EQ}
def f1(x: Nat): Nat =
    match x {{
        case zero => zero
        case succ(n) => succ (f1 n)
    }}

def f2(x: Nat): Nat =
    match x {{
        case succ(n) => succ (f2 n)
        case zero => zero
    }}

enum Tag(n: Nat) {{
    c1[m: Nat] -> Tag (f1 m)
    c2[m: Nat] -> Tag (f2 m)
}}
"#
    );
    show(
        "A1_bad_only_c2",
        &format!("{hdr}\ndef bad(x: Nat, t: Tag (f2 x)): Nat =\n    match t {{\n        case c2 => zero\n    }}\n"),
    );
    let hdr_b = format!(
        r#"{NAT}{EQ}
def f1(x: Nat): Nat =
    match x {{
        case zero => zero
        case succ(n) => succ (f1 n)
    }}

def f2(x: Nat): Nat =
    match x {{
        case succ(n) => succ (f2 n)
        case zero => zero
    }}

enum Tag(n: Nat) {{
    a[k: Nat] -> Tag k
    b[m: Nat] -> Tag (f1 m)
}}
"#
    );
    show(
        "B1_bad_only_a",
        &format!("{hdr_b}\ndef bad(x: Nat, t: Tag (f2 x)): Nat =\n    match t {{\n        case a => zero\n    }}\n"),
    );
    let cong_stuck = format!(
        r#"{NAT}{EQ}
def nat_add(x: Nat, y: Nat): Nat =
    match y {{
        case zero => x
        case succ(n) => succ (nat_add x n)
    }}

def nat_mul(x: Nat, y: Nat): Nat =
    match y {{
        case zero => zero
        case succ(n) => nat_add x (nat_mul x n)
    }}

def step(n: Nat, k: Nat, ih: Eq (nat_mul (succ n) k) (nat_add (nat_mul n k) k)): Eq (nat_add (succ n) (nat_mul (succ n) k)) (nat_add (succ n) (nat_add (nat_mul n k) k)) =
    cong (nat_add (succ n)) ih
"#
    );
    show("S1_cong_over_stuck_hyp", &cong_stuck);
}

```


## 附录 C. 变异实验入口 tests/review_empirical_mutation.rs

来源：tests\review_empirical_mutation.rs（运行后已删除，以下为运行时的原文）

```rust
//! Temporary mutation probe: run the existing L07 suites against a copied, mutated
//! L07 tree under target/t4_mutation/src_L07 (the real src/** is untouched).
//!
//! Purpose: test the README §7.1 claim that the 2026-12-05 lossy_readback guard is
//! "covered by the existing 1275-test suites". Booleans:
//!   - M1 (no lossy guard)    -> do any existing tests go red?
//!   - M2 (no Undecided note) -> control: the harness must detect this mutation.
//!
//! Run: cargo test --test review_empirical_mutation -- --test-threads=1

#[path = "../src/list.rs"]
mod list;

#[path = "../src/parser_lib.rs"]
mod parser_lib;

#[path = "../src/parser_lib_resilient.rs"]
mod parser_lib_resilient;

#[path = "../target/t4_mutation/src_L07/mod.rs"]
mod L07_sum_type;

#[path = "../target/t4_mutation/bb1.rs"]
mod bb1;

#[path = "../target/t4_mutation/bb2.rs"]
mod bb2;

```


## 附录 C2. 变异定义与命令

M0（组合块失效）：在副本 unification.rs 中把 "if a_inner != b_inner {" 改为 "if false && a_inner != b_inner {"。
M1（lossy 护栏删除）：在副本 unification.rs 中把 "if !self.lossy_readback.get() && super::struct_eq::tm_eq(&q1, &q2) {" 改为 "if super::struct_eq::tm_eq(&q1, &q2) {"。

副本 crate 与主 target 互不占锁；构建方式同附录 D 的 standalone 包（#[path] 引入 src 副本）。

```text
M0:  cargo test --manifest-path target/t4_standalone_mut/Cargo.toml --offline --test run -- --nocapture --test-threads=1 probe_all
M1:  cargo test --manifest-path target/t4_standalone_m1/Cargo.toml --offline --lib --test bb1 --test bb2 -- --test-threads=1
白盒: cargo test --manifest-path target/t4_standalone/Cargo.toml --offline --lib frcs_ -- --nocapture

```


## 附录 D. 白盒附加模块（只加在 target/ 下的源码副本，src/** 未改）

位置：target/t4_standalone/l07_support/L07/mod.rs 末尾（从下方标记起到文件尾）。

```rust
// T4_WHITEBOX_FUEL_PROBE: appended by the empirical probe harness (copy under target/, src untouched).
#[cfg(test)]
#[path = "t4_frcs_probe.rs"]
mod t4_frcs_probe;
#[cfg(test)]
mod t4_fuel_probe {
    use super::*;
    #[test]
    fn fuel_budget_reads_env() {
        let infer = Infer::new();
        println!(
            "[FUEL] TYPORT_UNIFY_FUEL={:?} unify_fuel={}",
            std::env::var("TYPORT_UNIFY_FUEL").ok(),
            infer.unify_fuel.get()
        );
    }
}
```

另：target/t4_standalone/l07_support/L07/t4_frcs_probe.rs（由上面的 #[path] 模块声明引入）

```rust
// T4 white-box probe module (included from the copied L07 mod.rs under target/; src untouched).
use super::*;
use std::rc::Rc;

fn subst_lvl0_to_u() -> Rc<Subst> {
    let empty: Rc<Subst> = Rc::new(Subst::default());
    Subst::extend(&empty, Lvl(0), Val::U)
}

/// Lead-flagged hole: `frcs` Rigid lookup hit with fuel exhausted returns the bare rigid
/// WITHOUT setting `lossy_readback` (src mod.rs:1364-1370). The unify quote shortcut only
/// checks that flag (src unification.rs:1247) -> a dropped refinement can be mistaken for a
/// lossless readback. This test pins the CURRENT (unsafe) behaviour.
#[test]
fn frcs_fuel_exhausted_drops_refinement_without_lossy_flag() {
    let infer = Infer::new();
    let decls = cxt::Decls::new();
    let sub = subst_lvl0_to_u();
    let v = wrap_sub(&sub, Val::vvar(Lvl(0)));
    infer.unify_fuel.set(0);
    infer.lossy_readback.set(false);
    let out = infer.force(&decls, v);
    println!(
        "[FRCS_HOLE] out_is_rigid={} lossy_readback={} fuel={}",
        matches!(out, Val::Rigid(..)),
        infer.lossy_readback.get(),
        infer.unify_fuel.get()
    );
    assert!(matches!(out, Val::Rigid(..)), "fuel exhausted -> bare rigid");
    assert!(
        !infer.lossy_readback.get(),
        "current behaviour: the drop does NOT set lossy_readback (hole)"
    );
}

/// Control: with fuel available the same read applies the refinement and needs no flag.
#[test]
fn frcs_with_fuel_applies_refinement() {
    let infer = Infer::new();
    let decls = cxt::Decls::new();
    let sub = subst_lvl0_to_u();
    let v = wrap_sub(&sub, Val::vvar(Lvl(0)));
    infer.lossy_readback.set(false);
    let out = infer.force(&decls, v);
    println!(
        "[FRCS_CONTROL] out_is_u={} lossy_readback={}",
        matches!(out, Val::U),
        infer.lossy_readback.get()
    );
    assert!(matches!(out, Val::U));
    assert!(!infer.lossy_readback.get());
}

```


## 附录 E. 关键输出

### E1 套件基线（主 crate 日志节选；WALL 见正文）

```text
--- target\emp_lib.log ---
running 74 tests
test result: ok. 74 passed; 0 failed; 0 ignored; 0 measured; 1219 filtered out; finished in 1.39s
--- target\emp_bb1.log ---
running 49 tests
test result: ok. 48 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 0.37s
--- target\emp_bb2.log ---
running 53 tests
test result: ok. 51 passed; 0 failed; 2 ignored; 0 measured; 0 filtered out; finished in 0.01s
--- target\emp_bb3_nofeat.log ---
running 0 tests
test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
--- target\emp_lib_twins.log ---
running 75 tests
test result: ok. 75 passed; 0 failed; 0 ignored; 0 measured; 1229 filtered out; finished in 1.47s
--- target\emp_bb3_twins.log ---
running 122 tests
test result: ok. 121 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 3.46s
--- target\emp_parity_twins.log ---
running 102 tests
test result: ok. 102 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 4.06s
--- target\emp_known_diff.log ---
running 3 tests
test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
--- target\emp_mslrepro.log ---
running 5 tests
test result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.05s
--- target\emp_convprop.log ---
running 3 tests
test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

```

### E2 探针矩阵原始输出（53 例；首行带 test 前缀，FULL 行是 S1 全文）

```text
test probe_all ... [S1a_lead_bad_only] expect="Err" actual=Err kind=UnifyErr ms=1.4 msg=can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) })] == Eq[[Nat], (match (match b { case zero => Nat::s…
[S1a_lead_bad_only] FULL=can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) })] == Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x })]
[S1b_lead_witness_eq] expect="Err" actual=Err kind=UnifyErr ms=0.8 msg=can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) })] == Eq[[Nat], (match (match b { case zero => Nat::s…
[S1b_lead_witness_eq] FULL=can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) })] == Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x })]
[S1c_lead_full_false] expect="Err" actual=Err kind=UnifyErr ms=0.7 msg=can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) })] == Eq[[Nat], (match (match b { case zero => Nat::s…
[S1c_lead_full_false] FULL=can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) })] == Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x })]
[A1_cycle_x_eq_succ_x] expect="Err~分支不可达" actual=Err kind=Absurd ms=0.6 msg=分支不可达：模式 refl(a) 与被匹配类型不相容
[A2_cycle_swapped_indices] expect="Err~分支不可达" actual=Err kind=Absurd ms=0.5 msg=分支不可达：模式 refl(a) 与被匹配类型不相容
[A3_cycle_control_eq_x_x] expect="Ok~done" actual=Ok kind=OtherErr ms=0.5 msg=done
[A4_zero_arm_on_closed_false_eq] expect="Ok~done" actual=Ok kind=OtherErr ms=0.5 msg=done
[A5_refl_match_on_closed_false_eq] expect="Err~分支不可达" actual=Err kind=Absurd ms=0.5 msg=分支不可达：模式 refl(a) 与被匹配类型不相容
[A6_false_attempt_via_cong_blocked] expect="Err~分支不可达" actual=Err kind=Absurd ms=0.6 msg=分支不可达：模式 refl(a) 与被匹配类型不相容
[B1a_arm_order_missing_arm] expect="Err~缺少构造子 c1" actual=Err kind=OtherErr ms=0.7 msg=match 不完整：缺少构造子 c1
[B1b_arm_order_full_arms] expect="Err!~分支不可达" actual=Err kind=Undecided ms=0.7 msg=无法判定：模式 c1 的索引方程无法判定（卡住的相等性，或无法解出替换/rename）
[B1c_arm_order_single_c1] expect="Err~缺少构造子 c2" actual=Err kind=Undecided ms=0.7 msg=match 不完整：缺少构造子 c2 ⏎ 无法判定：模式 c1 的索引方程无法判定（卡住的相等性，或无法解出替换/rename）
[B1d_arm_order_same_order_control] expect="Ok~done" actual=Ok kind=OtherErr ms=0.3 msg=done
[B1e_arm_order_eq_stuck_undecided] expect="Err" actual=Err kind=UnifyErr ms=0.6 msg=can't unify Eq[[Nat], (match x { case zero => zero; case succ(n) => succ (f1 n) }), (match x { case succ(n) => succ (f2 n); case zero => zero })] == Eq[[Nat], (match x { case zero => zero; case succ(n) => succ (f1 n) }), (match x { case zero => zero; case succ…
[B1f_arm_order_eq_self_control] expect="Ok~done" actual=Ok kind=OtherErr ms=0.6 msg=done
[B2a_alpha_bind_wildcard] expect="Ok~done" actual=Ok kind=OtherErr ms=0.5 msg=done
[B2b_alpha_con_binders] expect="Ok~done" actual=Ok kind=OtherErr ms=0.5 msg=done
[B2c_any_vs_bind_alpha_strict] expect="Err" actual=Err kind=UnifyErr ms=0.5 msg=can't unify Eq[[Nat], (match n { case _ => zero }), (match n { case x => zero })] == Eq[[Nat], (match n { case _ => zero }), (match n { case _ => zero })]
[B2d_distinct_bodies_still_rejected] expect="Err" actual=Err kind=UnifyErr ms=0.6 msg=can't unify Eq[[Nat], (match n { case zero => zero; case succ(m) => zero }), (match n { case zero => succ zero; case succ(m) => m })] == Eq[[Nat], (match n { case zero => zero; case succ(m) => zero }), (match n { case zero => zero; case succ(m) => zero })]
[B2e_lib_distinct_ctors_test_is_coverage_err] expect="Err~缺少构造子" actual=Err kind=OtherErr ms=0.6 msg=match 不完整：缺少构造子 succ
[C1_pending_same_values] expect="Any" actual=Ok kind=OtherErr ms=0.7 msg=
[C2_pending_different_values] expect="Err~can't unify" actual=Err kind=UnifyErr ms=0.8 msg=can't unify Eq[[(Nat → Nat)], (x => match ((match x { case zero => k => k; case succ(j) => k => k }) Nat::zero) { case zero => zero; case succ(m) => succ m }), (x => match ((match x { case zero => k => k; case succ(j) => k => k }) Nat::succ(Nat::zero)) { case …
[C3_pending_false_attempt] expect="Err~can't unify" actual=Err kind=UnifyErr ms=0.9 msg=can't unify Eq[[(Nat → Nat)], (x => match ((match x { case zero => k => k; case succ(j) => k => k }) Nat::zero) { case zero => zero; case succ(m) => succ m }), (x => match ((match x { case zero => k => k; case succ(j) => k => k }) Nat::succ(Nat::zero)) { case …
[C4_reflexivity_simple_control] expect="Ok~done" actual=Ok kind=OtherErr ms=0.6 msg=done
[C5_reflexivity_nested_stuck_break] expect="Err" actual=Err kind=UnifyErr ms=1.4 msg=can't unify Eq[[Nat], (match n { case zero => match m { case zero => n; case succ(n) => succ (nat_add n n) }; case succ(n) => succ (nat_add (match m { case zero => n; case succ(n) => succ (nat_add n n) }) n) }), (match n { case zero => match m { case zero => n…
[D1_zero_arm_canonical_conflicts] expect="Ok~done" actual=Ok kind=OtherErr ms=0.3 msg=done
[D2_zero_arm_inhabited_rejected] expect="Err~缺少构造子 c" actual=Err kind=OtherErr ms=0.1 msg=match 不完整：缺少构造子 c
[D3_zero_arm_stuck_index_conservative] expect="Err~缺少构造子 c" actual=Err kind=OtherErr ms=0.2 msg=match 不完整：缺少构造子 c
[D4_zero_arm_sum_sum_name_conflict] expect="Ok~done" actual=Ok kind=OtherErr ms=0.2 msg=done
[E1_loose_unregistered_type_equals_string] expect="Ok~done" actual=Ok kind=OtherErr ms=0.2 msg=done
[E2_registered_name_checked] expect="Err" actual=Err kind=UnifyErr ms=0.2 msg=can't unify Eq[[U], String, U] == Eq[[U], String, String]
[E3_registered_name_equals_u_control] expect="Ok~done" actual=Ok kind=OtherErr ms=0.2 msg=done
[E4_literal_eq_same] expect="Ok~done" actual=Ok kind=OtherErr ms=0.4 msg=done
[E5_literal_eq_different_rejected] expect="Err~can't unify" actual=Err kind=UnifyErr ms=0.6 msg=can't unify Eq[[String], ab, cd] == Eq[[String], ab, ab]
[E6_registered_prim_not_loose] expect="Err" actual=Err kind=UnifyErr ms=0.1 msg=can't unify String == (path: String) → U
[E7_missing_global_stays_stuck] expect="Ok~get_global" actual=Ok kind=OtherErr ms=0.1 msg=get_global missing
[E8_st2g_non_literal_not_loose] expect="Err" actual=Err kind=UnifyErr ms=0.2 msg=can't unify Eq[[U], String, (string_to_global_type s)] == Eq[[U], String, String]
[F1_eta_identity_accepted] expect="Ok~done" actual=Ok kind=OtherErr ms=0.5 msg=done
[F2_eta_wildcard_outer_body] expect="Any" actual=Err kind=UnifyErr ms=0.6 msg=can't unify Eq[[Nat], (match n { case _ => n }), n] == Eq[[Nat], (match n { case _ => n }), (match n { case _ => n })]
[F3_fake_fx_eq_x_rejected] expect="Err" actual=Err kind=UnifyErr ms=0.6 msg=can't unify Eq[[Nat], (match n { case zero => zero; case succ(k) => succ zero }), n] == Eq[[Nat], (match n { case zero => zero; case succ(k) => succ zero }), (match n { case zero => zero; case succ(k) => succ zero })]
[G1_splice_outer_binder] expect="Ok~) j" actual=Ok kind=OtherErr ms=0.2 msg=m => j => (match m { case zero => k => k; case succ(k) => k' => succ k' }) j
[G2_splice_two_pending_args] expect="Ok" actual=Ok kind=OtherErr ms=0.2 msg=m => j => k => (match m { case zero => a => b => a; case succ(k) => a => b => b }) j k
[G3_splice_stuck_argument] expect="Ok" actual=Ok kind=OtherErr ms=0.3 msg=m => (match m { case zero => k => k; case succ(k) => k' => succ k' }) ((match m { case zero => a => b => a; case succ(k) => a => b => b }) Nat::zero Nat::zero)
[G4_splice_reflexive_eq] expect="Ok~done" actual=Ok kind=OtherErr ms=0.6 msg=done
[G5_splice_distinct_pending_rejected] expect="Err" actual=Err kind=UnifyErr ms=0.6 msg=can't unify Eq[[Nat], ((match m { case zero => k => k; case succ(k) => k' => succ k' }) j), ((match m { case zero => k => k; case succ(k) => k' => succ k' }) Nat::succ(j))] == Eq[[Nat], ((match m { case zero => k => k; case succ(k) => k' => succ k' }) j), ((ma…
[H1_missing_arm] expect="Err~缺少构造子 false" actual=Err kind=OtherErr ms=0.2 msg=match 不完整：缺少构造子 false
[H2_wildcard_shadow_body_unchecked] expect="Err~遮蔽" actual=Err kind=Absurd ms=0.1 msg=分支不可达：模式 true 被前面的通配臂遮蔽
[H3_nested_coverage_gap] expect="Err~缺少构造子 cons" actual=Err kind=OtherErr ms=0.3 msg=match 不完整：缺少构造子 cons
[H7_nested_identity_match] expect="Err" actual=Err kind=UnifyErr ms=0.3 msg=can't unify Eq[[Nat], (match (match n { case y => y }) { case z => z }), (match n { case y => y })] == Eq[[Nat], (match (match n { case y => y }) { case z => z }), (match (match n { case y => y }) { case z => z })]
[H4_duplicate_ctor_arms] expect="Any" actual=Ok kind=OtherErr ms=0.2 msg=
[H4b_duplicate_ctor_arm_body_unchecked] expect="Any" actual=Err kind=UnifyErr ms=0.2 msg=can't unify Nat == String
[H5_nested_wildcard_shadow] expect="Err~遮蔽" actual=Err kind=Absurd ms=0.3 msg=分支不可达：模式 nil 被前面的通配臂遮蔽
[H6_unreachable_and_missing_together] expect="Err~缺少构造子 nil" actual=Err kind=Absurd ms=0.2 msg=match 不完整：缺少构造子 nil ⏎ 分支不可达：模式 cons(x, xs) 与被匹配类型不相容
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 2 filtered out; finished in 0.03s

```

### E3 已知缺口（mul_succ_left / 深模式 / fuel）

```text
[I1_mul_succ_left_default] actual=Err kind=UnifyErr ms=5.3 msg=can't unify Eq[[Nat], (match (match k { case zero => zero; case succ(n) => nat_add Nat::succ(n) (nat_mul Nat::succ(n) n) }) { case zero => Nat::succ(n); case succ(n) => succ (nat_add Nat::succ(n) n) }), Nat::succ((match k { case zero => nat_add n (nat_mul n k)…
[I2_mul_succ_left_step_hyp] actual=Ok kind=OtherErr ms=3.9 msg=
== known gaps: mul_succ_left (high fuel) ==
[I3_mul_succ_left_fuel400k] actual=Err kind=UnifyErr ms=5.4 msg=can't unify Eq[[Nat], (match (match k { case zero => zero; case succ(n) => nat_add Nat::succ(n) (nat_mul Nat::succ(n) n) }) { case zero => Nat::succ(n); case succ(n) => succ (nat_add Nat::succ(n) n) }), Nat::succ((match k { case zero => nat_add n (nat_mul n k)…
== known gaps: deep nested pattern boundary (default fuel 4096) ==
[I4_deep_pattern_d200] actual=Ok kind=OtherErr ms=387.4 msg=Nat::succ(Nat::zero)
[I4_deep_pattern_d380] actual=Ok kind=OtherErr ms=2022.2 msg=Nat::succ(Nat::zero)
[I4_deep_pattern_d400] actual=Ok kind=OtherErr ms=2619.7 msg=Nat::succ(Nat::zero)
[I4_deep_pattern_d600] actual=Ok kind=OtherErr ms=5088.1 msg=Nat::succ(Nat::zero)
== fuel override evidence (TYPORT_UNIFY_FUEL) ==
[I5_simple_eq_fuel1] actual=Ok kind=OtherErr ms=0.6 msg=done
[I5_simple_eq_fuel64] actual=Ok kind=OtherErr ms=0.5 msg=done
[I5_simple_eq_fuel400000] actual=Ok kind=OtherErr ms=0.4 msg=done
[I6_deep_pattern_d200_fuel64] actual=Ok kind=OtherErr ms=343.5 msg=Nat::succ(Nat::zero)
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 2 filtered out; finished in 10.49s
[FUEL] TYPORT_UNIFY_FUEL=None unify_fuel=4096
[FUEL] TYPORT_UNIFY_FUEL=Some("64") unify_fuel=64
[FRCS_HOLE] out_is_rigid=true lossy_readback=false fuel=0
[FRCS_CONTROL] out_is_u=true lossy_readback=false
test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 75 filtered out; finished in 0.00s

```

### E4 文档断言（with-K / add 引理 / budget）

```text
test probe_doc_claims ... [J1_with_k_principle] actual=Ok kind=OtherErr ms=3.0 msg=done
[J2_add_lemmas] actual=Ok kind=OtherErr ms=2.7 msg=done
[J3_stuck_match_bounded] actual=Err kind=Undecided ms=126.8 msg=无法判定：模式 refl(a) 的索引方程无法判定（卡住的相等性，或无法解出替换/rename）
[J4_stuck_match_four_defs] actual=Err kind=Undecided ms=65.2 msg=无法判定：模式 refl(a) 的索引方程无法判定（卡住的相等性，或无法解出替换/rename）
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 2 filtered out; finished in 0.20s

```

### E5 孪生交叉（ref vs run_fast）

```text
[TWIN A1_bad_only_c2] ref=Err twin=Ok ref_msg=match 不完整：缺少构造子 c1 twin_msg=
[TWIN B1_bad_only_a] ref=Err twin=Ok ref_msg=match 不完整：缺少构造子 b twin_msg=
[TWIN S1_cong_over_stuck_hyp] ref=Ok twin=Err ref_msg= twin_msg=can't unify Eq[[Nat], (match (match k { case zero => zero; case succ(n) => nat_add Nat::succ(n) (nat_mul Nat::succ(n) n) }) { case zero => Nat::succ(n); case succ(n) => succ (nat_add Nat::succ(n) n) }), (match (match k { case zero => match k { case zero => zero; case succ(n) => nat_add n (nat_mul n n) }; case succ(n) => succ (nat_add (match k { case zero => zero; case succ(n) => nat_add n (nat_mul n n) }) n) }) { case zero => Nat::succ(n); case succ(n) => succ (nat_add Nat::succ(n) n) })] == Eq[[Nat], (match (match k { case zero => zero; case succ(n) => nat_add Nat::succ(n) (nat_mul Nat::succ(n) n) }) { case zero => Nat::succ(n); case succ(n) => succ (nat_add Nat::succ(n) n) }), (match (match k { case zero => match k { case zero => zero; case succ(n) => nat_add n (nat_mul n n) }; case succ(n) => succ (nat_add (match k { case zero => zero; case succ(n) => nat_add n (nat_mul n n) }) n) }) { case zero => Nat::succ(n); case succ(n) => succ (nat_add Nat::succ(n) n) })]

```

### E6 M1 变异：既有 173 项测试在删掉 lossy 护栏后全绿

```text
test result: ok. 75 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.76s
test result: ok. 48 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 0.47s
test result: ok. 51 passed; 0 failed; 2 ignored; 0 measured; 0 filtered out; finished in 0.02s

```

### E7 M0 变异：H7 由 Err 变 Ok，S1 探针不变

```text
test probe_all ... [S1a_lead_bad_only] expect="Err" actual=Err kind=UnifyErr ms=1.3 msg=can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) })] == Eq[[Nat], (match (match b { case zero => Nat::s…
[S1a_lead_bad_only] FULL=can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) })] == Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x })]
[S1b_lead_witness_eq] expect="Err" actual=Err kind=UnifyErr ms=0.7 msg=can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) })] == Eq[[Nat], (match (match b { case zero => Nat::s…
[S1b_lead_witness_eq] FULL=can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) })] == Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x })]
[S1c_lead_full_false] expect="Err" actual=Err kind=UnifyErr ms=0.8 msg=can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) })] == Eq[[Nat], (match (match b { case zero => Nat::s…
[S1c_lead_full_false] FULL=can't unify Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) })] == Eq[[Nat], (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x }), (match (match b { case zero => Nat::succ(x); case succ(n) => Nat::succ(x) }) { case zero => x; case succ(n) => x })]
probe expectations failed (see printed matrix): ["E3_registered_name_equals_u_control", "H7_nested_identity_match"]
[H7_nested_identity_match] expect="Err" actual=Ok kind=OtherErr ms=0.3 msg=

> 注（E7）：该次 M0 运行时 E3 的探针期望尚未修正（`string_to_global_type "Nat"` 返回登记**类型** U 而非 Nat），
> E3 的失败是探针期望错误而非 M0 影响；同一轮矩阵里 H7 的 **Err→Ok** 才是变异差异。
> M0 结论只依赖 H7 与 S1a/S1b/S1c 的对照，二者在修正前后都不受影响。

```
