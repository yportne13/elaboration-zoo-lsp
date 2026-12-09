# L13a `mul_distrib_left` 失败：根因、证据与修复（2026-12-08）

> 团队实验记录（5 队并行 + lead 基础设施）。上游文档
> `docs/l07-msl-degree-analysis-2026-12-04.md §6.1j` 与 `docs/l13a-*` 的归因
> （「不是 case-tree 组合问题，是分支上下文 / 替换」「Nat 表示差异」）**均被证伪**；
> 以本文为准。

## 0. 一句话

L13a 的 `force` 里有一条 2026-12-04/05 为 `mul_succ_left` 加的**卡住 match 单层
组合重写**（只在「刚选中构造子分支」的一侧生效）。它让**同一个值**在比较两侧的
卡住 match 嵌套深度不同，而延续的 `unify` Match×Match 组合规则只能「各组合一层、
miss 即丢弃」，回读策略又被 `env1.len() != env2.len()` 门控 ⇒ 判不等。

修复 = 默认关闭两条组合重写（force 侧 + unify 侧）。效果：

- `nat.typort` **45/45 全绿**，`mul_distrib_left` 通过（`mul_assoc`/`pow_add` 级联消失）；
- 用户程序 `mul_distrib_left n a b` 端到端 Ok；
- 55 例差分矩阵上 L13a 与 L13 参考版判定**完全一致**（GAP 10 → 0）；
- 全量 lib 测试计数不变（`1279/1`、`1320/1`，唯一红是无关的既有 panic）。

另外单独发现并修掉一个**健全性缺陷**（同一族代码的另一半）：`unify` 侧组合重写
用**内层** pending 重建结果、丢弃外层 pending，且结构快路径只比内层 pending 长度 ⇒
只差外层 pending 的两个值被判相等，闭合假定理 `Eq (succ zero) (succ (succ zero))` 曾被接受。

## 1. 两个缺陷

### 缺陷 A（完备性，主线）：force 侧单层组合制造表示不对称

位置：`src/L13a_hybrid/mod.rs:1318-1332`（修复后默认关闭，`L13A_FORCE_COMPOSE=on` 复现）。

`mul_distrib_left` 的声明类型是 `Eq (n * (a + b)) ((n * a) + (n * b))`。在 `case succ(k)`
分支里精化把 `b := succ k` 代入目标类型，随后 `force` 求值 `n * (a + succ k)` 时：

1. `nat_mul` 的 scrutinee `succ (nat_add a k)` 是构造子 ⇒ 选中分支；
2. 臂体算出 `nat_add n (nat_mul n (nat_add a k))`，其 scrutinee `nat_mul n (nat_add a k)`
   本身是卡住 match ⇒ **该块把臂体再组合一层**（G）；
3. 证明体那侧的端点来自引理应用（卡住值），停在**未组合**形态（P）。

G 与 P 是同一个值（分配律），但嵌套深度差一层。`unify` 的 Match×Match 臂：

- 组合规则对**两侧各**组合一层，G 预组合过一层 ⇒ 组合后两侧 scrutinee 分别是
  `k` 与 `nat_add a k`，结构快路径 miss；
- miss 后组合结果被丢弃，回退比较**原始** scrutinee ⇒ `Rigid(k)` vs `Match` ⇒ Err；
- 唯一完备策略（两侧 quote 回读）被 `env1.len() != env2.len()` 门控，本 case 两侧 env
  长度都是 11 ⇒ 跳过。

白盒证据（`L13A_DBG_MM=1`）：默认模式 `mm#32`（a_inner=b_inner=true、env 相等、
组合→快路径 MISS）→ `mm#33`（只组合一侧、MISS）→ `ERR at scrutinee unify`；
`force-off` 下同样的 pair 直接走组合快路径 `Ok`。

### 缺陷 B（健全性）：unify 侧组合丢弃外层 pending

位置：`src/L13a_hybrid/unification.rs` 的 Match×Match 组合块（修复后默认关闭，
`L13A_UNIFY_COMPOSE=1` 复现）。

重写值用内层 `p1i/p2i`（内层 pending）重建，**外层 `pending1/pending2` 直接消失**；
组合后的结构快路径只检查 `pa.len() == pb.len()`（内层 pending 长度）。于是只差外层
pending 的两个值被判相等：

```typort
enum Nat { zero  succ(x: Nat) }
enum Eq[A](x: A, y: A) { refl(a: A) -> Eq a a }
def rfl[A][a: A]: Eq a a = refl a
def inner(m: Nat): Nat = match m { case zero => zero  case succ(j) => succ j }
def pick(m: Nat): Nat -> Nat =
    match (inner m) { case zero => k => k  case succ(i) => k => succ k }
def t(m: Nat): Eq (pick m (succ zero)) (pick m (succ (succ zero))) = rfl  // HEAD: Ok
def bad(x: Nat): Eq (succ zero) (succ (succ zero)) = t zero              // HEAD: Ok（闭合假定理）
```

实测：HEAD **Ok**；`L13A_NO_COMPOSE=1` **Err（正确拒绝）**；`FORCE_COMPOSE=off` 仍 **Ok**
⇒ 缺陷 A 的修法**不修复**缺陷 B，两条必须分开处理。

旁证：L13 参考版在同一输入上 **debug 构建直接 panic**（`debug_assert!(pending.is_empty())`，
`mod.rs:4595`）——全仓对「卡住 match + pending」的贯通都不完整（见 §7）。

## 2. 差分矩阵（A 队，55 例）

- `GAP@HEAD = 10`，`GAP@force-off = 0`：关掉 force 组合后，55 例上两版判定完全一致；
  force-off 下剩余的 12 个 L13a-Err **在 L13 也全部 Err**（6 条语句本身不成立、5 条
  属于正交 bug、1 条镜像脚本）。
- 最小差分对 `x_real_inline`：全显式 `nat_add`/`nat_mul`、无 `let`、无运算符糖，
  L13 Ok / L13a@HEAD Err / @force-off Ok。`l_lets_x`（prelude 原文逐字）同判定。
- 命中族 = 分配律归纳脚本（`case succ(k)` 里 `cong (nat_add n) IH` + assoc/comm/assoc，
  端点含 `nat_mul n (succ k)`）：10/10 命中，force-off 10/10 转绿；再叠 `NO_COMPOSE=1`
  仍全绿 ⇒ unify 侧组合非必要。
- 已证伪的维度：嵌套深度 1–4、单侧换端点、构造子生成点、单纯分支上下文、运算符糖、
  `let`、自递归、**nat prim / `Val::Nat`**（纯 `myadd`/`mymul` + 手证 comm/assoc 复刻
  同一脚本同样 Err，force-off 后 Ok）、Eq-vs-Nat。
- 真触发条件（C 队精确化）：声明类型含「对参数的 match」，且该值在 `case b` 分支里
  先建（stale match）后精化；IH 必须是**卡住的 def 调用值**，绑定变量假设不触发。

## 3. 消融矩阵（B 队，17 格）

| 配置 | core 失败 | nat 失败 | nat 首败 |
|---|---|---|---|
| HEAD 默认（force on, unify compose on） | 38 | 3 | #18 mul_distrib_left |
| force off | **35** | **0** | — |
| force off + NO_COMPOSE=1 | 35 | 0 | —（与上一行逐条相同） |
| NO_COMPOSE=1（force on） | 42 | 7 | #14 mul_zero_left |
| eager | 41 | 6 | #16 mul_succ_left |
| fixpoint（on / off） | 39 | 4 | #18（off 下把 #18/#19/#40 全拉回） |
| READBACK_GATE=always/never | 与该 force 档逐条相同 | | |

- force-off **单独充分**：消除的正是 {nat#18, #19, #40}，**无新增失败**；4 个单例全 Ok。
- unify 侧组合在 force-off 之后**零贡献**（6 格逐条相同）；在 force-on 下有贡献
  ——但那是靠缺陷 B 的假判等撑住的（同一配置下假定理也被接受）。
- `fixpoint`、`eager` 都是死路；`READBACK_GATE` 在本 bug 上不可观测（回读消不掉嵌套差）。

## 4. 参考版为什么从不失败（C 队）

- L13 的 `force_inner` **没有 `Val::Match` 臂**（`src/L13_namespace/mod.rs:3576`，
  孪生 `force.rs:593` 同为 WHNF 叶）⇒ 不重选分支、不组合；全仓除 L07/L13a 外无
  `compose_case_trees` 的定义/调用。
- L13 的 Match×Match 判等 = 结构快路径 + 逐分支 fresh-rigid 重求值
  （`unification.rs:1511-1595`）+ Match×非-match 只认严格 eta；无组合、无 quote 回读。
- 结论：L13 **从不构造组合形态**，两侧停在同一未组合规范形；L13a 的「模式精化 → stale
  match → force 重选 → 组合」是唯一生产者。C2：深度 1–6 对 L13 都不是变量（该族不进
  分支精化）。

## 5. 修复（已落地）

| 文件 | 改动 |
|---|---|
| `src/L13a_hybrid/mod.rs` | `FORCE_COMPOSE_MODE` 默认 `Off`；`L13A_FORCE_COMPOSE=on` 复现旧行为，`=eager` 为更激进对照 |
| `src/L13a_hybrid/unification.rs` | unify 侧组合默认关闭；`L13A_UNIFY_COMPOSE=1` 复现旧行为；`L13A_NO_COMPOSE=1` 仍是强制关闭 |
| `tests/l13a_compose_regression.rs`（新增） | 4 条钉：假定理必拒 / `mul_distrib_left` 必过 / core prelude nat 全绿 / 用户代码可用 |
| `L13a_hybrid::prelude_cxt_diag` + `DeclDiag`（新增 API） | 逐 decl prelude 诊断，供验收/实验复用 |

保留的实验开关（全部默认 = 修复后行为，均 env-gated）：`L13A_FORCE_COMPOSE=on|eager`、
`L13A_UNIFY_COMPOSE=1`、`L13A_NO_COMPOSE=1`、`L13A_COMPOSE_MODE=fixpoint`、
`L13A_READBACK_GATE=envlen|always|never`、`L13A_DBG_MM=1`、`L13A_DBG_DECLS=1`。

**机制论证（为什么不可能再错）**：比较器回到「只递归、不改写值」的不变式——
值表示不再依赖求值历史，比较两侧永远看到同一种嵌套形态；组合律不再参与判等，
因此 pending 也永远不会被重建丢字段。`a9410f00` 的「同名全局 + 实参逐对相等」短路
（同余律，单向充分条件）独立接管了 `mul_succ_left`。

## 6. 验证（E 队 + lead 复跑）

| 项 | 数字 |
|---|---|
| `cargo test --lib` | 1279 passed / 1 failed / 13 ignored（与修复前逐位相同） |
| `cargo test --features l13a --lib` | 1320 passed / 1 failed / 13 ignored（唯一失败是无关的 L13 quote panic） |
| `tests/l13a_compose_regression.rs` | 4/4 pass |
| `tests/team_e_verify.rs` 闸门 | 11 行 0 failing；目标行 Err→**IMPROVED**；安全阀仍 Err |
| core prelude 装载 | 56–74 ms，失败 38 → 35（**nat 0 败**） |
| 用户程序 | basic nat Ok（不变）；`b.not` / `xs.length` 仍 Err（正交的 inherent impl 缺陷，见 §7） |

## 7. 未解决 / 正交（不在本次范围）

1. **core prelude 余下 35 败全部是 inherent impl 缺陷**（另一机制）：`impl[T] T[..]`
   泛型接收者**静默丢方法**；同一类型第二个 `impl` 报 `redefine $trait_name$X` 并污染
   trait 表 ⇒ `Boolean.not`、`List.map/length` 等用户可见缺失。参考版用 namespace 注册
   （`src/L13_namespace/elaboration.rs:2028-2146`），L13a 走合成 trait 脱糖，需设计层修复。
2. **L13 参考版 `quote` 的 pending panic**（HEAD 唯一红测试）：`debug_assert!` 在
   `src/L13_namespace/mod.rs:4595`；release 下静默丢弃 pending 实参。L13a 的 quote 已正确
   （折成 `Tm::App` 链），建议把那段移植回 L13。
3. **运算符糖出现在类型/参位**时的 `can't unify (n': Nat) → Nat == (n': Nat) → Nat`
   （A 队正交发现，两版都拒）。
4. L07 里同一份 force 侧重写在 `L07_COMPOSE` 下默认关闭，且带 `inner_env_ok`、
   `a_inner != b_inner` 两道 L13a 丢掉的守卫；L08–L12 无该块。当前证据不支持重新开启。

## 8. 复跑

```powershell
# 修复后的验收
cargo test --features l13a --lib
cargo test --features l13a --test l13a_compose_regression -- --nocapture
cargo test --features l13a --test team_e_verify -- --nocapture

# 复现旧行为（缺陷 A / B）
$env:L13A_FORCE_COMPOSE='on'; cargo test --features l13a --test l13a_compose_regression -- --nocapture
$env:L13A_FORCE_COMPOSE=$null; $env:L13A_UNIFY_COMPOSE='1'; cargo test --features l13a --test l13a_compose_regression -- --nocapture
```


## 9. 2026-12-09 续：inherent impl 缺陷簇（第一部分，已落地）

`mul_distrib_left` 修好后，core prelude 余下 35 个失败**全部**是 inherent impl 机制。
本轮修掉「泛型接收者」这一类：

- **根因**：`impl[T] L[T] { ... }` 脱糖成合成 trait `$trait_name$L`；TraitDecl 的参数
  向量是 `[Self] ++ impl 参数`（`out_param` 长度 2），但实例断言只填 `[Self]`（长度 1）。
  `trait_wrap` 构造的目标是 `[recv] ++ 通配`（长度 2），`try_resolve` 的实参个数相等
  检查直接拒绝 ⇒ 泛型接收者上的方法**静默不可见**（`l.one` → `` `l`: has no object `one` ``）。
- **修复**：实例断言 / 合成实例值 / 返回类型补上 impl 参数位（concrete impl 的 params
  为空 ⇒ 行为不变）。`src/L13a_hybrid/elaboration.rs`。
- **实测（含 §9.1 去重后）**：core prelude 失败 35 → **18**；`impl[T] L[T]`（泛型）、
  `impl L[Nat]`（具体）、`this.sibling`、带参数方法、同型两块 impl 均 Ok。
  新钉 `tests/l13a_inherent_impl.rs`（5 条全绿）。

### 9.1 第二部分（已落地）：同名合成 trait 去重

同一类型可以有多个 `impl T { ... }` 块（`bool.typort` 两块、`list.typort` 三块），
每块脱糖成同一个合成 trait 名 → 第二块建 TraitDecl 报 `redefine`，且 TraitDecl 是
**先写 trait 表、后建 enum**，失败后把第一块的方法表覆盖掉（`Boolean has no field not`
的来源）。修复：按块序加 `#n` 后缀（`cxt.decl_get` / `trait_definition` 撞名时递增），
`trait_wrap` 仍按方法名扫表，不依赖唯一名。

**实测**：core prelude 失败 31 → **18**（`redefine` 类 9 条 + 其级联全部消失）；
`tests/l13a_inherent_impl.rs` 5 条全绿（含两块同名 impl 同时可见）。

**注**：先前把「方法参数是函数类型」当成缺陷是**探针语法错误**——本语言的 lambda
写作 `x => x`（没有 `fun` 关键字），改对后 `l.m2 (x => x)` 正常。

### 9.2 第三部分（已落地）：合成派发项的隐式位顺序 —— core prelude 清零

`list #2` / `vec #3` 的 `xs.reverse.append` 报 `has no object append`。白盒追踪显示
接收者类型竟是 `Π($$: Trait…)`——因为 `trait_wrap` 合成的派发项

```text
let $m : Π(trait_params … [$this: Self] [$$: Trait] 方法参数) -> ret
        = λ… λthis λ$$ λf. $$.$m $this f ; $m x
```

把 `$$`（实例）排在 `$this` **之后**：`$m x` 只给一个显式实参，`x` 绑定到 `$this`
之后类型仍停在 `Π($$: Trait…)`；一旦「派发结果继续投影」（`xs.rev.app`），接收者就被
当成函数类型 ⇒ no-candidate ⇒ `has no object app`。把 `$$` 调到 `$this` 之前，
隐式插入（Self / T / $$）先补齐，`x` 落到 `$this`，返回类型就只剩方法自身参数。

**实测**：core prelude 失败 **18 → 0**（15 个文件、全部 decl 通过）；
累计 38 → 35 → 31 → 18 → **0**。`tests/l13a_inherent_impl.rs` 7 条全绿，其中
`core_prelude_loads_without_failed_decls` 把「core 零失败」钉死。

### 9.3 第四部分（已落地）：装载器钩子 + 三处语义对齐 —— HDL 段 747 → 162

| 修复 | 内容 | 失败数 |
|---|---|---|
| `nat_to_dec` / `width_range` / `nat_is_ground` | L13 `register_nat_builtins` 的 L13a 对应物（nat 之后注册；走一元链计数） | 747 → **682**（`show` 35→1，`hdl-verilog` 76→66） |
| 跨文件宏累积 | `parse_bridged_with` 把每个文件的 exports 喂给下一个（此前永远空表、丢弃 exports） | 682 → 682（本仓 HDL 无跨文件宏用例；为对齐 L13 装载语义保留） |
| `string_to_global_type` | 对类型声明返回其 `val`（enum 即类型本身）；其余仍走 `ty`（保留 L07 对函数值的加固） | 682 → **654**（`hdl-core` 28→13：`WhenStack`/`create_global` 簇） |
| 无注解 `let` 绑 match | 造 fresh meta 当绑定类型、用 check 模式编译值（`let newAcc = match acc {…};`） | `hdl-core` 13→6（`wrapLevels` 级联清零） |
| `str_eq` 返回 Boolean | prelude 把 `str_eq` 当 Boolean 值 `match`；L13a 注册类型是 String、返回字面量。改为 bool.typort 之后覆盖登记 `String→String→Boolean`，归约返回构造子值（装载前退回字面量） | 654 → **162**（`hdl-core`→0；`hdl-signals` 140→10、`hdl-verilog` 66→5、`hdl-utils` 31→8、`hdl-verilog-compat` 20→9） |

新增钉：`tests/l13a_prelude_hooks.rs`（3 条快测 + 1 条 ignored 的 HDL 全量装载验证）。
全量 `cargo test --features l13a --lib` 1321/0。

### 9.4 第五部分（已落地）：trait 默认方法体 —— HDL 段 162 → 23

`hdl-types` 的 `impl Data for Bool` 只实现了 `:=` / `expr`，`<>` 靠 `trait Data` 里的
**默认方法体**。L13a 的 bridge 把默认体记成「语义损失」丢掉、`ast::TraitDecl` 只存
签名、`elab_impl` 也不填 ⇒ `Data.mk` 应用少一个字段，报
`can't unify Data[Bool] == (<>: (this: Bool) → (that: Bool) → Unit) → Data[Bool]`，
并让 `hdl-ops` 的全部 trait impl 一起失败（70 条）。

修复（与 L13 `elaboration.rs:2226-2268` 同构）：

1. `ast::TraitDecl.methods` 的第 4 项 = `Option<Raw>` 默认体；bridge 原样带给精化器；
2. `trait_definition` 的方法表同扩；`trait_wrap` 的派发仍只用签名；
3. `elab_impl`（`!need_create` 路径）按 **trait 声明顺序** 组装方法表：impl 提供者取
   impl 版本，缺失者取默认体；无默认体且未实现 ⇒ 明确报错（不再静默错位）。

**实测**：HDL 段 162 → **23**（`hdl-ops` 0、`hdl-stream` 0、`hdl-signals` 0、
`hdl-utils` 8、`hdl-types` 2、`hdl-verilog` 5、`hdl-check` 3、`hdl-check-graph` 2、
`hdl-verilog-compat` 1、`hdl-misc-io` 1、`show` 1）。core prelude 保持 0。
全量 `cargo test --features l13a --lib` 1321/0；`tests/l13a_prelude_hooks.rs` 新增默认体钉。

**余下 23 条**：

- `hdl-check #59 ruleConnDir`：`can't unify Option[[…]] == …`（级联 `runChecks`/`checkModuleTree`
  与 `hdl-check-graph` 两条）。
- `hdl-types #7/#18`：`redefine "Into"[Sum(Boolean)]` / `[Sum(Nat)]`——instance def 名
  （`typ_name`）撞车，需查是否重复声明或 `typ_name` 生成规则。
- `hdl-utils` 8 条：`cannot project field zz_expr`（`Data` 默认 `<>` 体的字段投影，
  可能与本轮默认体填充暴露的边界有关）。
- `hdl-verilog` 5、`hdl-verilog-compat` 1、`hdl-misc-io` 1、`show` 1。
- 装载耗时 35s（更多 decl 真正通过精化；性能债）。
### 9.5 第六部分（已落地）：实例 def 名保留 out 位 —— HDL 23 → 20

同一个 Self 类型可以有只差输出参数的多个实例（`impl Into[Bool] for Nat` 与
`impl Into[String] for Nat`）。L13a 的 `typ_name` 用**过滤后**的断言实参生成，
于是 `show #16 Nat` 与 `hdl-types #18 Nat` 撞名（`redefine "Into"[Sum(Nat)]`），
`hdl-types #7 Boolean` 同理。修复：名字用**未过滤**（含 out 位）的实参向量，
断言匹配仍用过滤后的（L13 `elaboration.rs:2219` 同款）。

实测：23 → **20**（`redefine "Into"…` 三条消失）。

**`redefine default`（hdl-verilog-compat #8）不是本层问题**：`hdl-ops.typort:680`
已有顶层 `def default(body: …)`，同文件再定义 `def default: CaseDefault` 必然撞名；
L13 参考版同样会丢第二条（它的装载器继续语义让文件级判定照常通过）。记录在案，
不改 prelude。

**余下 20 条的共同根因（下一项设计级修法）**：`trait_wrap` 的**通配参数派发**。
它给 trait 参数（Self 之外）一律填 `Flex(u32::MAX)` 通配，而不是从接收者类型
（`Sum` 的 params）经选中实例反推出具体值。于是方法签名里提到该参数的绑定器类型
仍是未解 meta：`this.vals.map(x => x.zz_expr)` 里 `x : ?T`，投影 `x.zz_expr` 直接报
`cannot project field`（hdl-utils 8 条），`Option/List` 那两条长类型不匹配也是同族。
L13 没有这个问题：它把 inherent/impl 方法注册成 `Type.method` namespace def，
`Self` 一实例化，参数随之被普通合一解出。⇒ 下一轮应改 `trait_wrap`：按候选实例把
接收者类型与实例断言第 1 实参 `val_match`，用解出的替换去填其余 trait 参数
（`Synth` 需要暴露一个 `instantiate` 入口）。
### 9.6 第七部分（已落地）：trait_wrap 具体化 trait 实参 —— HDL 20 → 12

`trait_wrap` 过去给 Self 之外的 trait 参数一律填 `Flex(u32::MAX)` 通配。方法签名
若提到这些参数（`Vec.map` 的 `f: T -> U`），绑定器类型就停在未解 meta：
`this.vals.map (x => x.zz_expr)` 里 `x : ?T`，`x.zz_expr` 投影直接报
`cannot project field`（hdl-utils 8 条）。

修复（两件）：

1. `Synth::instantiate_for(trait, recv, wildcard)`：用接收者类型与候选实例断言的
   第 1 实参做一阶 `val_match`，用得到的替换把其余实参**具体化**（未绑定位退通配）；
2. `Infer::tm_to_raw`：把推导出的实参 `quote` 成 `Tm` 再转成 `Raw`（作用域由 quote
   的层级换算保证，Raw 侧只剩名字查表），然后在合成派发项的**应用链**上把实参
   作为隐式项喂回 `$m`——方法签名里的绑定器类型随之实例化。

只在**无 out 位**的 trait 上启用（有 out 位时过滤后的断言位置与合成 let 的参数位
对不齐，保守退回通配）；任一实参转不回 Raw 也退回旧行为。

**实测**：HDL 20 → **12**（`hdl-utils` 8 条清零）；core prelude 保持 0；
全量 `cargo test --features l13a --lib` 1321/0；三个回归钉全绿。
装载 37.5s。

**余下 12 条（10 条来自两个 decl + 级联）**：

- `hdl-check #59 ruleConnDir`：`can't unify Option[[(?<meta> … lcons c t)]] == Option[[PortEntry]]`
  ——goal 侧形如 `Option[?m …]`（**未解 meta 带长 spine**），不是类型形状而是推理残留；
  级联 `runChecks` / `checkModuleTree`（hdl-check-graph 2 条）。
- `hdl-verilog #116 manifestExtraCdPorts`：`List[[(?<meta> …)]]` 同型 + 4 条级联。
- `hdl-misc-io #22`：`UInt[vw] == PriorityMuxExpr[UInt[vw], w]`——**Into 强制/隐式转换**
  缺失（期望位置直接比定义相等，而不是走实例）。
- `hdl-verilog-compat #8 redefine default`：prelude 自身名字撞车，L13 同样会丢（记录在案）。
### 9.7 余下 12 条的定位（2026-12-09 末）：let-match 的 fresh meta 路径

最小复现（core prelude 即可，无需 HDL）：

```typort
def fp(xs: List[Nat], s: String): Option[Nat] = None

def t1(opt: Option[String], xs: List[Nat]): Option[Nat] =
    let r = match opt {
        case None => None
        case Some(m) => fp xs m
    };
    r
```

| 变体 | 判定 |
|---|---|
| 上面的无注解 let + match | **Err**：`can't unify Option[[(?2187 T A B … Option::Some(m) xs)]] == Option[[Nat]]` |
| `match` 直接作 def 体（期望类型已知） | Ok |
| `let r: Option[Nat] = match …`（有注解） | Ok |
| `let r = Some zero;`（无 match） | Ok |
| `def v5: Option[Nat] = None` | Ok |

失败形态是 `Option[?m <长 spine>]`：`?m` 是**带 pruning 脊柱的未解 meta**，脊柱上的
显示名（`T A B U Ok Err len …`）来自**别的上下文**（prelude 的泛型 def），说明该 meta
要么是装载期留下的陈旧 meta 被存进 decl 值（构造子/递归 def 的隐式参数），要么是
`?meta` 的 pruning 脊柱在合一求解时要 `invert` 却对不上当前层级。`invert` 失败 ⇒
`Option[?m …] == Option[Nat]` 判不等。

影响：`hdl-check #59 ruleConnDir` 与 `hdl-verilog #116 manifestExtraCdPorts` 正是这种
「无注解 let 绑 match」写法，两条各带 3–4 条级联（共 10 条）；另 2 条是
`hdl-misc-io #22` 的 `Into` 强制缺失与 `hdl-verilog-compat #8` 的 prelude 自身撞名。

下轮入口：查 `?m` 来源（是 decl 值里的陈旧 meta，还是 let 的 fresh meta 的 pruning 脊柱），
两条线索：(a) `fresh_meta` 的 `AppPruning` 在深上下文里的 `invert` 行为；
(b) 装载期是否有未解 meta 随构造子/def 值落进 decl 表（`elab_decls` 只回滚 meta 水位，
成功 decl 的未解 meta 仍留在 `Infer` 里）。
#### 9.7 续（当轮实验结论）

**确诊**：失败值是 `?m <spine>`，其中 spine 的一项就是**模式匹配的构造子值**
（`Val::SumCase { typ: Sum("Opt"…), case_name: "some" … }`，实测 Debug 输出）。
`invert` 只接受裸 `Rigid`（非变量实参直接 `Undecided` 失败），所以该 meta 永远解不出来：
`Opt[?m (Opt::some m)] == Opt[Nat]` 就判不等。触发条件是「模式分支里创建、期望类型却是
一个 meta」——无注解 `let` 绑 match 正是如此（`none` 的隐式类型参数在分支 cxt 里造 meta）。

**试过并失败（已回退，记录以免重蹈）**：把 `fresh_meta` 的 pruning 脊柱过滤成「只留裸
rigid 槽」。断了的不是脊柱本身，而是**元变量类型的闭合层数与脊柱实参数必须相等**——
`close_ty` 把 meta 类型按**全部** locals 封成 Π 链，跳过脊柱槽 ⇒ 应用实参不足 ⇒ 处处
`meta type Pi(…)`，prelude 一次从 12 掉到 703 败。

**正确修法（下一轮，二选一）**：

1. 把「不可逆的脊柱项」按 `invert_go` 里已有的**非线性剪枝**路径处理（类似重复 rigid 的
   `nlvars`）：标记该位为 prune，让 `prune_ty` 把 meta 类型里对应 Π 层剪掉；需要先核对
   `lams(pren.dom, …)` 的层数与剪枝后类型的**派生一致性**（这是唯一有风险的点）。
2. 或让模式分支的 cxt 槽绑定为 fresh rigid（L13 参考版的形状），值走精化替换——更大的
   架构改动，但能一次性消掉这类「分支里的 meta 脊柱」问题。

另：`instantiate_for` 现在会跳过仍含通配（`MetaVar(u32::MAX)`）的实例——通配不能进
`quote`（`quote` 会 force 它，meta 表越界 panic），已在同一提交加固。
### 9.8 第八部分（已落地）：pruning 脊柱剪枝 + check_comb_cycles —— HDL 12 → 2

**(1) invert 的非裸 rigid 脊柱项按剪枝处理**（`12 → 4`）。
无注解 `let` 绑 match 时，构造子（`none` 等）的隐式类型参数在模式分支里创建 meta，
其 pruning 脊柱含**模式构造子值**（`Val::SumCase`）；`invert` 只接受裸 `Rigid`，
于是 `Opt[?m (Opt::some m)] == Opt[Nat]` 永远判不等。现在 `invert_go` 把不可逆项
当**非线性剪枝**处理（sentinel 级别进 `nlvars` ⇒ Pruning 该位 None）；`solve_with_pren`
保留原 Π 层数（= spine 长度），解若真依赖该槽 `rename` 仍失败 ⇒ 不会把判不出来当相等。

**(2) `check_comb_cycles` 内建移植**（`4 → 2`）。`hdl-check-graph.typort` 末尾调用
Rust 内建 `check_comb_cycles(md.name, joinEdges(...))`，L13a 的 Cxt 从未注册它，
`checkModuleAll` / `checkModuleTreeAll` 因缺名失败。移植方式：L13 `cxt.rs` 里
**纯 Rust** 的 `comb_cycle_reports`（解析边 → 迭代 Tarjan SCC → 简单环重构 → 逐环
条件互斥豁免）逐字搬到 `src/L13a_hybrid/comb_cycles.rs`；`prim_reduce` 新增
`check_comb_cycles` 臂取两个字符串实参、把报告经共享 `push_check_issue`
（从 `report_check_issue` 臂提取）写回 CheckIssues；`Cxt::new` 注册
`(module: String, edges: String) -> Type 0`。**不是空桩**：组合环检测真实生效。

实测量级：HDL 段 12 → 4 → **2**；core 保持 0；`--features l13a --lib` 1321/0；四组回归钉全绿。

**余下 2 条（都不是装载器/推理缺陷）**：

- `hdl-misc-io #22 decoderValueUInt`：`val: UInt[vw] = priorityMux(...)`，函数返回
  `PriorityMuxExpr[UInt[vw], w]`——prelude 依赖**期望类型处的 `Into` 强制**，
  L13a 的 `check` 在「期望 ≠ 推断」时只报 unify 失败，没有「试 `Into` 实例」这条。
  待查 L13 的同位置实现是否真有 coercion。
- `hdl-verilog-compat #8 redefine default`：`hdl-ops:680` 已有顶层 `def default`，
  同文件再定义 `def default: CaseDefault` 必然撞名；L13 参考版同样丢第二条。
- 装载耗时 37s（性能债）。
#### 9.8 末：`decoderValueUInt` 的最小复现尝试（未命中，留线索）

源码是 `priorityMux(oh, values, dflt).into`（显式 `.into`，不是隐式 coercion）。
在 core prelude 上做的两个同形探针都 **Ok**：`struct Box[T]{inner: Option[T]}` +
`impl[T] Conv[Option[T]] for Box[T]` 上的 `b.conv`；一参泛型 struct 的 `.into` 派发
正常。说明缺陷只在**带索引实参的 struct 自类型**（`PriorityMuxExpr[UInt[vw], w]`，
`T: Type 0` 与 `width: Nat` 混合）上出现，或与 `Bit`/`Vec` 实数参求值相关。
下一步用 hdl 的 `PriorityMuxExpr` 原样形状做探针（`struct PV[T: Type 0, w: Nat]` 的
最小重写会先撞 `Type 0 == Nat`，说明探针本身的 struct 参数写法与 hdl 不完全同形，
需直接抄 `hdl-utils.typort:507` 的定义）。
### 9.9 第九部分：最后一条真实失败的完整诊断（未修，设计级）

`hdl-misc-io #22 decoderValueUInt`：`priorityMux(oh, values, dflt).into`。

**根因**（白盒实测）：`Into` 的实例断言**过滤掉了 out 参数**（`O`），求解器无法
区分 `Into[P2[...]]` 与 `Into[UInt[vw]]`。而 `impl[T] Into[T] for T`（op.typort 的
兜底实例）注册最早、其自类型是裸 rigid，`val_match` 对任何接收者都成立 ⇒ `x.into`
先命中兜底，`?O := Self`（= `P2[...]`），与期望 `UInt[vw]` 判不等。

**试过并回退**：在 `Synth::new_subgoal` 里把「断言第 1 实参是裸 rigid」的兜底实例
排到具体实例之后。结果：`decoderValueUInt` 修好，但 `hdl-ops #8/#11` 破——
`impl Add[Nat, SInt] for SInt` 的 `this + that.into` 里 `that : Nat`、期望类型还是
`Nat`，此时**只有兜底能给出正确结果**；具体实例（`Into[String] for Nat`、
`Into[UInt[..]] for Nat`…）被优先选中后反而错（2 → 3 败）。⇒ 实例选择必须**由期望
类型定向**，不能全局偏好具体实例。

**正确修法（下一轮）**：期望类型定向派发。

1. `Instance` 增加**未过滤**的实参向量（`elab_impl` 里 `trait_param_named` 现成，
   过滤前就是它）；
2. `Synth::out_param_candidate(trait, recv, expected, out_mask)`：用 `val_match(recv, full[0])`
   得到的替换去具体化 out 位，再与 `expected` 比较——兜底实例的 out 位与 self 同源，
   代入后 = recv ≠ expected，自然被排除；具体实例的 out 位代入后 = expected ✓；
3. `check` 新增 `(Raw::Obj(x, f), expected)` 分支：先按普通 infer 走，若与期望不符，
   再用 `expected` 过滤候选 trait 并（强制选中后）走 `trait_wrap`，合成的 `$m x`
   返回类型是 `?O`，与 `expected` 合一即解；`$$` 的类型变为 `Into Self expected`，
   求解器按具体实例解出。
4. 这条做通后 `decoderValueUInt` 应转 Ok，HDL 段只剩 `redefine default`——
   **那是 prelude 自身的名字撞车，L13 参考版同样会丢第二条**，即装载完备度与参考版持平。
#### 9.9 续：期望类型定向派发的两次实验（都已回退，记录以免重蹈）

为修最后一条（`decoderValueUInt`），按 §9.9 的设计实现了一版：

1. `Instance.full_arguments`（未过滤实参）＋ `Synth::out_param_candidate`（out 位代入后
   与期望比对——兜底实例因 out 与 self 同源被排除）；
2. `Synth::synth_hinted`（根目标实例过滤）＋ `Infer.out_hint`；
3. `check` 新增 `(Raw::Obj(x, f), expected)` 分支：把期望作为提示设进 `out_hint`；
4. `solve_trait` 从 trait Sum 的 out 位取值给提示。

**实测 1**：只上 1–4、不加别的 —— prelude 仍是 **2 败**，`decoderValueUInt` 不变。
白盒追踪（`L13A_DBG_HINT`）显示：`check` 分支确实命中、`trait_wrap` 拿到
`hint=Some(Option[Nat])`、根目标过滤后只留具体实例（`kept=1`），但派发项的 `$$` 元变量
在**应用/隐式插入阶段**就被 `solve_trait` 解成了兜底实例，把 `?O` 钉成 `Self`——
此后 `check` 的 `Option[Nat] ?O` 合一才失败。顺序是「实例先解、期望后到」。

**实测 2**：再加「out 位未解时 `solve_trait` 推迟（返回 None，留到 `solve_multi_trait`）」
—— prelude 一次从 2 败掉到 **572 败**（1.1s 就大面积失败）：运算符派发（`Add`/`Mul` 的
out 位 `O`）在很多位置**必须**靠兜底/首个实例先解出来（`?227.+` 之类全部未解），
推迟会把整片 `+`/`*` 打掉。已整体回退（工作树回到 HEAD）。

**结论**：不能靠「全局推迟」或「全局实例排序」；也不能只给求解器加提示。正确的着力点是
**在 `check` 定向派发里先把派发结果的 out 元变量钉成期望类型**（再做 `$$` 的实例求解），
即把「期望」写进合成项的 trait 断言，而不是事后过滤实例。这需要改动合成项构造
（`trait_wrap` 目前不知道期望类型，`$$` 的断言实参是通配/未解 meta）。下一轮从这里入手，
并保留 `out_param_candidate` + `full_arguments` 作为「按 out 值筛实例」的原语（本次实现
已验证它们在根目标上工作，`kept=1/3`）。
#### 9.9 续 2：第三次实验 —— 把 out 位钉进合成项断言（半成，已回退）

按「在 `check` 定向派发里先钉 out 元变量」的思路实现：`trait_wrap` 在合成 `$$` 的
trait 断言时，把 out 位直接写成期望类型（`quote` → `tm_to_raw` 引回 `Raw`），
并让 `synth` 按 out 值过滤实例（`synth_hinted`）；`solve_trait` 也从 trait Sum 的
out 位取提示。

**实测**（core prelude 快速探针）：`a.into : Option[Nat]` 的错误从
`Option[[Nat]] == Q[[Nat]]` 变成 **`O == Option[[Nat]]`** —— 前进了半步：实例选择不再
错，但合成 let 的**返回类型**仍是 `Raw::Var("O")`（trait 的 out 参数名），于是
`$$.into $this` 的类型（钉死后是 `Option[Nat]`）与 let 的 codomain（rigid `O`）判不等。

⇒ 还差最后一步：把 `ret_type`（以及 `methods_params` 里对 out 参数名的引用）按
`exp_raw` 做**项级替换**（`Raw::Var(out_param_name)` → 期望项的 `Raw`），或者干脆在
有期望时把 out 参数从合成 let 的参数表里去掉。两条都需要一个 `Raw` 变量替换器
（~50 行，注意遮蔽捕获）。本轮时间用尽，代码已回退到 HEAD（prelude 仍 2 败、全量绿）；
下次直接从这里接着做。
### 9.10 第十部分（已落地）：期望类型定向派发 —— HDL 2 → 1（与参考版持平）

**做法**（对应 §9.9 的设计，第三/四次实验的收敛版）：

1. `Instance.full_arguments`：保存**未过滤**的断言实参（含 out 位）；
2. `Synth::out_param_candidate`：用 `val_match(recv, full[0])` 的替换去具体化 out 位，
   再与期望比对——兜底实例的 out 位与 self 同源，代入后 = recv ≠ expected 自然被排除；
3. `Synth::synth_hinted`：只对**根目标**按 out 值过滤实例；
4. `Infer.out_hint` + `check` 新增 `(Raw::Obj(x, f), expected)` 分支：期望类型进提示；
5. `trait_wrap`：单 out 位且有期望时，把**合成项断言的 out 位**、**返回类型**、
   **方法参数**里的 out 参数名都换成期望项（`quote` → `tm_to_raw` + `raw_subst_var`）；
6. `solve_trait`：out 位已解出具体值时按它过滤实例。

**顺带修掉一个健全性洞**：`solve_trait` 过去对「实例类型与目标类型的合一」写的是
`let _ = self.unify(...)`——失败被忽略。钉死断言 out 位之后，兜底实例会顶替具体实例，
让 `def u(a: Nat): Option[Nat] = a.into` **静默通过**。现在该合一失败即视为实例不可用
（如实报错，不猜）。这正是 `tests/l13a_into_dispatch.rs` 的健全性钉。

**实测**：HDL 段 2 → **1**；剩下的 `hdl-verilog-compat #8 redefine default` 是 prelude
自身顶层 `def default` 撞名，**L13 参考版同样丢第二条** ⇒ L13a 的 prelude 装载完备度
与参考版**持平**。core 0；`--features l13a --lib` 1321/0；回归钉：
`l13a_into_dispatch` 4、`l13a_compose_regression` 4、`l13a_inherent_impl` 7、
`l13a_prelude_hooks` 4(+1 ignored)、`l13_quote_pending` 4 全绿。

这一条把本轮系列的总账收在：**HDL prelude 747 → 1**（且那 1 条与 L13 一致）。
### 9.11 第十一部分（已落地）：删掉 vacuous `enum SwitchKey` —— HDL prelude 1 → 0

**根因**（`L13A_DBG_REDEF` 白盒打印）：`hdl-bus.typort:329` 的
`enum SwitchKey { default }` 是**死代码**（它自己的注释就写 “Unused — 纯占位”），
但 L13a 把 enum 构造子按**裸名**登记进全局 decl 表，于是构造子 `default` 占住了名字；
hdl-verilog-compat 的 `def default: CaseDefault = caseDefault` 每次装载都报
`redefine default` 被丢弃——连带 `case (x) L: … default: … endcase` 的标签位解析到
`SwitchKey.default`（类型 `SwitchKey`），于是文档承诺的 `default:` 标签在**两个引擎**
里都不可用。

**修复**：删掉这个 vacuous enum（5 行）。`def default` 随即注册成功，`CaseDefault`
标签可解析。注意这是**共享 prelude** 的改动，L13 参考版同样受益。

**实测**：全量 prelude（core + HDL + show）**0 失败 decl**（此前 1）；装载 37.9s。

**新增门禁**（`tests/l13a_prelude_hooks.rs`，都 `#[ignore]`、各约 40s）：

- `full_prelude_loads_without_failed_decls`：全量装载后**不得有**任何失败 decl ——
  装载完备度的总门禁（与 L13 参考版对齐）；
- `verilog_compat_default_label_resolves`：`def dflt: CaseDefault = default` 能通过。

**账**：本轮系列 HDL prelude **747 → 0**；core 0；`--features l13a --lib` 1321/0；
五组回归钉 + 两条 `--ignored` 门禁全绿。

### 9.12 全量跑测试时发现的 **pre-existing** L13 缺陷（未修，记录）

`cargo test --features l13a` 全量通过，除 **2 条既有失败**（与本轮改动无关，已用
`git stash` 单独验证：改动前的 HEAD 同样失败）：

- `tests/namespace_tests.rs::cross_file_inherent_method_dispatches`
- `tests/namespace_tests.rs::closing_and_reopening_inherent_provider_keeps_dispatch`

两者都 panic 在 `src/L13_namespace/mod.rs:3241`（`lookup_meta`）：
`index out of bounds: the len is 2869 but the index is 2874`。

**机制判断**：meta 表被截断（`src/L13_namespace/elaboration.rs:771` / `:3526` 的
`self.meta.truncate(meta_before)`），而 decl 表里的值仍持有被截断区间里的
`MetaVar`——测试流程是先处理 `a.typort`、再处理 `b.typort`（LSP 的 change 序列），
`b` 的装载 force 到 `a` 时期留下、已失效的 meta 索引 ⇒ 越界 panic。

**影响**：LSP 是常驻进程，panic 等于杀掉服务（AGENTS.md 明令禁止）。这是**参考实现**
(L13) 自身的缺陷，不在本轮 L13a 的范围内，但必须在下一轮修。

**修法方向**：

1. 回滚单位改成**每个 decl**，且只回滚失败的 decl（就是 L13a `elab_decls` 的
   continue-on-failure 纪律）——成功 decl 的值可能引用本次新建的 meta，不能截；
2. 或者 meta 回滚**不低于任何已存值引用的最高 meta 索引**（给 decl 表条目登记水位，
   或对值做一次「无游离 meta」检查后再截）；
3. `lookup_meta` 的越界只能算症状：把它变成誠實的内部错误（不是 panic）是兜底，
   真正的修法是 1 或 2。
## 10 性能（2026-12-10）：prelude 装载 37.9s → 6.6s

完整分析见 [`PERF.md`](PERF.md)。要点：

- **根因**：`trait_wrap` 把接收者的 `Raw` 重新塞进合成项再精化一次；接收者自身又是
  上一次派发的结果 ⇒ `+`/投影长链 **2^depth 爆炸**（修复前 200 项 `+` 链分钟级）。
- **修复**：合成项只产生「派发 shim」（不含接收者应用），精化后经 `insert` 补齐隐式
  参数，再把**已精化的接收者项** `Tm::App` 上去（语义与旧路径一致）。
- **效果**（debug，0 失败不变）：全量 prelude **37.9s → 6.55s**；`+` 链 50 项
  分钟级 → **93ms**，200 项 → **756ms**。修复前 release 35.7s（与 debug 几乎相同，
  说明是算法而非常数因子问题）。
- **工具**：`prof::guard` 包含式计时（`WRAP_*` / `MATCH_*`）+ `L13A_PROF_FILES` /
  `L13A_PROF_DECLS` 逐文件/逐 decl 报告，默认全关零成本。
- **回归钉**：`tests/l13a_dispatch_perf.rs`（300 项 `+` 链 / 200 项投影链,30s 预算）。
- **剩余热点**（6.55s 内）：hdl-verilog 3.41s、hdl-stream 0.58s、hdl-ops 0.47s、
  hdl-utils 0.43s、hdl-check 0.37s、show 0.33s、core 段 0.18s；`exprVL` 与
  `exprVL_proc` 两处近重复 decl 各精化一遍（prelude 可清理项）。
## 12 2026-12-10 续：prelude 宏表 + Flex 接收者派发（examples 推进）

两条独立修复（都在 `src/L13a_hybrid`）：

1. **prelude 宏表接入用户源**：`calc`（`calc.typort`）等表面语法是 prelude 的
   `#[macro_export] macro_rules!`；此前用户源用空宏表解析，`calc { … }` 报一串
   parse error。现在 `check_with_prelude` 先装载 prelude 拿宏表、再
   `parse_bridged_with(&macros)` 解析用户源。示例 `parse_errors` 20/6/2/8 → **0**。
2. **未解 meta 接收者放行**（`trait_wrap` 的 `typ_ok`）：`cong(x => x + b, e1)` 里 lambda
   的 binder 类型还是 fresh meta，`x + b` 的接收者是 `Flex`，旧门槛直接拒绝 ⇒
   `cannot project field +`（`theorem_proving` 的 `add_cong`）。放行后与 L13 的
   `can_satisfy` 探针同一条路径：`examples/theorem_proving.typort`（40 decls, 8 处 `calc`）
   **Ok**。

新钉：`flex_receiver_dispatch_works`（core）、`theorem_proving_example_checks`（全量 prelude,
`#[ignore]`）、`prelude_calc_macro_reaches_user_source` / `prelude_calc_macro_still_checks_steps`。

已知限制（与 L13 共享，已记录）：两版都不在 def 末尾检查「trait 元变量是否未解」，
`let f = x => x + 5; 0` 这类 meta 永不被钉的程序会被接受；`(x => x + 5) Boolean::true`
则两版都拒绝。

余下：`examples/adder_proof.typort` 的 `vec_adder_correct` —— 依赖 match 的 arm 期望类型在
模式精化下的替换/归一，与 L12 pattern refinement 同族。

### 12.1 续：元组模式精化形参（2026-12-10，`project` + `walk_con`）

1. `pattern_match::walk_con` 下钻构造子字段改传**真实分量**（`project(head, 字段名)`），
   而不是占位 fresh rigid —— 否则 `match (a, b) { case (nil, nil) => … }` 只精化占位符，
   `a`/`b` 不归约（`vec_adder_correct`/`to_nat_snoc` 基例）。
2. `mod.rs::project` 对 `Val::SumCase` 不再因 `typ` 不是裸 `Sum`（σ 包裹后是
   `VSub(Sum, σ)`）而放弃——索引查不到继续查 `datas`，否则**第二字段**投影恒失败。

效果：`to_nat_snoc` 通过；`theorem_proving` 保持 Ok；20 行最小复现 Ok（钉：
`tuple_pattern_refines_parameters`）；示例 2/5 Ok；`adder_proof` 失败点推进到
`vec_adder_correct` 的 `(false,false,false)` 分支 `calc` 步（`carry_s`/`_l` 卡住 match 归一）。

### 12.2 续：构造子身份穿 σ 读（2026-12-10，`eval_aux_arm`）

继续切 `vec_adder_correct` 的 `(false,false,false)` 分支（最小复现 11 decl）后挖到第 4 个缺陷：
`frcs` 对 `Val::SumCase` 的 `typ` 槽按纪律包裹（索引参数会引用已解层级），于是 `typ` 可以
是 `VSub(Sum, σ)`；`pattern_match::eval_aux_arm` 却裸看 `typ.as_ref()` 取构造子名单 ⇒ 取不到
⇒ 臂「不命中」⇒ **scrutinee 已是构造子值、match 却静默卡住**（不报错、无降级标记）。
σ 精化后的 `abit`/`bbit` 正是 `VSub(SumCase false, σ)`，`abit & bbit` 的 ι-归约死在这里。

修复：读名单前把 `typ` 归一到 WHNF。名单本身 σ-不变（`frcs` 对 `Sum` 只包裹索引参数、
共享名单 `Rc`），故不是放宽判定。钉：
`pattern_match.rs` 内联单测 `eval_aux_reads_ctor_identity_through_wrapped_type`
（正构造 `SumCase{typ: VSub(Sum, 非空σ)}`；去掉修复即红）。源码层写不出更小的见证——
触发形态只能由多层嵌套 match 的元组精化间接产生。

修完后该分支的失败**换了一层**：两侧规范形逐字相同（`--full` 左右 2361/407 字符逐字节一致）
却报 `Undecided` —— 两侧卡住 match 的 `env` 因 σ 包裹层数不同而不等（槽值 force 后相同），
结构快路径 miss；canonical readback 也 miss，因为两侧 `Val::Match` 的**存储分支体**处于不同
的「全局函数展开态」（一侧 `pow2 _l`，另一侧已展开一层），该漂移由 `quote`（scrutinee 走
真实表 / 分支体走简化表）→ `eval` 往返烘焙进值（「期望类型重锚」即一次这样的往返）。慢路径
本可收敛，但每对 Match×Match 烧 1 次 `MATCH_CMP_BUDGET`(64) ⇒ 240+ 次后 Undecided；抬预算
只是换成 unify fuel 耗尽。方向：让 quote→eval 往返幂等（scrutinee 也走简化表 + 审计所有把
eval 结果回写成值的地方）。

（附注：`docs/prelude-round-4-2026-10-10.md`、`docs/hdl-stream-fsm-design.md` 里把
SwitchKey 记为占位 enum 的段落描述的是删除前的状态，保留作历史记录。）

- `hdl-ops` 70：首败 `hdl-ops #1 <impl>: can't unify UInt[[width]] == UInt[[width]]`
  （两侧渲染相同却不等，其后级联）。
- `hdl-stream` 34、`hdl-signals` 10、`hdl-verilog-compat` 9、`hdl-utils` 8、`hdl-macros` 7、
  `hdl-types` 6（`Data[[Bool]] == (<>: …) → Data[[Bool]]` + `redefine "Into"[…]` 实例名撞车）、
  `hdl-misc-io` 4、`hdl-check` 3、`hdl-check-graph` 2、`show` 1 等。
- **装载耗时 24s**（此前 HDL 段大量 decl 失败直接跳过；现在真正精化）。属性能债，
  与 L13 参考版差距需单独度量。
**仍余（§9.3 之后）**：

- **装载钩子缺失**（与 L13 的 loader 对照）：`register_nat_builtins`（`nat_to_dec` /
  `width_range` / `nat_is_ground` + word-size nat prims）、`register_vconn_builtin`、
  **跨文件宏累积**（`parse_bridged` 永远传空宏表、丢弃 `_exports`）、构造子短名别名、
  `HdlLoopIdx` 复位、per-file `force_memo_clear`。`nat_to_dec` 缺失一项就解释了
  `show` 35、`hdl-verilog` 76 的多数与 `hdl-core #40` 的级联。
- **HDL 类型簇**：`can't unify Type 0 == WhenStack`（`initWhenStack` / `whenBegin` /
  `addWhenContext`）、`match 的对象必须是和类型（enum）`（`whenEnd` / `registryContains` /
  `bbGenKeyIn`）、`cannot project field num/data`（`createSignalExpr` / `mkInstanceIfParent`）。
- `elab_decls` 的失败回滚仍不含 trait 表（`class_instances` / `trait_definition`），
  一个失败 decl 会毒化后续 decl——修 HDL 前应先补。

## 10. 2026-12-09 续：L13 参考版 quote 的 pending 实参（HEAD 唯一红测试已清）

- `src/L13_namespace/mod.rs` 的 quote `Val::Match` 臂把 pending 按应用序 fold 成
  `Tm::App` 链（删除 `debug_assert!(pending.is_empty())`）；测试 `tests/l13_quote_pending.rs`。
- `cargo test --lib`：1279/1 → **1280/0**；`cargo test --features l13a --lib`：1320/1 → **1321/0**。
- **遗留**：L13 的 `unification.rs` 的 rename 臂同样不读 pending（编译器 `unused variable:
  pending` 警告即证），会让必然成立的 `Eq ((pick y) 1) ((pick y) 1)` 报 can't unify；
  rename 修好后应补 `Eq ((pick y) 1) ((pick y) 2)` 必须报错的健全性钉。

各队实验驱动（55 例差分矩阵 / 17 格消融 / L13 对照 / 反例搜寻 / 验收闸门）归档在
`docs/wip/l13a-msd-team/code/`：复跑时把对应 `.rs` 放回 `tests/` 即可（它们用
`include_str!("../src/...")` 相对路径，且部分假设基于修复前的默认值）。