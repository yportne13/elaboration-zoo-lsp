# L13a 终止性检查设计（2026-12-18）

## 0. 摘要

- 新增 `src/L13a_hybrid/termination.rs`：对每个 `Decl::Def` 的自调用做**健全的**大小变化终止（size-change termination，SCT）证明。挂载点在 `elaboration.rs` Def 臂：`check` 成功后、`solve_multi_trait` / 求值缓存 / def-replay 之前。
- 判据不是 L13 的 Level A「至少一个实参是模式变量」：它给出实参相对形参的严格/非严格大小关系矩阵，对矩阵做 SCT 传递闭包；同时用模式节点/构造子重建的锚点把 `let` 别名、嵌套模式、构造子包裹（包括跨构造子按字段重建）纳入大小分析。
- 不健全的反例被拒：`bad (succ k)` 重建出来只等于被匹配的 `n`（不严格更小）；`gcd` 形状的 swap+sub 被拒（合成度量无严格递减证明）。ping-pong `weird b k` 被接受，因为两步组合使原两个参数都严格下降——由 SCT 定理保证，不是启发式放行。
- 无法用结构 SCT 证明的少量 prelude/示例定义，用**声明级注释指令** `//#[trusted]` 显式标注（理由写在同一行注释里）。L13a 预处理把行首 `//#[trusted]` 等长替换成 `#[trusted]` 属性（字节偏移不变，LSP span 不漂移）；L13 参考版只看普通注释。仅 `decl.trusted == true` 或合成的 trait 字典记录 def 跳过检查。
- 新增 15 条 `termination_tests`；全量 `cargo test --features l13a --lib`：`1535 passed / 0 failed / 19 ignored`。
- 性能与回归见 §6：release `l13a` A/B 交错（同工作树，改前/改后二进制）与 stdout SHA-256 对比。

## 1. 背景：为什么不能照抄 Level A

L13 的 Level A 在任何自调用至少有一个「结构位置模式变量」实参时放行（`src/L13_namespace/elaboration.rs:112` 起），并配 12 项引擎侧 allowlist。已知问题：

- 不健全：`def bad(n) = match n { case succ(k) => bad (succ k) }` 的实参 `succ k` 是构造子包裹的模式变量，Level A 接受，实际自旋；
- 不健全：`gcd(a,b)` 的 `gcd(b,a)` 交换也因两个都是参数模式变量之外的形状而拒，但 `weird b k` 的 ping-pong 又因「至少一个模式变量」放行；
- 名字 allowlist 是全局的：任何同名用户定义都被放行；
- `bad` 的接受还意味着构造规则不能靠特判补丁修——需要统一的度量与定理。

L13a 目标：默认对用户 def 给出**可信**证明；证明不了的诚实拒绝；确需信任的库/算法在声明处写明。

## 2. 抽象域：模式节点与父链

定义值的大小 `|v|` 为构造子节点计数：`C(f1..fk)` 计 `1 + Σ|fi|`，叶子/函数/类型原子不参与具体计数（未知）。

检查器在单个 def 内维护 append-only 的 `Node` 表（`NodeId` = 下标）：

- **参数根节点** `0..n_params`：第 i 个形参节点对自身参数偏移 0（`|param_i| + 0 ≤ |param_i|`），对其他参数未知；
- **父边** `parent: Option<(NodeId, cost)>` 表示 `|node| ≤ |parent| - cost`：
  - `cost = 1`：构造子字段（`|field| ≤ |ctor| - 1`）；
  - `cost = 0`：同一值重锚（例如模式根节点与 scrutinee 相等）；
  - 任意 `dist`：scrutinee 已带偏移时的重锚。
- **形状** `shape: Option<Vec<NodeId>>`：若节点被 `Con` 模式解构，按构造子字段顺序登记子节点（`Some(vec![])` = 已确认零字段构造子；`None` = 形状未知）。

抽象值 `Prov { anchor: Option<(NodeId, u32)> }`：`anchor = Some((n,d))` 表示 `|term| ≤ |node_n| - d`；`None` 即计算值/投影/元变量等未知。`deficit(prov, target) = Some(δ)` 沿 `parent` 链走到 `target` 求和；整条链是纯函数、节点只指向更早创建的 id，无环。

### 2.1 实参到形参的关系矩阵

每个自调用 `f a1..an` 记录 n×n 矩阵 `M[r][c]`：

- `deficit(a_r, param_c) = Some(0)` ⇒ `≤`（`REL_LE`）；
- `deficit(a_r, param_c) = Some(d>0)` ⇒ `<`（`REL_LT`）；
- 未知 ⇒ 缺失（`REL_NONE`，不假设任何非增关系）。

自调用必须饱和（至少提供全部 n 个参数；裸自引用/部分应用一律拒绝）。`n=0` 且有自调用直接拒绝。

### 2.2 项抽象（`walk_inner`）

- `Var(ix)`：从环境取该 de Bruijn 层的 `Prov`；
- `Lam`：前 `n_params` 层绑定参数根节点（`def` 的 λ 链，含隐式；无参 `def f: A -> B = x => ...` 时 `leading_lam_arity` 数前导显式 λ，镜像 L13 R4 口径）；其后的 λ 绑定未知；
- `Let(x, ty, val, body)`：`val` 的 `Prov` 绑定进 `body` 的环境（`let` 别名保留锚点；计算值未知）；
- `Match(scrut, cases)`：先以 `want_shape=true` 走查 scrutinee，得到 `Prov` + 可选 `CtorShape`（直接构造子实参的 `Prov` 树）；每条臂独立构造模式绑定，臂体走查后截断环境与节点表，兄弟臂不污染（`nodes` 用 base 水位截断）。
- **模式绑定**：`PatternDetail::Con(_, subs)` 创建模式根节点（`parent = scrutinee.anchor`），按 `PatternDetail::bind_count` 的 pre-order 建立子节点并压槽；`PatternDetail::Any/Bind` 直接沿用 scrutinee `Prov`。槽顺序与 `pattern_match::Compiler::walk_con` / 运行时 prepend 一致。
  - 若 scrutinee 是饱和构造子应用（`match (a,b) { case (cons(..), cons(..)) => ... }`），直接字段子节点**锚回构造子实参的 `Prov`**（如 `arest`/`brest` 仍下落到参数 `a`/`b`）；实参无锚点时退回父边 `parent - 1`。这是 `examples/adder_proof` 的 `vec_adder_correct`（先 match tuple 再嵌套 match cons）能通过的关键。
- **构造子应用/`SumCase`**：取应用末尾 `arity` 个实参（前面是枚举隐式参数）为字段；搜索所有形状相同（字段数相等）的节点 N，若每个字段实参 `deficit(arg_i, child_i)` 已有值，则重建出 `anchor = (N, Σδ_i)`。因为 `|C(a)| = 1 + Σ|a_i| ≤ 1 + Σ(|child_i| - δ_i) = |N| - Σδ_i`，这是大小上界；不要求重建的构造子与 N 同名（字段数/字段支配足够）。若没有可重建节点，不发明锚点（保守未知）。
  - 这使 `case ofNat(succ a) => f (ofNat a)` 中 `ofNat a` 严格小于 `x`（`a` 是 `succ` 字段的子，重建 `ofNat` 得到总严格量 1），而 `bad (succ k)` 只重建出 `succ k ≤ 被匹配的 n`（非严格），随后 SCT 拒绝。
- `Obj`（字段投影）：本轮**不给锚点**（同一 `Tm::Obj` 既可能是 struct 数据字段也可能是类型索引投影，不能无条件当严格子项）；见 §7。
- `Meta`/`Prim`/`U`/`Literal*`：未知；`AppPruning(h,_)` 走查 `h` 后未知；`Pi` 的 codomain、`Sum` 参数的 `value/type` 按同层/绑定规则走查以防遗漏自调用。

## 3. SCT 闭包与健全性

记调用矩阵集合为 S。对单 def 的直接自递归，任意无限调用序列对应无限矩阵序列 `M1 M2 ...`；矩阵组合 `compose(left,right)` 按关系传递（任一环节 `<` 即 `<`，否则 `≤`；缺失即缺失）。

枚举 S 的组合闭包（上限 `MAX_MATRICES = 4096`，超出按无法证明拒绝）：每弹出一个唯一矩阵 M，若 `M∘M == M`（幂等），要求存在 k 使 `M[k][k] == <`，否则拒绝。

由 Lee–Jones–Ben-Amram 的 size-change termination 定理：若闭包中某幂等矩阵没有严格对角线，则存在无限调用序列不使任何参数无限严格下降；反之若每个幂等矩阵都有严格对角线，则任何无限序列都会使某个自然数度量下降无穷次，矛盾。因此接受蕴含终止（对所定义的 `|·|` 度量）。

诚实分档：目前拒绝文案统一为 `cannot prove termination of recursive call to 'f'`（与 L13 既有口径一致）；组合矩阵上限耗尽也按此拒绝，不伪装成证明。

## 4. 显式信任指令 `//#[trusted]`

实现：

- `preprocess`（L13a）：行首（仅空白前缀）`//#[trusted]` 的 `//` 替换为两个空格，后 10 字节 `#[trusted]` 原样保留，其余注释按等字节空白剥离——总字节数与 span 偏移完全不变；字符串里的同形文本不改写。
- `parser::p_trusted_attr`：`p_def` 可选消费 `# [ trusted ]` + 换行，置 `Decl::Def.trusted = true`；顶层、impl 方法、class 方法都经 `p_def`，都可标注。
- `elaboration.rs` Def 臂：`trusted` 为真直接跳过检查；`Decl::Def` 的所有合成点也显式填 `trusted`（默认 false）。
- 合成 trait 字典记录 def（`ImplDecl` 里 `Describable[...]` 形态）设 `trusted: true`：其体是一个记录构造 + 方法 λ，方法通过中性 `Decl(self)` 字典值回指自身；字典构造自身不是递归函数调用。见 §7 边界。

被标注的定义（理由同源码注释）：

| 位置 | 定义 | 理由 |
|---|---|---|
| `prelude/core/nat.typort` | `nat_div`, `nat_rem` | 对 `nat_sub` 计算值递归；x 每步减 y≥1（数学良基）；装载后被 word-size primop 覆盖 |
| `prelude/data/nonempty.typort` | `NonEmpty.last`, `NonEmpty.reverse` | 通过 `this.tail` 字段投影/重建递归（`Obj` 无锚点；实际 tail 逐步缩短） |
| `prelude/hdl/hdl-core.typort` | `log2Up` | `div2Up(tail+2)` 折半递减；保持原展开形态（参与类型等式，包 helper 会破坏 `adder_tree` 类型比较） |
| `prelude/hdl/hdl-check-graph.typort` | `combReach` | 有限图 worklist flood fill：每条边目的至多入队一次 |
| `prelude/hdl/hdl-utils.typort` | `metaDiv`, `catBits`, `orFrom`, `countOnesExprAt` | 重复减法/折半/位扫描；`catBits`/`orFrom` 仅在合法 idx < w 调用域内终止 |
| `prelude/hdl/hdl-macros.typort` | `bbParamsDeclStr`, `bbInstItemsStr` | 对 `list_reverse gs` 模式递归（保长） |
| `prelude/hdl/hdl-verilog.typort` | `designVisit` | 模块图 worklist：seen 单调增长，每个模块至多展开一次 |
| `prelude/show.typort` | `int_add`, `int_mul` | Int 符号构造子换相（negSucc/ofNat）后再 Nat 结构递归 |
| `examples/typeclass_complex.typort` | `gcd` | 欧几里得算法：交换后相减，和良基递减 |
| `examples/hdl/13-adder-tree.typort` | `adder_tree` | 每次经 `adder_tree_step` 长度减半（`div2Up len < len+1`），类型级 log2Up 证明约定 |

这些定义的存在使 L13a 能不加修改（语义零变化）装载全量 35 文件 prelude 并跑通 32 例矩阵；除这些显式行外用户定义一律走检查。

## 5. 测试与回归

- 新增 `src/L13a_hybrid/termination_tests.rs`（15 条）：拒绝直接自调用/零参循环证明/计算值实参/let 计算值/swap+sub/构造子增长；接受结构递归/嵌套 match/ping-pong SCT/构造子重建/let 别名/元组 scrutinee 解构/inherent 方法自递归；`//#[trusted]` 生效与预处理等长/字符串不变。
- 全量 `cargo test --features l13a --lib`：**1535 passed / 0 failed / 19 ignored**（含 `L13_namespace` 共享 prelude 用例）。
- 全量示例矩阵：`cargo test --features l13a --lib probe_all_examples_full_prelude -- --ignored --nocapture`：**32/32 passed**（27.77s；含 `13-adder-tree`、`typeclass_complex`、`adder_proof`）。
- 孪生编译：`cargo check --features l12-twin --lib` 通过（`bump_spine_iter/machine.rs` 的 `Decl::Def` 模式/构造点已补 `trusted` 字段；孪生无终止检查，合成字典记录置 `trusted: true` 与参考版同口径）。
- 既有 `example_13_adder_tree`（L13）、`adder_proof_example_full_prelude`（L13a）在 prelude 源码零语义改动 + 显式信任指令下通过；`vec_adder_correct` 由第 2.2 节 tuple-scrutinee 锚点修复。

## 6. 性能（release，A/B）

口径：`C:\ezl-target` release（LTO、codegen-units=1）`cargo build --release --features l13a --bin l13a`；改前二进制 `l13a_before.exe` 取自改前 HEAD `c67d9ea3`，改后 `l13a_after.exe` 为本轮工作树构建；同一台机器、同一批负载、A/B 交错（每轮交换先后）5 轮取 min-of-5（prelude-only 加测 8 轮）；每进程独立计时与 5ms 轮询 WorkingSet 峰值；全部 9 个负载改前/改后 stdout SHA-256 逐字节一致、exit 0。

| 负载（`l13a check <file> --full-prelude`） | 改前 (s) | 改后 (s) | Δ | 峰值 WS 改前→改后 (MB) |
|---|---:|---:|---:|---|
| 空文件（仅全量 prelude 装载） | 0.491 | 0.496 | +5 ms | 151.2 → 151.2 |
| `examples/hdl/01-basics.typort` | 0.535 | 0.531 | −4 ms | 153.8 → 153.3 |
| `examples/hdl/13-adder-tree.typort` | 0.545 | 0.573 | +28 ms | 157.2 → 157.1 |
| `examples/hdl/18-utils.typort` | 0.973 | 0.975 | +2 ms | 162.6 → 162.6 |
| `examples/hdl/20-misc.typort` | 0.822 | 0.826 | +4 ms | 164.2 → 164.6 |
| `examples/hdl/28-hdl-completion.typort` | 0.541 | 0.535 | −6 ms | 152.8 → 152.8 |
| `examples/theorem_proving.typort` | 0.540 | 0.525 | −15 ms | 156.5 → 156.5 |
| `examples/adder_proof.typort` | 0.783 | 0.789 | +6 ms | 204.7 → 204.9 |
| `examples/typeclass_complex.typort` | 0.508 | 0.491 | −17 ms | 151.9 → 151.8 |

单看 prelude 装载（空源文件，8 轮交错 min）：`--full-prelude` **0.496 → 0.502 s**（峰值 151.2 → 151.2 MB），`--prelude`（core 15 文件）**0.060 → 0.059 s**（16.5 → 16.4 MB）。把“终止检查开启”的归因放在一起看：全量 prelude 装载 +6 ms、端到端差值 −17..+28 ms，全部在本机 0.5–1.0 s 负载的轮间波动内，无可见回归；非递归 def 走 `tm_refs_decl` 轻量引用快路径零节点分配，是开销几乎不可测的主要原因。每项均保留原始值而非只报有利差。

备注：首轮 A/B 脚本查 stdout SHA 时有文件句柄未关的竞态（`Get-FileHash` 报文件占用，哈希为空导致 `hash_equal=NO`），已修脚本等待 `WaitForExit` 后重跑；上表是重跑结果（全部 `hash_equal=yes`），首轮时间表不采用。

## 7. 已知边界（诚实清单）

- **`Tm::Obj` 投影无锚点**：未区分 struct 数据字段投影与 Sum 类型索引投影（同一 `Tm::Obj` 表示两种），因此 `this.field` 不当作严格子项；`NonEmpty.last/reverse` 走显式信任。后续若要严格检查它们，需要在精化时给 `Tm::Obj` 增加种类信息（或把投影锚定到类型已知的 struct 字段）。
- **trait 字典方法递归未单独检查**：`impl Trait for T { def m = ... self/m 递归 ... }` 的方法体作为合成字典记录结构里的 λ 存在；合成字典 def 标 trusted（字典构造本身无递归，方法通过中性字典值回指），其方法自递归不在本检查器范围（L13 Level A 同样不判 Obj/字典派发）。inherent impl 方法登记为限定 def（`Type.method`）并**正常检查**（有回归 `accepts_inherent_method_self_recursion`）。
- **元变量占位**：构造子应用中的隐式索引实参若仍是未解/已解但未替换的 `Meta`，其 `Prov` 未知，相关构造子重建保守失败（拒绝好程序，不放坏程序）。
- **预算**：SCT 矩阵闭包上限 4096；超出拒绝。`tm_refs_decl` 快速路径对深度 >64 的子项保守认为含自引用，会退回完整走查（只影响耗时，不影响判定）。
- **递归实现栈**：`walk_inner` 对项深递归（与 L13a 其它结构走查一致），极深合法项（> 线程栈）可能栈溢出；本轮未改为显式栈。
- `//#[trusted]` 是显式逃生口：标错即接受非终止定义，责任在使用者；用户定义默认无任何名字豁免。

## 8. 复现命令

```powershell
$env:CARGO_TARGET_DIR='C:\ezl-target'
cargo test --features l13a --lib
cargo test --features l13a --lib L13a_hybrid::termination_tests
cargo test --features l13a --lib probe_all_examples_full_prelude -- --ignored --nocapture
cargo check --features l12-twin --lib
cargo build --release --features l13a --bin l13a
```
