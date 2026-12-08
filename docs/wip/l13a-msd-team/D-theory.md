# D 队 · 组合律的健全性、终止性与反例搜索

日期：2026-12-08（mtime 口径）。对象：`Match(Match(u,cin),cout) ≡ Match(u,compose(cin,cout))`
在 L13a（`src/L13a_hybrid`）中的两处实现——`force` 的 Match 臂与 `unify` 的 Match×Match 臂。

复跑（一条命令，全部数字来自它）：

```
cargo test --features l13a --test team_d_theory -- --nocapture --test-threads=1
```

---

## 0. 结论先行

| 结论 | 强度 |
|---|---|
| **L13a 存在可执行的不健全**：引擎接受一个**闭合**的假定理 `Eq (succ zero) (succ (succ zero))` | 已复现（HEAD=Ok） |
| 直接原因是 **unify 侧** 组合重写丢掉了**外层 pending**，随后结构快路径只比较**内层** pending | 代码 + 追踪 + 消融三方一致 |
| **只删 force 侧（R1）不能恢复健全性**（pending 反例仍 Ok） | 已复现 |
| force 侧组合重写对 prelude 的贡献是**负的**：关掉它 prelude 由 38 败降到 35 败、nat 全绿 | 已复现（独立于 lead） |
| L07 里有**同一份**重写，默认关闭，理由正是层级错位（`unbound de Bruijn index`）；L13a 把 L07 后来补的三处收紧全丢了 | 代码对照 |
| readback/quote 路径**不是**缺的那块：`READBACK_GATE=always` 与 HEAD 同判；且 `rb_always+NO_COMPOSE` 能正确拒绝 pending 反例 | 已复现 |
| 组合**每步嵌套深度严格减一**，是无环的；但它**不是**严格结合的项函数（只在「模一步组合」下结合）⇒ 不动点依赖于 C1/C2 先被检查 | 推导（§4） |

---

## 1. 两处实现的准确坐标与守卫现状（只读，未改动 src）

设被重写的值（两侧同构）：

```
V = Match( S , env , cases , pending )     —— 外层
S = Match( u , e2  , ics   , ip    )     —— 外层 scrutinee 强制后
重写：V → Match( u , e2 , compose(ics, cases) , ??? )
```

| | force 侧（mod.rs 的 Match 臂，臂体再次卡住的分支） | unify 侧（unification.rs 的 Match×Match 臂） |
|---|---|---|
| 触发条件 | 外层**已选中构造子分支**，臂体值又是 `Match(Match(...)…)` | `a_inner || b_inner`（L07 是 `a_inner != b_inner`） |
| 环境守卫 | **无** | `env1.len() == env2.len()`（**跨两侧**的 env，不是「内层 vs 外层」） |
| 新 pending | `ip ++ pending_in`（把**内层** pending 拼进新 match，且排在前面） | `p1i`（只用**内层** pending；**外层 `pending1` 被丢弃**） |
| 快路径 | 无（重入 force） | 组合后结构相等即 `return Ok(())`，只比 `pa.len()==pb.len()`（**内层** pending 的**长度**） |
| 默认状态 | 开（`L13A_FORCE_COMPOSE=off` 可关） | 开（`L13A_NO_COMPOSE=1` 可关） |

L07 的对照（`src/L07_sum_type/mod.rs` 的 `L07_COMPOSE` 块、`unification.rs` 的同名块）：

- **默认关闭**，注释写明「本轮实测该重写仍有层级错位（unbound de Bruijn index）」；
- force 侧有 `env.len() != env2.len() ⇒ 不组合` 的**长度**守卫；
- unify 侧在 2026-12-05 补了 `inner_env_ok`（内层捕获 env 与外层**等长**才组合）与 `a_inner != b_inner`；
- L13a 的版本**三处收紧一个都没有**，并且为了命中 `mul_succ_left` 把条件放宽成 `a_inner || b_inner`。

⇒ 「只删 L13a 这一处」的问题（lead 问）：**force 侧删掉后，force 立即回到纯 ι 归约（不变式成立）；但组合律的不变式整体仍不成立**，因为 unify 侧仍在不检查 pending 的情况下重写，且已实测能判假命题（§3）。L07 的同款代码是 opt-in，默认构建不受影响；若有人打开 `L07_COMPOSE=1`，它的长度守卫与 `a_inner != b_inner` 也命中不到 `mul_succ_left` 形态（该形态两侧同为「卡在卡住值上」）。

---

## 2. `Match(Match(u,cin),cout) ≡ Match(u,compose(cin,cout))` 的成立条件

记 `⟦·⟧` 为值语义。原始值语义是两步：

```
⟦V⟧        = ( match (⟦S⟧) with cases ) pending
⟦S⟧        = ( match u   with ics   ) ip
⟦V⟧ 的展开 = ( match ( (match u with ics) ip ) with cases ) pending
```

组合后的候选值 `Match(u, e2, compose(ics,cases), q)` 的语义是

```
( match u with [p1 => match b1 with cases] ) q
```

两者相等需要且**只需要**下面五条（C5 只对下游消费者需要）。

### C0 形状：外层 scrutinee 恰是内层 match 值
即 `S = Match(u,e2,ics,ip)` 而不是「被别的构造子包住的 match」、「frcs 后的 VSub 包装」或「部分应用」。
现行实现用 `force(s)` 得到 Match 才组合，这一点**基本满足**，但 `VSub` 包装会让 `e2` 变成替换后的环境（见 C1 的注）。

### C1 捕获环境恒等：`e2 ≡ env`（**逐项内容相等**，不只是长度）
`compose` 把 `cases` 的分支体搬到 `e2 + p1` 下求值；它之所以能用 `shift_tm(b2, |p1|, p2.bind_count())`
（把 `b2` 的 env 引用上移 `|p1|` 位）作为**唯一**的重定位手段，前提是：

> `b2` 里「指向 `env` 的第 j 个槽」在经过移位后，指的是 `e2` 的第 j 个槽。因此必须 **env 与 e2 是同一个值序列**。

- 长度相等**既非充分也非必要**：两个长度相同但内容不同的 env 会让 `b2` 读到**别的值**（静默错误值，而不是崩溃）；
- 现行 `unify` 侧只查 `env1.len()==env2.len()`（比较的是**两侧外层** env，与「内层 vs 外层」无关）；`force` 侧**完全不查**；
- L07 的注释「**内容**可以不同」是错的：`frcs` 把 env 包成 `VSub` 后长度不变但**求值结果不同**；L07 自己记录的 `unbound de Bruijn index` 就是这条限制的反证。
- 这条是「长度相同 ≠ 内容相同」的正式版本：**C1 是内容级的恒等，现行守卫连长度级都不是。**

### C2 pending：内层 pending `ip` 必须为空
原式先对 `S` 应用 `ip` **再**做外层 case 分析；组合式先选分支、再应用 `q`。若 `ip ≠ []`，两者交换了「应用」与「分支选择」的顺序，语义不同。
- 存在 `ip ≠ []` 的唯一来源是「对卡住 match 再应用实参」（`(match x {…}) arg`，即 `v_app` 往 pending 里追加）。
- 可行修法只有两种：拒绝组合（`ip≠[]` 不重写），或把 `ip` 在项层 splice 进 `b1`（本仓已明确放弃 splice，见 known-diff #19 的结论）。
- **现行实现两处都没拒绝**：`force` 把 `ip ++ pending_in` 拼成新 pending（`ip` 的位置错），`unify` 干脆丢弃外层 `pending`（实测可判假命题，§3）。

### C3 模式槽位：`bind_count` 必须等于运行时的实际绑定槽数
`shift_tm` 的量与 depth 都取自 `p1.bind_count()/p2.bind_count()`。而 `eval_aux_arm` 有一条**既有**的兜底：
「构造子名不属于该类型 ⇒ 当作变量模式，只绑 1 槽」。此时实际绑定槽数 = 1 ≠ `1+Σsubs`。
⇒ 只要类型参数化的 match 会走到这条兜底，`compose` 的移位量就是错的。这不是组合**特有**的缺陷（P0，先于组合存在），但组合把它复制到新的上下文里。

### C4 `shift_tm` 的正确性（逐构造子）
`shift_tm` 对 `Var(Ix)`、`Lam/Pi/Let`、`Match`（`depth + p.bind_count()`）、`Sum/SumCase` 的处理与 C3 的槽位模型一致，这一层**没有**新发现的错误（L07 `tests.rs` 有直接断言 `shift_tm` 的单元测试）。运动部件只有 C1/C2/C3 三个前提。

### C5 类型索引：对 ι-等式**不需要**；对下游消费者需要
在值层，「选哪个分支」由**值的构造子身份**决定，与类型无关 ⇒ 跨 enum、外层分支类型不可达都**不破坏** ι-等式（§3 实测也全是 Ok）。
但下面的消费者会读 `Tm::Match` 的结构并假定「分支模式属于 scrutinee 类型」：
- 覆盖检查 `cover_at`/`PosCover`：**项层**，组合是**值层**，两者不交互 ⇒ 不受影响（这是「外层分支在类型上不可达」不构成反例的原因）；
- `unify` 的结构快路径：会把「组合后同形」直接判等 ⇒ 与 C2 叠加就是 §3 的不健全；
- `Absurd/Undecided/Fuel` 分档：组合本身不改变分档，但**折叠次数**会改变谁先耗尽 fuel（§5 R2 的代价）。

**一句话**：组合律是可靠重写，**当且仅当** C0 ∧ C2（`ip=[]`）∧ C1（`e2 ≡ env`，内容级）∧ C3（槽位模型成立）。C5 对等式本身不需要，只对「用它判等的人」需要。

---

## 3. 反例搜索（原始输出见下方矩阵）

程序全部自包含（`check()` 无 prelude），只用 `Nat` + 自定义 `Eq`/`rfl`：

```
enum Nat { zero  succ(x: Nat) }
enum Eq[A](x: A, y: A) { refl(a: A) -> Eq a a }
def rfl[A][a: A]: Eq a a = refl a

def inner(m: Nat): Nat = match m { case zero => zero  case succ(j) => succ j }
def pick(m: Nat): Nat -> Nat =
    match (inner m) { case zero => k => k  case succ(i) => k => succ k }
```

### ★ 反例 1（**真不健全**）：外层 pending 被丢弃

| 程序 | HEAD | force_off | no_compose | fixpoint | eager | rb_always | rb+nocomp |
|---|---|---|---|---|---|---|---|
| `def t(m: Nat): Eq (pick m (succ zero)) (pick m (succ (succ zero))) = rfl` | **Ok** | **Ok** | Err | Err | Err | **Ok** | Err |
| 再加 `def bad(x: Nat): Eq (succ zero) (succ (succ zero)) = t zero`（**闭合**假定理） | **Ok** | **Ok** | Err | Err | Err | **Ok** | Err |
| 控制组 `Eq (succ zero) (succ (succ zero)) = rfl`（闭合，无假设） | Err | Err | Err | Err | Err | Err | Err |
| 控制组 `Eq (pick m X) (pick m X)`（两侧同 pending） | Ok | Ok | Ok | Ok | Ok | Ok | Ok |

判定：**真不健全**。理由：`pick m` 对中性 `m` 是卡住 match（`Match(Match(m,·),·)`），对它应用实参得到
`Match(Match(m,·),·, pending=[arg])`；两侧**只差 pending**。判为相等即证明 `succ zero ≡ succ (succ zero)`；
把 `m:=zero` 实例化后 `pick zero` 归约为 `λk.k`，类型退化成 `Eq (succ zero) (succ (succ zero))` ⇒ 闭合假定理。

机制（三方一致）：
1. 追踪：`L13A_DBG_MM=1` 下只有一行 `[mm#0] compose? on=true a_inner=true b_inner=true env_eq=true`，随后**没有** readback 行 ⇒ 走的是「组合后结构快路径 `return Ok(())`」；
2. 代码：重写值用 `p1i`（**内层** pending）重建，外层 `pending1/pending2` 直接消失；快路径的 pending 检查是 `pa.len()==pb.len()`，即**内层** pending 的**长度**；
3. 消融：关掉组合（`NO_COMPOSE`）后快路径的**原始**检查会逐项比 `pending`（`i==j && val_eq(a,b)`）⇒ 正确拒绝。

⇒ **R1（只删 force 侧）不解决它**（force_off / rb_always 仍 Ok）。

### 反例 2（跨 enum 构造子重名 `c`）：可构造，但**只是表示层**

```
enum E1 { c  d }
enum E2 { c  e }
```
判定：解析/精化**接受**（Ok）⇒「E1.c / E2.c 重名」在本仓语言面上是可构造的；但对嵌套 match 的比较仍正确（所有配置 Ok）。
**判定：仅表示层不同，不是不健全**。理由见 C5：选臂靠构造子身份。真正的类型敏感缺陷在 `eval_aux_arm` 的 `in_type` 兜底（C3/P0），那是先于组合的既有问题。

### 反例 3（外层分支在类型上不可达）：**不构成反例**
`z` 恒返回 `zero`，`w` 的 `succ` 臂是死臂；`Eq (w zero) zero` 在所有配置 Ok（真命题）。
死臂在 ι-语义里永不触发，且覆盖检查是项层的 ⇒ 不受组合影响。

### 反例 4（内层/外层 env **长度不同**）：构造出来但**不可观测**
`g` 的 succ 臂：`env_in` 长 2（head+j），臂体里 `inner j` 展开的卡住 match `e2` 长 1（只有 j）；所有配置 Ok。
诚实标注：这条程序里外层分支体只引用 `p2` 的槽，**没有**引用会错位的 `env_in` 槽，所以 C1 的违背在这里不可观测。
构造可观测版的配方（未跑到，见 U1）：让外层分支体引用外层模式变量（`case succ(j) => … j …`），并且让内层 match 的捕获 env 与它**长度相同而内容不同**（例如两个不同 arity 的 def 体 env 恰好等长）。

### 原始矩阵（`tests/team_d_theory.rs`，每格一个独立进程）

```
ctrl_ok_refl        head/force_off/no_compose/foff+nocomp/fixpoint/eager/rb_always/rb+nocomp => Ok  (8/8)
ctrl_false_ne       Err[... can't unify Eq[[Nat], Nat::zero, Nat::succ(Nat::zero)] ...]            (8/8)
ctrl_false_closed   Err[... succ(Nat::zero), Nat::succ(Nat::succ(Nat::zero)) ...]                  (8/8)
pending_lie         Ok Ok Err Err Err Err Ok Err
pending_lie_closed  Ok Ok Err Err Err Err Ok Err
pending_true        Ok (8/8)
cross_enum_dup      Ok (8/8)
cross_enum_nest     Ok (8/8)
dead_branch         Ok (8/8)
env_len_mismatch    Ok (8/8)
```

---

## 4. 终止性与合流性

**终止性（成立）**：定义 `μ(V)` =「scrutinee 位置上的卡住 match 左嵌套深度」，
`μ(Match(S,…)) = 1 + μ(S)`（`S` 不是 match 时 `μ=0`）。一次组合把 `1+μ(u)` 变成 `μ(u)` ⇒ **μ 严格减 1**。
`force` 的重入发生在**被组合出的新臂体**上，不会对同一个值重复触发 ⇒ 无环、无自旋。
`eager`（每次 force 入口都组合）同样每步 μ−1 ⇒ 仍终止（但它改变归一化顺序，见 §5 R3 的代价）。

**结合律（只在「模一步组合」下成立）**：
```
compose(compose(c1,c2), c3) = [p1 => Match( Match(b1, shift c2) , shift c3 )]
compose(c1, compose(c2,c3)) = [p1 => Match( b1 , [p2 => Match(shift b2, shift∘shift c3)] )]
```
左式与右式之间**恰好差一次组合**（把内层 `Match(b1, shift c2)` 再组合一层）。所以
`compose` 不是严格结合的项函数，而是「模重写关系」结合。

**不动点唯一性（有条件）**：在 C1∧C2 成立时，每一步都是恒等式 ⇒ 扁平范式（scrutinee 不是 match）唯一，步数 = μ，**不需要 fuel**。
反过来，**若 C1/C2 不成立**，不同结合顺序会产生**互不相等**的值 ⇒ 「折到不动点」得到的是**顺序相关的伪规范形**，只是把 bug 挪了个位置。
这就是 R2 必须先修 C1/C2、而不能只加「折到不动点」的原因。

---

## 5. 三个候选修法：不变式 + 为什么不再错 + 破坏面

### R1 移除 force 侧组合（保留 unify 侧）
- **不变式**：`force` 只做 ι-归约（选臂、应用 pending、展开 decl/prim），**永不重定位任何项**。于是 C1/C3 不再被 force 触达，force 侧不需要 env 检查。
- **为什么不再错**：force 的输出是「同 env 下的归约结果」，每一步可单独验证；不存在「把分支体搬进另一个 env」的动作。
- **实测收益**：prelude 38 败 → **35 败**，nat 45 条**全绿**（`mul_distrib_left/mul_assoc/pow_add` 全部 ok），首败前移到 `bool#6`（`redefine $trait_name$Boolean`），其余 34 条全是 trait/inherent-impl 类，**与 match 无关**。
- **破坏面 / 未被修掉的东西**：
  - **不修不健全**：`pending_lie` 仍 Ok（unify 侧的组合仍丢外层 pending）⇒ R1 只能作为**第一步**，必须配 unify 侧的 pending 保留；
  - `foff+nocomp` 与 `force_off` 在 prelude 上**完全同分（35 败）** ⇒ 一旦 force 侧关掉，unify 侧组合对 prelude **零贡献**；
  - 依赖它的既有绿色：`mul_succ_left`（nat#16）在 force_off 下仍是 ok（它靠的是 unify 侧 + `a_inner||b_inner` 那一层，不是 force 侧）；
  - fuel 曲线：force 少一次重入 ⇒ 更省；但 `unify_fuel` 的燃烧剖面会变（少了组合分支的那次 `burn`）。

### R2 比较前把两侧归一到组合不动点
- **不变式**：只对满足 C1（`e_i ≡ env_i`，内容级）且 C2（`ip=[]`）的匹配折叠；折叠后**保留外层 pending**（`Match(u_i, e_i, composed, pending_i)`）。⇒ 每一次折叠都是**恒等式**，折叠序列的终态是唯一的扁平范式。
- **为什么不再错**：任何两个「ι-等价但嵌套不同」的值，折叠到不动点后结构相同；而不同构的两个值不会被折叠成同一个（折叠是等式，不是近似）。C1/C2 是**前置检查**，不满足就不折 ⇒ 不产生错值。
- **破坏面 / 代价**：
  - 实测 `fixpoint` 单独打开是 **39 败**（比 HEAD 多 1）：新增 `nat#45 factorial_succ`。原因：多折一层会把某些「本可以走结构快路径」的形态推开 ⇒ 必须先做**结构快路径**再折叠（现实现的顺序就是先快路径，但折叠在内层递归里又会重新触发）；
  - fuel：折叠次数上界 = μ，每次仍烧一次 `burn_match_cmp_budget` ⇒ 最坏 μ×64；必须与 `test_deep_pattern_fuel_budget_regression` 的边界共存；
  - 覆盖检查的 `Absurd/Undecided/Fuel` 分档**不受影响**（值层折叠不改 `Tm`），但「Undecided 变多/变少」需要重钉。

### R3 构造即规范化（force 的 Match 臂统一组合 = `eager`）
- **不变式**：所有 `Val::Match` 在构造处即扁平（scrutinee 不是 match）⇒ 结构相等 ⟺ ι-等价（在 C1/C2 下）。
- **为什么（在理论上）不再错**：同一理由——每步是恒等式 ⇒ 规范形唯一。
- **破坏面（实测最差）**：`eager` **41 败**，回归 `nat#16 mul_succ_left`（正是那条临时重写当初要修的），并把 `nat#17/#18` 连带推坏。
  机制：扁平化把「延迟判等」的形态提前定死，另一侧还是未扁平形态时，双方停在**不同**的（互不相同的）规范形上。
  ⇒ 除非与 R2 的不动点 + C1/C2 检查一起上，R3 **不推荐**。

### 对既有依赖的总账
| 依赖 | R1 | R2 | R3 |
|---|---|---|---|
| `mul_succ_left`（nat#16） | ok（不依赖 force 侧） | ok（依赖 unify 侧 + 快路径顺序） | **回归** |
| Match×Match eta 臂（两侧同形自比较） | 不受影响 | 折叠后仍能走快路径（须保证先快路径） | 受影响（形态提前定死） |
| 覆盖检查 `Absurd/Undecided` | 不受影响（项层） | 不受影响，但分档计数需重钉 | 不受影响 |
| fuel 曲线 | 更省 | 最坏 μ×64，需边界回归 | 更费 |

---

## 6. 修法 × 不变式 × 风险 × 需要的新回归测试

| 修法 | 核心不变式 | 已实测收益 | 风险 | 需要的新回归测试 |
|---|---|---|---|---|
| **R1** 删 force 侧组合 | force 只做 ι；无跨 env 重定位 | prelude 38→35，nat 全绿 | **不修不健全**（pending 反例仍 Ok）；`mul_succ_left` 的绿色来源需重新归因到 unify 侧 | `pending_lie_closed` 必须 Err（当前是 Ok 的已知差异钉）；prelude nat 45 条全绿；`force` 不再出现 `Match(` 作为 scrutinee 的构造 |
| **R2** 双侧折到不动点 | 折叠前检查 `ip=[]` ∧ `e_i≡env_i`（内容级）且折叠保留**外层** pending ⇒ 每步是恒等式 | （当前 `fixpoint` 是 39 败，需先补 C1/C2 再看） | 多折一层推开可判等形态（nat#45）；fuel 上界 μ×64 | 不动点唯一性测试（两种折叠顺序得到同一 `Tm`）；`pending_lie_closed` Err；`test_deep_pattern_fuel_budget_regression` 仍绿；env 内容级检查的单元测试（同长不同内容 ⇒ 不折叠） |
| **R3** 构造即规范化 | 所有 Match 构造处扁平 ⇒ 结构相等 = ι-等价 | 无（实测 41 败，回归 mul_succ_left） | 形态提前定死、两侧停在互不相同的规范形 | 若采用：`nat#16` 必须绿；`eager` 不得比 HEAD 更差（当前 41>38） |
| **必须先做的公共修复** | 组合重写必须保留**外层** `pending`（而不是内层），且 `ip≠[]` 时拒绝组合 | 关掉组合即正确（`NO_COMPOSE` 让两条 pending 反例变 Err） | 不做则 R1/R2/R3 都留着一个可证假命题的通道 | `pending_lie`/`pending_lie_closed` 两条 + `pending_true`（防误伤） |

---

## 7. 被证伪 / 被修正的假设

1. **「force 侧组合是 mul_distrib_left 链的充分原因」**（lead 结论）——对 **prelude 的失败**成立（force_off 后 nat 全绿，本文件独立复现 35 败/nat 全绿）。但它**不是**不健全的来源：pending 反例在 force_off 下仍 Ok。
2. **「env 长度相同就够了」**（L07 注释「内容可以不同」）——错。C1 需要内容级恒等；L07 自己记录的 `unbound de Bruijn index` 就是反证，L13a 连长度检查都没有。
3. **docs §6.1j「不是 case-tree 组合，是分支上下文/替换」**——**被证伪**：`pending_lie` 的 Ok 完全依赖组合重写（`NO_COMPOSE` 即 Err，`L13A_DBG_MM` 追踪显示只有一个 `compose?` 决策点后直接返回）。组合确实直接决定判等结果。
4. **「readback 门控（`env1.len()!=env2.len()`）是缺的那块」**——不是。`READBACK_GATE=always` 与 HEAD **逐格同判**（38 败、pending 反例仍 Ok）；而 `rb_always+NO_COMPOSE` 能正确拒绝 ⇒ **quote 路径本身是区分 pending 的**，坏的是「组合后跳过 pending 的结构快路径」。

---

## 8. 未解问题

- **U1**：C1（env 内容不等）的可执行反例没找到。我构造的 `env_len_mismatch` 形状里外层分支体没有引用会错位的槽，因此不可观测。需要一条「外层分支体引用外层模式变量 + 内层 env 与外层 env 等长但内容不同」的程序；若成功，它会是比 pending 反例更根本的健全性缺陷（且 R1/R2/R3 都躲不掉，只有加 C1 检查才躲得掉）。
- **U2**：`force` 侧 `ip ++ pending_in` 的顺序错误（C2）没有可执行反例——prelude 里 `ip≠[]` 且被组合的形态没有出现（`force_off` 的 35 败里也没有）。这是一个**推导出的**缺陷，不是实测的。
- **U3**：C3（`Con` 不在类型里 ⇒ 变量模式只绑 1 槽）与组合的交互未测；它是 P0 级既有缺陷，修它可能同时修掉 `bool`/impl 那 35 条里的一部分。
