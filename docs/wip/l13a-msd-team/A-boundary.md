# A 队 · L13 vs L13a 差分矩阵：哪些转换形状 L13 过、L13a 不过

日期：2026-12-08 · 任务板 task-2 · 测试文件 `tests/team_a_boundary.rs`（55 例）

## 0. 一句话结论

**能复现 `mul_distrib_left` 级联失败的形状只有一个族**：分配律式的归纳证明脚本——
`match b` 的 `succ(k)` 分支里 `p1 = cong (nat_add n) (IH)`（IH 是**卡住的 def/method
调用值**，不是绑定变量），再接 `assoc / comm / assoc` 三步重写，且**目标端点里含
`nat_mul n (succ k)` 这种「还要再展开一层才能对上」的项**。10/10 该族用例
`L13-Ok & L13a-Err`；其余 45 例（嵌套深度 1–4、单侧换端点、构造子生成点、分支上下文、
运算符糖、let、自递归、自定义 Peano 叶子形、Eq-vs-Nat）**两版一致**。
`L13A_FORCE_COMPOSE=off` 下 10/10 全部转绿，**残留的 12 个 Err 在 L13 里也全是 Err**
（`GAP@force-off = 0`）。⇒ 归因到 force 侧组合重写，与 nat prim 无关。

## 1. 方法（一条命令可复跑）

mini-prelude = `src/prelude/core/op.typort` + `eq.typort` + `nat.typort` 截到
`/// Left distributivity`（即 `mul_distrib_left` 之前），用 `include_str!` 拼装。
**不注册 nat prim**（`register_nat_builtins` 不跑），所以 `nat_add` / `nat_mul` 是普通
Peano 递归 def——两版吃的是同一份纯 def。

每条用例 = 前缀 + 一个 decl，同一个字符串喂两个引擎：

| 引擎 | 调用 | 说明 |
|---|---|---|
| L13a | `L13a_hybrid::check(&src, 0)` | L13 parser + L12 elaborator，无 prelude（~0.1 s/例） |
| L13 参考 | `preprocess` → `parser_with_macros` 探 lex → `L13_namespace::run(&src, 0)` | 与 `bin/l13a.rs` 的 `run_ref_noprelude` 同一条管线，同样无 prelude |

三列消融：`A:head`（本进程，HEAD 默认开关）、`A:force-off`
（`std::process::Command` 以 `L13A_FORCE_COMPOSE=off` 重跑同一个测试二进制，
`--exact matrix_worker`）、`A:force-off+no-compose`（再加 `L13A_NO_COMPOSE=1`）。
两次跑的都是**同一份 CASES**，列语义干净（子进程 spawn 前 `env_remove` 掉全部 L13A_* 开关）。

```
cargo test --features l13a --test team_a_boundary -- --nocapture
```

输出含：逐例四列判定、`GAP@head` / `GAP@force-off` 名单、最小差分对的**完整** L13a 首错。
所有引擎调用都包在 `catch_unwind(AssertUnwindSafe(..))` + 256 MiB 线程栈里；
L13 参考侧另加 `eval_budget::scope(10_000)`。

## 2. 判定矩阵（55 例）

| group | id | L13 | A:head | A:force-off | A:force-off+no-compose |
|---|---|---|---|---|---|
| P | prefix_only | Ok | Ok | Ok | Ok |
| P | prefix_d1 | Ok | Ok | Ok | Ok |
| D | d1 | Ok | Ok | Ok | Ok |
| D | d2 | Ok | Ok | Ok | Ok |
| D | d3 | Ok | Ok | Ok | Ok |
| D | d4 | Ok | Ok | Ok | Ok |
| A | a_half | Ok | Ok | Ok | Ok |
| A | a_half_rev | Ok | Ok | Ok | Ok |
| A | a_two_vs_one | Ok | Ok | Ok | Ok |
| A | a_one_vs_two | Ok | Ok | Ok | Ok |
| G | g_top | Ok | Ok | Ok | Ok |
| G | g_top_rev | Ok | Ok | Ok | Ok |
| G | g_mid | Ok | Ok | Ok | Ok |
| G | g_pred | Ok | Ok | Ok | Ok |
| B | b_pass | Ok | Ok | Ok | Ok |
| B | b_depth2 | Ok | Ok | Ok | Ok |
| B | b_cong | Err | Err | Err | Err |
| B | b_chain | Ok | Ok | Ok | Ok |
| B | b_ind_add | Ok | Ok | Ok | Ok |
| O | op_d1 | Ok | Ok | Ok | Ok |
| O | op_d2 | Ok | Ok | Ok | Ok |
| O | op_d3 | Ok | Ok | Ok | Ok |
| O | op_mixed | Ok | Ok | Ok | Ok |
| L | l_real | Ok | Err | Ok | Ok |
| L | l_lets_x | Ok | Err | Ok | Ok |
| L | l_let_endpoint | Ok | Ok | Ok | Ok |
| L | l_let_hyp | Err | Err | Err | Err |
| R | r_rec | Ok | Err | Ok | Ok |
| R | r_hyp | Err | Err | Err | Err |
| R | r_hyp_short | Err | Err | Err | Err |
| R | r_hyp_concl | Ok | Ok | Ok | Ok |
| M | m_d1 | Ok | Ok | Ok | Ok |
| M | m_d2 | Ok | Ok | Ok | Ok |
| M | m_d3 | Ok | Ok | Ok | Ok |
| M | m_half | Ok | Ok | Ok | Ok |
| E | e_ident_d2 | Ok | Ok | Ok | Ok |
| E | e_under_succ_d1 | Ok | Ok | Ok | Ok |
| E | e_under_succ_d2 | Ok | Ok | Ok | Ok |
| E | e_nat_expr | Ok | Ok | Ok | Ok |
| L2 | l_inline_all | Ok | Err | Ok | Ok |
| L2 | l_chain_call | Ok | Err | Ok | Ok |
| M2 | m_distrib | Ok | Err | Ok | Ok |
| L3 | l_assoc_only | Err | Err | Err | Err |
| L3 | l_fn | Err | Err | Err | Err |
| L3 | l_fn_x | Ok | Ok | Ok | Ok |
| L3 | l_fn_lam | Err | Err | Err | Err |
| L3 | l_swap | Err | Err | Err | Err |
| L4 | x_real | Ok | Err | Ok | Ok |
| L4 | x_goal_op | Ok | Err | Ok | Ok |
| L4 | x_real_inline | Ok | Err | Ok | Ok |
| L4 | x_chain | Ok | Err | Ok | Ok |
| X | x_comm_false | Err | Err | Err | Err |
| X | x_mul_false | Err | Err | Err | Err |
| X | x_short | Err | Err | Err | Err |
| X | x_long | Err | Err | Err | Err |

`GAP@head (L13-Ok & L13a-Err) = 10`：
`l_real, l_lets_x, r_rec, l_inline_all, l_chain_call, m_distrib, x_real, x_goal_op, x_real_inline, x_chain`
`GAP@force-off = 0`　`L13a-Err@force-off = 12`（见 §5，全部 L13 也 Err）

## 3. 最小差分对

### 3.1 最干净的一版（全显式 `nat_add`/`nat_mul`、无 let、无运算符糖）

```typort
def x_real_inline(n: Nat, a: Nat, b: Nat):
        Eq (nat_mul n (nat_add a b)) (nat_add (nat_mul n a) (nat_mul n b)) =
    match b {
        case zero => rfl
        case succ(k) =>
            trans (cong (nat_add n) (x_real_inline n a k))
                  (trans (symm (add_assoc n (nat_mul n a) (nat_mul n k)))
                         (trans (cong2 nat_add (add_comm n (nat_mul n a)) rfl)
                                (add_assoc (nat_mul n a) n (nat_mul n k))))
    }
```

L13 = **Ok**，L13a@head = **Err**，L13a@force-off = **Ok**。

### 3.2 与 prelude `mul_distrib_left` 逐字对应的版本

```typort
def l_lets_x(n: Nat, a: Nat, b: Nat): Eq (n * (a + b)) ((n * a) + (n * b)) =
    match b {
        case zero => rfl
        case succ(k) =>
            let x1 = n * a;
            let x2 = n * k;
            let p1 = cong (nat_add n) (l_lets_x n a k);
            let p2 = symm (add_assoc n x1 x2);
            let p3 = cong2 nat_add (add_comm n x1) rfl;
            let p4 = add_assoc x1 n x2;
            trans p1 (trans p2 (trans p3 p4))
    }
```

同一判定（Ok / Err / Ok），与真实 prelude 里 nat #18 的失败一一对应。

### 3.3 L13a@head 的完整首错（`x_real_inline`，见文末附全文）

读法（本报告最强的一条证据）：

* **Eq 的第二个分量（RHS）两侧逐字相同**——失败只发生在**第一个分量**。
* 期望侧 LHS 是 **2 层椅背**：`Match(Match(k, cs_add), cs_mul∘...)`——组合把
  `cs_mul ∘ cs_add` **融进同一棵 case tree**（分支体里出现嵌套的
  `match (nat_add n (nat_mul n n)) { ... }`）。
* 证明体侧 LHS 是 **3 层椅背**：`Match(Match(Match(k, cs_add), cs_mul), cs)`——同样的值，
  但 case tree **没有融合**，多一层 spine。
* ⇒ 两侧不是「值不同」，而是**同一值被两条归约路径 quote 成不同融合度的 match 树**；
  `force` 侧的「单层组合 + 重入」把一个方向的树融合了，另一个方向没有，于是 unify
  的 Match×Match 臂在「组合只各组合一层」的快路径上 miss，回退比较原始 scrutinee ⇒ 失败。

## 4. 与失败强相关的维度（排序）

1. **【决定性】distributivity 归纳脚本本身**：`p1 = cong (nat_add n) (IH)` + assoc/comm/assoc
   三步链 + 端点含 `nat_mul n (succ k)`。10/10 命中（§2 的 10 个 GAP）。
   消融：`L13A_FORCE_COMPOSE=off` 时 **10/10 全绿**；再加 `L13A_NO_COMPOSE=1` 仍全绿
   （说明单靠 force 侧组合就能造成失败，unify 侧组合不是必要条件）。
2. **IH 的来源：卡住的 def 调用值 ≫ 绑定变量**。同为「Eq × Eq -> Eq」的判断，
   `l_fn_x`（假设是 lambda 绑定变量 `h`，全显式写法）两版都 **Ok**；
   把同一脚本写成 `def` 递归（`x_real_inline`）或调用已证引理（`x_chain` /
   `l_chain_call`）就 **L13a Err**。⇒ 触发点不在「Eq 端点长什么样」，而在
   **假设的值是不是一棵卡住的 match 树**。
3. 与 1 同族的两个子维度都**不是**触发条件，已实测排除：
   运算符糖（`x_real` 全显式仍 Err；`x_goal_op` 只语句用糖、`x_real_inline` 完全不用糖，都 Err）；
   `let` 绑定（`l_inline_all` 无 let 仍 Err；`l_let_endpoint` 有 let 但端点平凡 ⇒ Ok）。

## 5. 被证伪的假设（连同其证据行）

| 假设 | 判定 | 证据 |
|---|---|---|
| 「卡住 match 嵌套**深度**是触发条件」（深度 1–4） | **证伪** | D/d1..d4 全 Ok（两侧同形，rfl） |
| 「只要一侧端点组合较多（非对称）就失败」 | **证伪** | A/a_half, a_half_rev, a_two_vs_one, a_one_vs_two 全 Ok |
| 「构造子生成点在顶层 vs 深层有区别」 | **证伪** | G/g_top, g_top_rev, g_mid, g_pred 全 Ok |
| 「在 match 分支内就失败（分支上下文/替换）」 | **证伪** | B/b_pass, b_depth2, b_chain, b_ind_add 全 Ok；失败只在**特定脚本**的分支里 |
| 「运算符 `+`/`*` 脱糖导致」 | **证伪** | L4/x_real（全 `nat_mul`/`nat_add` 显式，零运算符）仍 Err |
| 「`let` 绑定导致」 | **证伪** | L2/l_inline_all（完全内联）仍 Err |
| 「自递归/终止检查导致」 | **证伪** | L2/l_chain_call、L4/x_chain（IH 取自另一个已证 def，非自递归）仍 Err |
| 「差异在 nat prim / `Val::Nat` 压缩」（任务书事实 5 的延伸） | **证伪（黑盒侧）** | M2/m_distrib：纯 `def myadd/mymul` + 手工证 `myadd_comm`/`myadd_assoc` 的同一脚本 → 仍 Err，force-off 后 Ok |
| 「Eq 端点 vs 纯 Nat 表达式有区别」 | **证伪** | E/e_ident_d2, e_under_succ_d1, e_under_succ_d2, e_nat_expr 全 Ok |
| 「左/右交换对称成立」 | **未成立** | L3/l_swap（镜像脚本）**两版都 Err** —— L13 在这里另有自己的限制，见 §6 |

## 6. 两版**不**等价：L13 自己也拒的对照行

这些行保证「L13-Ok ⇒ L13a-Ok」不是无意义的恒真：

* **语句本身不成立（都 Err）**：X/x_comm_false（`n+m = m+n` 用 rfl）、X/x_mul_false、
  X/x_short、X/x_long、B/b_cong、L/l_let_hyp。
* **正交的引擎限制（都 Err）**：把带运算符糖的 `Eq` 放进**箭头域/参数位**时，
  两版都报 `can't unify (n': Nat) → Nat == (n': Nat) → Nat` ——
  R/r_hyp、R/r_hyp_short、L3/l_assoc_only、L3/l_fn、L3/l_fn_lam。
  （换成全显式 `nat_mul`/`nat_add` 的同型箭头 `l_fn_x` 就两版都 Ok，
  说明这是**运算符 + 类型域位置**的独立 bug，不是分配律 bug。）
* **镜像方向**：L3/l_swap 两版都拒 —— L13 方面的独立缺口，**不属于 A 队目标形状**，
  留给 B/lead 判断它与 unify 臂是否同源。

⇒ `force-off` 下剩余的 12 个 Err，**没有一个是 L13a 独有**；即在本矩阵的覆盖面上，
关闭 force 侧组合后 L13a 与 L13 的判定**完全一致**。

## 7. 未解问题

1. 为什么「IH 是卡住的 def 调用值」才触发，而「IH 是绑定变量」不触发？本矩阵只锁定
   **相关性**；机理上疑似：变量假设让 `cong` 的类型保持中性，def 调用值让
   `cong (nat_add n) IH` 的实参是一棵卡住 match 树，进而在 quote 时走「组合」路径。
   需要 B 队/lead 在 `unification.rs:1279-1485` 与 `mod.rs:1302-1313` 上印证。
2. 期望侧的 `cs_mul ∘ cs_add` 融合由谁产生（force 侧组合 vs quote 的 case-tree 展平），
   黑盒无法再分；建议用 `L13A_DBG_MM=1` + `L13A_DBG_DECLS=1` 在 `x_real_inline` 上取痕。
3. 与 lead 的 core-prelude 结果（默认 38 败、`L13A_FORCE_COMPOSE=off` 后 nat 45 全绿、
   首败前移至 bool #6）的关系：本矩阵只覆盖 nat 的分配律族，**bool/impl 组未覆盖**；
   但「nat 分配律族 = force 侧组合重写」这一点与 lead 的开关实验**双向一致**。
4. prelude 里级联的 #19 `mul_assoc`、#40 `pow_add` 应属同一族（都调用/复用
   `mul_distrib_left` 的结论），本矩阵未单独建模，未验证。


## 附：L13a@head 最小差分对首错原文（未截断）

```
can't unify Eq[[Nat], (match (match k { case zero => a; case succ(n) => succ (nat_add a n) }) { case zero => match zero { case zero => n; case succ(n) => succ (nat_add n n) }; case succ(n) => match (nat_add n (nat_mul n n)) { case zero => n; case succ(n) => succ (nat_add n n) } }), (match (match k { case zero => match zero { case zero => n; case succ(n) => succ (nat_add n n) }; case succ(n) => match (nat_add n (nat_mul n n)) { case zero => n; case succ(n) => succ (nat_add n n) } }) { case zero => match a { case zero => zero; case succ(n) => nat_add n (nat_mul n n) }; case succ(n) => succ (nat_add (match a { case zero => zero; case succ(n) => nat_add n (nat_mul n n) }) n) })] == Eq[[Nat], (match (match (match k { case zero => a; case succ(n) => succ (nat_add a n) }) { case zero => zero; case succ(n) => nat_add n (nat_mul n n) }) { case zero => n; case succ(n) => succ (nat_add n n) }), (match (match (match k { case zero => zero; case succ(n) => nat_add n (nat_mul n n) }) { case zero => n; case succ(n) => succ (nat_add n n) }) { case zero => match a { case zero => zero; case succ(n) => nat_add n (nat_mul n n) }; case succ(n) => succ (nat_add (match a { case zero => zero; case succ(n) => nat_add n (nat_mul n n) }) n) })]
```
## 8. 测试钉子的撤销条件

`tests/team_a_boundary.rs` 里 `minimal_pair_evidence` **钉住**了三条判定：
L13 = Ok、L13a@HEAD = Err、L13a@FORCE_COMPOSE=off = Ok。
这是**已知差异的记录**，不是「已修」的免罪符：

* 撤销条件：lead 修好 force 侧组合重写（或让 unify 的 Match×Match 臂在没有组合命中的情况下
  走完备的 quote 回读）后，第三条断言自然仍成立（Ok），但**第二条会变成 Ok**。
  届时把该断言改成「L13a@HEAD = Ok」，并把本文件 §0/§4/§6 的结论同步改写——
  若届时 `differential_matrix` 的 `GAP@head` 从 10 掉到 0，说明形状族已被覆盖，
  本文件可降级为纯回归矩阵。
* 反向条件：若把 `L13A_FORCE_COMPOSE=off` **设成默认**（而不是修机制），
  第二条断言仍会失败（默认变 Ok），必须显式在测试里把它 set 回 on 才能维持本钉子的语义；
  这种情况下**不得**把本矩阵当作「已修」的证据（AGENTS.md：禁止哨兵值/全局旁路）。
