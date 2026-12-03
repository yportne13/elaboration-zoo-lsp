# L07–L12 卡住 match 判等：跨层缺陷档案（2026-12-03）

> 本文档归档一次**未完成**的定位工作。结论是：这是一个 **L07–L12 六层共同存在**的缺陷，
> 不是 L13a 混合层引入的。当前 HEAD `0de33314` 已修复其中**一类**情形，另一类仍未修。
> 目的是避免后来者重复已经证伪的方向。

## 1. 缺陷的两个形态

### 形态 A（已修复，commit `0de33314`）

`cong f ih` 传**假设**且端点卡在 `match` 上时被误拒。
修复：结构快路径失败、且通过预算检查之后，若两侧 `env` **长度不同**，
把两侧 `Val::Match` 各 `quote(l)` 成 `Tm` 再 `tm_eq`，相同则判等。

最小用例 `tmp/case_cong.typort`：修复前 Err → 修复后 **Ok**。

### 形态 B（未修复，本文档主体）

`mul_succ_left` 这类**归纳证明**在 L07–L12 上被误拒。

最小复现 `tmp/msl_tiny.typort`（20 条声明，4.4 KB）：

| | 判定 |
|---|---|
| L13 参考实现（无 prelude） | **Ok** |
| L13a | **Err** |
| L07 / L08 / L09 / L10 / L11 / L12（去 trait 版本 `tmp/probe_mulsucc2.typort`） | **全部 Err，输出逐字节相同** |

最后一行是关键：**六层同错** ⇒ 不是 L13a 独有，是 L12 编译器这一支的既有缺陷。

## 2. 失败机制（已确认）

失败点是 `(Match, Match)` 臂：`MATCH_CMP_BUDGET`（64 次）耗尽 → `UnifyKind::Undecided`。

但**预算耗尽只是表象**。关键证据：

| 实验 | 结果 |
|---|---|
| `MATCH_CMP_BUDGET = 4096` | 仍 Err |
| 同上 + `TYPORT_UNIFY_FUEL=200000` | `(fuel exhausted)` |

⇒ 提高预算只是把「预算耗尽」换成「fuel 耗尽」，**比较本身不收敛**。

真正的形态（`deep` 插桩 `LEAF match-vs-other l=4`）：

```
scrut = Match(Rigid(Lvl(3)), [ VSub(Rigid(Lvl(3)), σ->succ(...)), ... ])
other = SumCase{ typ: Nat, case_name:"succ", datas:[("n", Match(Rigid(Lvl(3)), ...))] }
```

**期望侧卡在强制绑定的 rigid 上，实际侧已归约出 `succ`，且字段里嵌着另一层同类 match。**

## 3. 已证伪的方向（每条都做了实际实验，不要再试）

| # | 方向 | 结果 |
|---|---|---|
| 1 | binder 名字 / span 不同导致 `PatternDetail` 不等 | `theory2` 的 `MM@1` 确实显示 `Bind("j")` vs `Bind("n")`；但把源码里的 binder 改名为 `j` 后判定**不变**，说明不是源头 |
| 2 | 「两个真不同的值」 | 部分对：`MM@10/12/14` 处 env 2/5、2/6，`quote` 后 `tm_eq=true`，既有修复有效 |
| 3 | 放宽触发条件到「env 不等但 scrut/pat/tm 相同」 | **21/22 次 `quote` 后仍不等** ⇒ 它们确实是不同的值，放宽会破坏健全性。已回退 |
| 4 | `unify_no_arm` 兜底 | 插桩命中 0 次 |
| 5 | 移植 L13 的缩减重试（`L13/unification.rs:1596-1610`） | 无效（scrutinee 是强制绑定 rigid，force 后归约不出构造子） |
| 6 | 移植 `bind_cxt` 到 L13a 慢路径 | 无效 |
| 7 | 移植 L13 的 `(Decl, _)` 缩减臂 | 无效，且把 `case_cong` 拖成 `(fuel exhausted)`。已回退 |
| 8 | quote 改用真实 decl 表 | 递归 def 每层重展，`case_cong` 直接 `(fuel exhausted)` |
| 9 | quote 层级取 `env.len()` | 见 §4 |
| 10 | L13a 的 force 多一条 Match 重选 | L13 的 `force_inner` 根本没有 `Val::Match` 臂 |

## 4. 层级对齐重映射：试过一次，部分成功但仍不够

**`deep` 给出的方向**：需要一个**层级对齐的规范化器** —— 把捕获 env 里的自由变量按
de Bruijn 位置重映射到调用方层级（≈ 先 `quote(env.len())` 再 `rename` 提升到 `l`）。

**我第一次的实现**（先在 `env.len()` 层级 quote，再 eval+rename）：**panic**
`unbound de Bruijn index Ix(4)` —— 因为 `quote` 的 Match 臂给臂 binder 用的是 `l + i`
槽，在 `env.len()` 层级下越界。这与 `deep` 记录的同类 panic 一致。

**我的第二次实现**（**在值层**构造 `ren: i → i + (l - env_len)` 的 renaming，直接对原始值
`rename`，失败则返回 `None` 回落）：无 panic，`case_cong` 保持 Ok，但 `msl_tiny` 仍 Err。

实测 128 次 `normalize_match_at` 的分布：

```
env_len=4 l=7 shift=3 rename_ok=true
env_len=5 l=8 shift=3 rename_ok=true
env_len=6 l=10 shift=4 rename_ok=true
env_len=2 l=8 shift=6 rename_ok=false   ← 失败
env_len=2 l=9 shift=7 rename_ok=false   ← 失败
env_len=2 l=11 shift=9 rename_ok=false  ← 失败
```

**规律**：`env_len` 较大（4/5/6）时整体平移可行；`env_len=2` 且 shift 很大（6–10）时
`rename` 失败。

**推断**：捕获 `env` 里的值不是简单的 de Bruijn 变量，而是**已被替换过的复合值**
（`Val::VSub`、`Val::Match`、`SumCase` 等）。纯索引平移无法重映射这些值的内部结构，
因此这条路需要的是**值层的深度重写**，不是索引平移。

## 5. 若要继续，正确的方向

1. **不要**再试 §3 的 10 个方向、不要提预算/fuel。
2. 需要的是**规范形比较**：把两侧都归约到同一个 `Tm` 表示，而不是在 `Val` 层比结构。
   标准 NbE 的做法是 `conv` 递归比较、闭包用同一批 fresh 变量开体（见 dpm-nbe
   `eval.rs:315-372`）。本仓的 `Val::Match(scrut, env, cases, pending)` 是闭包式中性值，
   `env` 是它的嵌入替换——比较时必须先把两侧对齐到同一环境布局。
3. `deep` 建议的插桩写法（`LEAF` / `MM@` / `SLOW`）可复制回
   `src/L13a_hybrid/unification.rs` 的 `(Match, Match)` 与 `(Match, 其它)` 两臂，配合
   `L12_LOOP=1` 使用。

## 6. 可复现的最小语料

| 文件 | 用途 |
|---|---|
| `tmp/msl_tiny.typort` | 主复现（20 条声明，含 trait，只能在 L13a 上跑） |
| `tmp/probe_mulsucc2.typort` | 去 trait 版本（可在 L07–L12 六层上跑，六层同错） |
| `tmp/case_cong.typort` | 形态 A 的回归钉（修复后应恒 Ok） |
| `tmp/probe_cong/cases/safety{1,2,3,4}_*.typort` | 健全性安全阀（必须恒 Err） |

## 7. 当前状态

```
$ git log --oneline -1
0de33314 fix(L13a): 同步 L07–L12 的规范形判等 + 补 --full 诊断开关

$ git status --porcelain     # 只有 3 个先前会话遗留的未跟踪文档
$ git diff --stat            # 空
```

验证基线（HEAD `0de33314`）：`msl_tiny` = **Err**（未修复）；`case_cong` = **Ok**；
四个假命题 = **全 Err**；六层 lib = **71/83/83/86/88/88**；六套 `stuck_match_eq_*` = **各 5 条全绿**。
