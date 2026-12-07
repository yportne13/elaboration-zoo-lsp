# L07 设计正确性推导 · 终稿

> **评审对象**：`src/L07_sum_type`（参考版 + 性能孪生 `bump_spine_iter`），HEAD `06f3ac29`。
> **关联层**：L08–L12 的 copy-forward 状态、README/设计稿/门禁文档的诚实性。
> **团队**：lead + theory / unify / match / empirical / chain 五名独立成员，各自报告见同目录
> [01-theory-derivation.md](01-theory-derivation.md)、[02-unify-audit.md](02-unify-audit.md)、
> [03-match-audit.md](03-match-audit.md)、[04-empirical.md](04-empirical.md)、[05-chain-honesty.md](05-chain-honesty.md)。
> **方法**：先推导（规则 / 证明义务 / 定理），再对码（文件:行），最后实测（探针 + 套件 + 变异）。
> 证据四级：**[推导]**（由规则推出）、**[读码]**（当前 HEAD 行号）、**[实测]**（命令 + 输出）、
> **[未证]**（只有假设/机制，未构造反例——不得读成结论）。
> **纪律**：`src/**` 与既有 `tests/**` 零改动；全部临时探针已删除；未 commit。

---

## 0. 总判定（10 行）

1. **设计骨架正确**：specialization-by-unification + 显式替换（`Subst` / `Val::VSub` / 读点 `force`）
   + 卡住 match 作为一等中性值 + 三档诊断（`Absurd` / `Undecided` / `Fuel`）这套机制**自洽**；
   旧实现那一族「改写 env 槽 → 已捕获旧上下文全部过期 → de Bruijn 读偏」的 bug **在表示层不可表达**，
   不是逐案修补，而是按构造排除（theory F1/T2、match F5 独立复核）。
2. **规则系统可写成 9 条规则**（特化方程 / 可解 rigid / 结构注入 / η / flex / 卡住 match / 宽松臂 /
   无臂兜底 / 读点 force + 覆盖探测），与 Cockx–Abel/Norell 有 6 处有动机的偏离（§2.2）。
3. **参考版在已验证的范围内没有已证实的 S1**：53 例黑盒矩阵 + 6 组单元/程序探针 + 五个套件，
   没有找到「假 Ok」或「假 Absurd」的端到端反例；但存在 **4 个 S1 候选**（§3.1、§4），
   其中 1 个机制已实测（可达性未证）、2 个是**修法/条件成立即真 S1**、1 个是结构性风险（默认档 Absurd）。
4. **孪生是已证实的 S1**（默认封印 `l07-twin`）：它把「判不出」当「不可达」，**实测接受参考版拒绝的
   非穷尽 match**（A1/B1：ref Err / twin Ok）；README §7.1「与参考版健全性等价」被实测反驳。
5. **判定精确性（完备性）明显不足**：`mul_succ_left` 仍是 prelude 0/35 的硬缺口（实测 5.3 ms Err，
   fuel 40 万倍仍 Err、无 fuel 尾注；换 IH 假设即 Ok）；自反性破缺（嵌套卡住 match 自比较）；
   `t.len ≐ t.len` 因缺 `Val::Obj` 臂被拒；严格 η / 臂序 / 预算 / `Any` vs `Bind` 均只保守。
6. **case-tree 组合规则是本次最重要的设计缺陷**：当前 unify 侧组合臂把「组合后的 Match」与**对方
   scrutinee** 比较，实际成为死分支（对已解 scrutinee 恒 Undecided），并**抢在快路径/规范形/慢路径之前**
   把可证情形打成 Undecided（H7 实测：关掉该块后 Err→Ok）。若按显然的本意修成「与对方整个 Match 比较」，
   由于只查 env **长度**、且丢弃外层 pending，立即变成**真 S1**（env 同长不同值的反例已备）。
   **设计文档的「内层捕获 env 必然等于外层 env」前提是错的**（def 调用产生的内层 match 不同源）。
7. **诊断分档在模式路径上真实生效**（「无法判定」/「分支不可达」实测分离），但 `UnifyKind` 的默认值是
   `Absurd`，靠人工纪律维持：任何新失败臂漏一次 `note_unify_kind` 就把「判不出」伪装成「矛盾」，
   覆盖义务被静默丢掉。2026-12-05 的 `Tag (f2 x)` bug 正是这么来的——**这是结构性风险，不是一个 bug**。
8. **`lossy_readback` 护栏不完整**：代码实际 8 处 `set(true)`（README 写 6 处），
   且 `frcs` 的 Rigid 读点在 fuel 耗尽时静默丢解**不置位**；`set(false)` 又晚于 unify 入口 force。
   机制已白盒实测，端到端假 Ok 未证。
9. **文档大体诚实但 6 处口径需改**：§7.1 #2 的钉指错对象、#3 的「1275 项套件覆盖」无钉（删护栏的变异体上
   173 项既有测试全绿）、§7.2「L08 尚未迁移三档」把主语读反（L08 参考版有，缺的是 L08 孪生）、
   §7.6b「quote 顶层 VSub 已 move」在 HEAD 不成立（代码是 `(*v).clone()`）、§8 计数全面过期、
   §10 孪生偏差清单漏 4 条。设计稿与代码也有 2 处矛盾（§5 的 `UnifyRes` 形状、§9.2 的 LiteralIntro 臂）。
10. **一句话结论**：**L07 的“正向设计”是对的，但它的“完备性”和“实现纪律”还配不上“正确性”这个词**——
    可以当教学检查器（with-K，不做 without-K 论证），不能当证明助手；参考版在已验证范围内可信，
    但产品化前必须堵住 §6 的 4 个 S1 前提 + 2 个可达 S2；孪生不能当语义 oracle。

---

## 1. 判定口径与范围

### 1.1 四档分开说（禁止一句话概括）

| 档 | 问题 | 本报告的结论 |
|---|---|---|
| **语义健全** | 会不会接受「不该接受」的程序 / 证出假定理？ | 参考版：**未发现已证实 S1**；4 个候选。孪生：**已证实 S1**。 |
| **判定精确** | 该接受的能不能接受？ | **保守不完备**；`mul_succ_left` / 自反性 / Obj 自相等 / 严格 η / 预算等硬缺口。 |
| **诊断诚实** | 「判不出」会不会伪装成「矛盾」？ | 模式路径三档生效；**默认档 Absurd 是结构性风险**；普通转换仍折叠成 `can't unify`。 |
| **文档诚实** | 文档说的是不是代码在做的？ | 大体诚实；**6 处口径失准 + 2 处设计稿与代码矛盾**。 |

级别：**S1** 健全性 / **S2** 判定或性能 / **S3** 工程 / **S4** 文档。

### 1.2 范围

- **在范围内**：L07 参考版、L07 孪生（`bump_spine_iter`）、L08–L12 的相关 copy-forward、L07 的 README /
  设计稿 / 门禁与 known-diff 账本。
- **不在范围内**：L13/L13a 的完整评审（只在孪生与 known-diff 交叉处引用结论）、性能基准的绝对值
  （本轮机器被 5 个 agent 的 cargo 争用，只记纯测试时间与量级）。

### 1.3 本轮实测基线

| 套件 | 命令 | 实测 |
|---|---|---|
| lib | `cargo test --lib L07_sum_type` | **74 passed / 0 failed**（1.36–2.3 s） |
| lib + twins | `cargo test --features twins --lib L07_sum_type` | **75 passed**（+1 孪生 deep-value） |
| blackbox | `cargo test --test l07_blackbox` | 48 passed + 1 ignored |
| v2 | `cargo test --test l07_blackbox_v2` | 51 passed + 2 ignored |
| v3（**必须带 feature**） | `cargo test --features twins --test l07_blackbox_v3` | **121 passed + 1 ignored**（无 feature 时 0 tests） |
| parity | `cargo test --features l07-twin --test l07_fast_parity` | **102 passed** |
| chain gate | `cargo test --test chain_inheritance` | **4 passed** |
| 已知缺口复现 | `cargo test --test l07_mul_succ_left_repro` | 5 passed（L07–L12 Err / L13 Ok 基线不变） |

README §8 的 70 / 117 / 97 已过期（实测 74 / 121+1 / 102）；v3 与 parity 的裸命令不可复现（整文件被
`#![cfg(feature = …)]` 裁掉）。

---

## 2. 设计骨架：规则、偏离与定理

### 2.1 规则系统（理论 F2）

   值      v ::= Rigid(l, sp) | Flex(m, sp) | Decl(n, sp) | Obj(v, f, sp) | Lam | Pi
               | U | LiteralType | LiteralIntro(s)
               | Sum(n, p̄, ctors)              -- 和类型头
               | SumCase { typ, c, d̄ }         -- 构造子值（注入性载体）
               | Match(s, env, cases, pending) -- 卡住的一等中性值
               | VSub(v, σ)                    -- 值在替换之下
   上下文  Γ = (lvl, env, locals, decl, pruning)
   替换    σ : Lvl ⇀ Val        （持久化单链，链头=最新）
   可解集  S ⊆ {lvl}            （本子句模式槽 + 外层 bind 槽基线）
   判断    Γ ⊢ t ⇐ A / Γ ⊢ t ⇒ A
           Γ ; S ; σ ⊢ v ≐ u ⇝ σ' | ⊥ | ?
           Γ|σ := subst_cxt(Γ, σ)（只包 env + 名字表类型，lvl 不动）

单臂特化（S 规则）：

    (S-Head)   head 槽：被匹配值占一槽（fresh rigid）
    (S-Bind)   剥构造子 Pi 链：每个绑定器一槽 + fresh rigid；枚举隐式参数用头部实参实例化（不产生槽）
    (S-Eq)     对每个索引 k：σ_k = unify(ū_k, ī_k)，头部一侧在前；方程两侧入口置于 acc 之下
    (S-Refine) 若被匹配变量在本子句未精化：σ := (x ↦ wrap_σ(SumCase{typ=头部Sum, c, d̄}))·σ
    (S-Body)   Γ|σ ⊢ body ⇐ reanchor(wrap_σ(T))
    (S-Roll)   臂边界：σ ← 快照、S ← 快照；meta 解不回滚
    (Cover)    可达(c) = 方程组的失败 ≠ Absurd；可达 ⇒ 必须被某个臂覆盖

**这一套是自洽的**：三个出口（Matched / Unreachable / Undecided）与三个消费点（臂 / 覆盖 / 诊断）
一一对应；覆盖只把 Absurd 当不可达，Undecided/Fuel 按可达——方向是「宁可多要覆盖，不可静默漏覆盖」。

### 2.2 与 Cockx–Abel / Norell 标准算法的 6 处偏离

| # | 偏离 | 为什么需要 | 代价 |
|---|---|---|---|
| D1 | 逐方程顺序求解，解就地累积进 `SpecSolve.acc`；不是一次 MGU + 剩余方程 | 合一器是 elaboration-zoo 的 `&mut` 递归；`acc` 穿参是 dpm-nbe `subst ɑ vs` 的惰性等价 | 方向只由调用侧参数序约定；失败时 acc 已有半解，靠臂边界回滚；同一变量可被重解（覆盖） |
| D2 | 头部精化**无条件**，且不是方程 | `W (n => succ zero)`、`add a zero` 这类依赖被匹配变量的返回类型，只有 `x := c` 能让它归约 | 引入一条无方程依据的解；浅 occurs 失败时**跳过**（丢精化，完备性） |
| D3 | σ 只在读点 force（显式替换 + 条件包裹） | 解前构建、解后消费的值到处是（捕获 env、meta 解、闭包） | 可见性边界：decl 表条目与解前 meta 解不扫 σ（文档化取舍） |
| D4 | spine / Sum / SumCase 槽**只包裹不物化** | `invert` / `prune_vflex` 要求槽位仍是 bare rigid 才可逆 | 所有结构消费者必须自己 force（`project` 曾是不 force 的反例，已降级为 S3） |
| D5 | 期望类型**重锚**（quote → eval 到臂上下文） | 让期望里的卡住 match 与 meta 解物化副本布局一致，`struct_eq::val_eq` 快路径才能命中 | 依赖 quote 的无损性；重锚点本身不检查 `lossy_readback` |
| D6 | 卡住 match 是一等值（捕获 env + pending） | 依赖消去必须能对中性 scrutinee 卡住并参与类型/合一 | 判等变成 case 树语义等价，一般不可判定 ⇒ 快路径 + 64 次预算；分配律不完整（`mul_succ_left`） |

> 六处偏离里**只有 D1/D2 改变接受集的语义内容**；D3–D6 是表示与判定策略。后面的 S1/S2 判断都以此为分界线。

### 2.3 定理判定（理论 F1–F5）

| 定理 | 陈述 | 判定 | 关键前提 / 反例 |
|---|---|---|---|
| **T1** 特化解正确性 | `Succ` ⇒ σ 是方程组的解且良类型/良作用域；`Absurd` ⇒ 无解 | **弱成立**：σ 是「**覆盖型合一子**」（每变量取最后一条记录方程），不是全方程组的解 | fuel 降级可重解同一变量、静默丢弃先前方程（F9）；但只丢约束，不造假定理 |
| **T2** 替换引理 | Γ ⊢ t ⇐ A ⇒ Γ|σ ⊢ t ⇐ A|σ | **成立**（有边界） | env + names 包裹是必要充分；lvl 不缩是**正确性要求**（槽位布局 = 运行时布局）；locals 不包 ⇒ meta 类型 σ-盲（代价在 prune/lams，不在判定） |
| **T3** 覆盖健全性 | 探测 `Absurd` ⇒ 构造子不可达；Undecided/Fuel 按可达 ⇒ 只过严 | **成立**（P0 前提下） | 探测/臂内不同步**不可能**反向破坏：scratch 层级只落在探测上下文之外，最坏让 rename/solve 越界 ⇒ Undecided ⇒ 按可达（theory F3；match F2 给出实测的「探测可达 / 臂内不可达」安全方向） |
| **T4** 卡住 match 判等 | 快路径 / 慢路径 / 严格 η / pending 可靠；规范形判等弱；组合规则不成立 | **快/慢/η/pending 成立**；**规范形弱成立**；**组合不成立** | 规范形是唯一「把读回当证明」的规则，护栏不完整（F1/F7/F11）；组合规则的前提只查 env 长度（F16） |
| **T5** force 一致性 | `force(VSub(v,σ)) = v[σ]` | **成立**（良型 + fuel 足够 + 键域分离） | 两处例外：frcs 的 fuel 返回裸 rigid（丢解，不置 lossy）；「头不可应用」守卫丢解（ill-typed 才可达） |

### 2.4 为什么旧 bug 族按构造消失

旧实现的根本缺陷是「**改写 env 槽 + quote→eval 刷新上下文**」：任何已经捕获旧上下文的值
（卡住 match 的捕获 env、meta 解、闭包）全部变成过期引用；被精化变量又从元变量 pruning 里剔除，
解的 λ 深度与使用现场槽位错开，分支体 de Bruijn 读偏。显式替换把精化变成**层级索引的有限映射**：

- 解是 `(Lvl, Val)`，不是「槽位的新值」；施加方式只有 `frcs` 读点替换；
- 槽位布局（env 长度、lvl、pruning）永不改变；
- 解前构建的值用 `wrap_sub` 包 O(1)，读点 `force` 逐层推开。

因此「槽位错位」这一类 bug **在表示层不可表达**——这是正向设计的核心收益，theory F1/T2 与 match F5 独立复核一致。

---

## 3. 四档判定

### 3.1 语义健全（S1）

**结论：参考版在已验证范围内没有已证实的 S1；孪生已证实 S1；另有 4 个 S1 候选。**

#### 3.1.1 已证实：孪生接受非穷尽 match（S1，封存）

- 实测（chain F1、empirical F11，两套独立探针一致）：

      A1: Tag (f2 x) 上只写 case c2
          参考版：Err(match 不完整：缺少构造子 c1)
          孪生  ：Ok()                                  ← 非穷尽 match 被接受
      B1: 同类（缺 b）  参考版 Err / 孪生 Ok
      S1: cong 传卡住端点假设  参考版 Ok / 孪生 Err（反向完备性分裂）

- 机制：孪生 `compiler.rs` 的 `Walk` 只有 Matched/Unreachable，没有 Undecided；`unify_indices(...).is_ok()
  || fuel == 0` 把「判不出」当不可达 ⇒ 覆盖探测跳过缺失构造子。
- 影响面：孪生默认封印（`l07-twin`），**产品 LSP 不受影响**；但 README §7.1「健全性等价」与
  提交 `8f2116d1` 的说法被实测反驳；把孪生当 bench/parity 的语义 oracle 不再成立。

#### 3.1.2 S1 候选（机制成立 / 可达性未证，或修法不当即真 S1）

| 候选 | 机制 | 现状 | 证据 |
|---|---|---|---|
| **C1 lossy 护栏缺口** | `frcs` 的 Rigid 读点在 fuel=0 返回裸 rigid、**不置 `lossy_readback`**；`set(false)` 又晚于 unify 入口 force ⇒ 规范形 quote 捷径可能把不同的解值读回成同一个项 | 白盒实测「fuel=0 丢精化、lossy=false」；端到端假 Ok **未证**（进入捷径时 fuel 已 0 不可能，只能在 quote 中途烧到 0） | unify F1/F7；theory F11；empirical F6 |
| **C2 组合臂 env 不同源** | 组合把外层分支体搬到内层捕获 env 下求值，只查**长度**；def 调用产生的内层 match 与外层 env 同长不同值（[x,b] vs [succ x,b]）⇒ 语义改变 | 当前被 C3 的操作数 bug 掩盖，**不可达**；一旦按本意修操作数即真 S1（反例 g/h、theory 的 h/f/g 已备） | theory F16；unify F3；empirical F1 |
| **C3 组合臂操作数错 + Flex 窗口** | 组合后的 Match 与对方 **scrutinee** 比较；对已解 scrutinee 恒 Undecided；但对方 scrutinee 是**未解 meta** 时命中 Flex-solve 可返回 Ok；且该臂无 meta 快照回滚 | 对 Rigid/规范 scrutinee 不可达；Flex 窗口 **未证可达**；无回滚会导致失败尝试的 meta 解残留 | unify F2/F4 |
| **C4 默认档 Absurd / occurs 假阳性** | `UnifyKind` 默认 Absurd，occurs 失败不 note；`val_mentions_lvl` 扫 Match 的捕获 env（与「env 不是值身份」冲突）⇒ 假阳性 ⇒ Absurd ⇒ 覆盖义务被丢 | Tag bug 已实测证明这条链真实存在（已修一处）；occurs 假阳性源级可达性 **未证** | unify F10/F12；theory F3/F7 |

另有 **F17 臂内 meta 解跨臂逃逸**（theory）：meta 解不回滚是文档化的取舍，但它可能把本臂的精化
带到后续臂/嵌套 match，且「σ-归约后的闭值躲过 rename 的作用域检查」；**未构造出反例**，只给回滚补丁。

**关于循环 σ（x := a，a := succ x）**：在 P1（σ 不逃出臂）下，循环 σ **不可满足** ⇒ 方程组无解 ⇒
该分支语义上不可达 ⇒ 分支体检查是空域（无运行时见证），因此「接受它」不产生假定理；真正升级为 S1
需要 U1（rhs 含 bare 已解层级）/ U2（σ 经 meta 逃出臂）/ U3（环被外部观测）之一。当前 U2 最值得先堵。

**关于 fuel 降级重解**：只会「丢一条约束」，让体在**更弱**的语境里检查；可达实例同时满足两条方程，
所以生效解对新实例仍正确。**不会把不可满足当可满足**。fuel 的真正反向通道是 meta 逃逸，不是重解。

#### 3.1.3 组合规则的准确前提（T-compose）

    T-compose.  A = Match(s, env_A, cases_outer, pend_A)，s = Match(u, env_I, cases_inner, pend_I)，
                A' = Match(u, env_I, compose(cases_inner, cases_outer), pend_I)。
    若 C0 操作数 = 对方整个 Match（不得与 scrutinee 比）
       C0' 被替换侧与对方的外层 pending 要么为空、要么等量等值
       C1  ∀i. env_A[i] ≡ env_I[i]（逐槽值相等；仅长度相等不够，VSub 包装不可默认可交换）
       C2  pend_A = []
       C3  shift_tm(b2, |p1|, |p2|) 正确（以 bind_count ≡ 运行时槽数为前提）
       C4  两侧良型
    则 A ≡ A'（值相等），组合可作为 unify 重写步与 force 归约步。

代码现状：C0 **违反**（1192/1194 传的是对方 scrutinee），C1 **只查长度**，C2 **完全没查**（重写用内层
pending `ip`，外层 `pend_A` 直接丢弃），C3 **没有单测**（force 侧正因 `unbound de Bruijn index` 默认关闭），
C4 未检查。⇒ **这套规则现在不是「对的规则实现得不全」，而是「前提是错的」**；先删或先补齐 C0–C3，再谈启用。

### 3.2 判定精确（完备性）

| 缺口 | 形态 | 级别 | 证据 |
|---|---|---|---|
| **`mul_succ_left`** | prelude 核心引理；两个卡住 match 的 case 树骨架不同，缺分配律/规范形；实测 5.3 ms Err（fuel 40 万倍仍 5.4 ms，无 fuel 尾注；同体换 IH 假设即 Ok） | S2（prelude 0/35 的直接原因） | empirical F3；docs §17.9 独立复核 |
| **自反性破缺** | `Eq (add (add n m) n) (add (add n m) n) = refl` 被拒；两侧打印相同；捕获 env 不相同（一侧掺进卡住 match） | S2（已知钉） | empirical F9；theory F4；`l07_conversion_properties` |
| **组合臂抢跑** | `idm (idm k) ≐ idm k` 本可由两次 η 证明；HEAD Err，把组合块置 `if false` 后 Ok（0.3 ms） | S2（**新回归**） | empirical F2；unify F2；P1b |
| **缺 `Val::Obj` 臂** | `t.len ≐ t.len` 被拒（自反失败）；索引族里 `.field` 很常见 | S2（可达） | unify F8；P6b |
| 严格 η | `match n { case _ => n } ≐ n` 被拒（体引用外层变量，不是 binder Var(0)） | S2（保守，文档已说） | empirical F10 |
| 臂序不同的卡住 match | `Eq (f1 x) (f2 x)` 报 Undecided；修复只是把假矛盾纠正为判不出，判定没变强 | S2（完备性缺口） | README §7.1；theory F4 |
| `Any` vs `Bind` | 不判等（从严，只拒好程序） | S2 | unify F6 |
| 预算 | `MATCH_CMP_BUDGET=64` 耗尽 ⇒ Undecided；`EQ_BUDGET=20000` 耗尽 ⇒ false（静默） | S2（启发式上限） | README §7.2；chain F6 |
| `Sum`/`SumCase` zip | 长度不等静默截断（当前不可达，但无防御） | S3 | unify F11 |
| R2 VSub 嵌套盲区 | 传递 occurs 只跟内层 σ；嵌套时外层 σ 不可见（限制钉 false） | S2/S1 候选 | 已知钉；unify F7 |

**要区分三种「不完备」**：

1. **设计取舍**（with-K 教学定位、严格 η、Any≠Bind）——写在文档里，可接受；
2. **有界防护**（fuel 4096、64 次预算、20k 结构预算）——失败分档诚实，可接受；
3. **回归/死代码/缺失的显然臂**（组合块抢跑、缺 Obj 臂、`mul_succ_left` 的分配律）——**不可接受**，
   它们不是「保守」，而是「实现没做到」或「做了但做错」。

### 3.3 诊断诚实

- **模式路径三档真实生效**：「分支不可达」（Absurd）/「无法判定」（Undecided）/（Fuel 也走无法判定）
  在探针矩阵里可区分；空类型零臂 match 在规范值冲突下恢复接受（R1 修复有效）。
- **结构性缺口**：`UnifyKind` 默认值是 `Absurd`，靠「新失败臂必须 note」的人工纪律。
  Tag bug 已证明这条链的后果：假 Absurd ⇒ 覆盖探测把可达构造子判不可达 ⇒ 静默接受非穷尽 match。
  **这不是某一处 bug，是默认值的选择**；建议改成显式三态（无默认）或让 `Err` 必须携带 kind。
- **普通转换仍折叠三档**：`unify_catch` 把 Absurd/Undecided/Fuel 都映射成 `can't unify`（+ fuel 尾注）。
  这是文档化的，但 README §7.1「`Eq (f1 x) (f2 x)` 报 Undecided」在用户可见层面会误导（实际是 `can't unify`）。
- **重复构造子臂静默接受**（empirical F7）：`match b { case true => zero; case true => succ zero; case false => zero }`
  → Ok，不报「分支不可达」；而通配臂之后的臂会报。同一类「运行时不可达臂」策略不一致，且重复臂的体**会被检查**
  （H4b）。建议统一报不可达，或在 README §4 明写只查通配遮蔽。
- **`loose_string` 的 `Some(e)` 分支忽略 spine**：已登记名带实参时用整条 `e.ty` 比 ⇒ LiteralType vs Pi ⇒
  **假 Absurd**（不是假 Ok）；程序级可达性未证。修法：只在 `sp.is_empty()` 时比 `e.ty`，否则 Undecided。

### 3.4 文档诚实

| 声明 | 实际 | 判定 |
|---|---|---|
| §7.1 #1（三处结构失败记 Undecided） | 三处 + 第 4 处 pending-icit 都 note；臂内无第四处漏点 | **准确**；但组合臂提前 return 会绕过这三处 |
| §7.1 #2 的回归钉「同上」 | 该钉测的是**臂序**，不是 binder 名；真正的 α-等价钉在 `tests/stuck_match_eq_l07.rs:155` | **指错对象** |
| §7.1 #3「由既有 1275 项套件覆盖」 | 没有断言；删掉护栏的变异体上 173 项既有测试**全绿** | **不成立（无钉）** |
| §7.1 #3「6 个降级点」 | 实际 **8 处** `set(true)`（含默认关闭分支）+ 2 处未置位（frcs fuel、Match 重选 None） | **计数不准** |
| §7.2「L08 尚未迁移三档，仍报旧口径」 | L08（到 L12）**参考版**早就有 P3；缺 P3 的是 **L08 孪生** | **把主语读反** |
| §7.6b「quote 顶层 VSub 臂已改回 move」 | HEAD 是 `(*v).clone()`（`Rc<Val>` 深 clone），注释仍写「必须 move」 | **文档/注释/代码三方矛盾** |
| §4 / §1.1「探测与臂内给出同一判定 / 不需要三段代码」 | 探测只跑头方程，臂内还叠加嵌套字段方程；实测「探测可达 / 臂内 Absurd」 | **表述过强**（机制复用成立，判定相同不成立） |
| §8 计数 | lib 70→74/75、v3 117→121+1、parity 97→102；v3/parity 裸命令不可复现 | **过期** |
| §10 孪生偏差 | 漏 P3 三档、规范形捷径、compose、P5 meta 环守卫；预算计数口径不同 | **不完整** |
| 设计稿 §5 `UnifyRes` 形状 | 实现是 `Option<&mut SpecSolve>` 穿参 + acc 就地累积（§9 已注明，正文未改） | **正文与实现矛盾** |
| 设计稿 §9.2「LiteralIntro 臂不存在」 | HEAD 已有该臂（1066） | **过期** |
| case-tree 文档 §5「实验代码 git stash、未进入主干」 | HEAD 同时有 force 侧（默认关）与 unify 侧（**默认开**） | **与代码矛盾** |
| CHAIN-GATE / known-diff / tsv 账本 | 2→4 测试、阈值 0.51→0.52、白名单分类数字全错；账本是 2026-11-25 快照，2026-12 的新函数无行 | **过期（快照诚实披露过，但绿灯证据力下降）** |

> 公允地说：这套文档的**诚实度远高于本仓历史水平**（已知限制、未证项、反事实都写得很细）。
> 问题集中在「修复后未同步的旧口径」和「把 A 层的问题写成 B 层」两类；不是系统性造假。

---

## 4. 发现总表（S1–S4）

### S1（健全性）

| # | 发现 | 状态 | 证据 |
|---|---|---|---|
| S1-1 | 孪生把 Undecided 当不可达 ⇒ 接受非穷尽 match（A1/B1 ref Err/twin Ok） | **已证实**（封存） | chain F1；empirical F11 |
| S1-2 | 组合臂 env 只查长度（修 C0 操作数后成真 S1；反例 g/h） | 潜在（当前被 S2-1 掩盖） | theory F16；unify F3 |
| S1-3 | `frcs` fuel 读点丢精化且不置 `lossy_readback`；清位晚于入口 force | 机制实测 / 端到端未证 | unify F1/F7；empirical F6 |
| S1-4 | `val_mentions_lvl` 扫 Match 捕获 env 与「env 不是值身份」冲突；occurs 失败不 note ⇒ 假 Absurd 可丢覆盖 | 机制成立 / 可达未证 | unify F10；theory F7 |
| S1-5 | 组合臂无 meta 快照，失败尝试的 meta 解残留；Flex scrutinee 可 solve 成 Ok | 推导 / 可达未证 | unify F4 |
| S1-6 | 臂内 meta 解跨臂逃逸（不回滚） | 推导 / 未构造 | theory F17 |
| S1-7 | L08–L12 的规范形捷径**没有** `lossy_readback` 护栏 | 缺失（触发面未证） | chain F8 |

### S2（判定/性能）

| # | 发现 | 状态 |
|---|---|---|
| S2-1 | 组合臂操作数错 ⇒ 死分支 + 抢跑（H7：HEAD Err，关块后 Ok） | **已实测（新回归）** |
| S2-2 | 缺 `(Val::Obj, Val::Obj)` 臂 ⇒ `t.len ≐ t.len` 被拒 | **已实测（可达）** |
| S2-3 | `mul_succ_left` 完备性缺口（fuel 无关；非假 absurd） | **已实测** |
| S2-4 | 自反性破缺（嵌套卡住 match 自比较） | **已实测（已知钉）** |
| S2-5 | 严格 η / 臂序 / 预算 / Any≠Bind 的保守拒绝 | 已验证（取舍或缺口） |
| S2-6 | `loose_string` 忽略 spine ⇒ 假 Absurd（不是假 Ok） | 推导 / 可达未证 |
| S2-7 | R2 VSub 嵌套 occurs 盲区（限制钉 false） | **已复现（P3c）** |

### S3（工程）

- 覆盖探测不回收 impure prim 副作用（mutable_map / 文件 / CheckIssues）；臂循环前不再充值（臂 1 继承探测残余）。
- `head_ty_quote` 缓存键是 `Rc::as_ptr` 且不持有 Rc ⇒ 理论上有地址复用风险（match 实测四形态均 Ok；只影响 `close_ty` 的记账类型）。
- 重复构造子臂静默接受；lib 测试 `distinct_constructors_still_rejected` 实际靠覆盖错误蒙混（弱钉）。
- compose 的 `shift_tm` 无单测；force 侧因 panic 默认关闭而 unify 侧默认开启（不一致）。
- `lvl2ix` release 越界静默 `Ix(0)`；深值 Drop 仍递归（测试用 `ManuallyDrop` 绕开）。

### S4（文档）

- 见 §3.4 的 12 行表；重点是 §7.1 #2/#3、§7.2 L08、§7.6b、§8 计数、§10 偏差、设计稿 §5/§9.2、case-tree 文档 §5、CHAIN-GATE / known-diff / tsv 快照。

---

## 5. 正确性成立的前提清单

设计本身是「有条件正确」的。以下前提任何一条破了，健全性或判定就会改变：

| 前提 | 内容 | 当前由什么维持 | 破了会怎样 |
|---|---|---|---|
| **P0** | `Absurd` 只由「确定无解」产生；其余失败必须 note | **人工纪律**（默认值是 Absurd） | 覆盖义务被静默丢弃（S1）——Tag bug 实证 |
| **P1** | σ 只在当前臂内有效，不逃逸 | 臂边界 Rc 回滚；**meta 不回滚** | 跨臂污染（F17，未证） |
| **P2** | 所有结构消费者都 force | 代码纪律；`force_arg` 例外 | 卡住/误判；`project` 曾是反例 |
| **P3** | occurs 是精确的（至少对可达值不假阳性） | 浅 + 传递 + 预算；**VSub 嵌套盲区** | 假 Absurd ⇒ 丢覆盖（S1 候选） |
| **P4** | 组合规则的 env 同源 + pending 空 + 移位正确 | **只查长度**（C1/C2 未查） | 把不等判等（S1，修操作数后） |
| **P5** | quote 无损，或「读回相同 ⇒ 定义相等」 | `lossy_readback` 局部护栏（不完整） | 把读回相同当证明（S1 候选） |
| **P6** | `unify` 只在同型值上调用 | 调用侧隐式不变量（无类型保证） | SumCase/typ、Obj 等捷径可能误用 |
| **P7** | with-K 定位：不做 without-K 论证 | 文档警示 | 在 K 不成立的模型里可能「证出」不该证的等式；不是当前实现的 bug，是理论定位 |

---

## 6. 产品化最小补丁（按优先级）

1. **lossy 护栏两层**：`frcs` 的 Rigid fuel 分支补 `lossy_readback.set(true)`；把清位/检查提到每个顶层入口
   （`unify_catch` / `unify_indices` / `probe_accessible`，与 `reset_unify_kind` 同点），或直接
   「flag 为 true 时任何 Ok 降级为 Undecided」。补一条回归钉。
2. **组合臂**（二选一）：
   - **删除**（推荐短期）：当前它只降低完备性，删掉后 H7 恢复 Ok，53 例探针其余判定不变；
   - **修对**：C0 操作数=整个对方 Match、C1 `env_eq`（逐槽值，不只长度）、C2 外层 pending 空/等值、
     C3 移位单测、C4 快照回滚；先用 H7 + g/h 反例验收。
3. **补 `(Val::Obj, Val::Obj)` 臂**（同名字段 + spine 逐项）：修复 `t.len ≐ t.len` 自反失败。
4. **`UnifyKind` 去默认**：改成「`Err` 必须携带 kind」或每个 `Err` 点显式 note；至少给新臂加 `debug_assert`。
5. **L08–L12 lossy 护栏 copy-forward**：五层都加字段 + 清位 + 读回检查；或在各层关闭规范形捷径并登记。
6. **孪生**：补 P3 三档（至少覆盖探测的 Undecided ⇒ 可达），否则在 §10 明确「孪生不可作语义 oracle」。
7. **文档同步**：§7.1 #2/#3、§7.2 L08、§7.6b、§8 计数、§10 偏差、设计稿 §5/§9.2、case-tree §5、
   CHAIN-GATE/known-diff/tsv 重生成。
8. **`mul_succ_left`**（大工程）：case-tree 规范化（分配律 + 规范形）先在 L07 单层做，用 msl 验收，再逐层镜像；
   在此之前 prelude 仍是 0/35，不要说「L07 完备性够用」。

---

## 7. 结论

**L07 的设计是否正确？**

- **作为「依赖模式匹配的精化机制」——正确。** specialization-by-unification 的规则写对了，
  显式替换把旧实现的槽位错位 bug 族按构造排除，读点 force + 槽位纪律 + 三档诊断是一个自洽的工程化。
- **作为「一个判等器」——不完备，且有新回归。** `mul_succ_left`、自反性、Obj 自相等、严格 η、预算、
  臂序——这些不是「保守」两个字能打发的，它们决定了 prelude 装不起来、合法证明被拒。
- **作为「一个健全的检查器」——参考版尚未破，但护栏有洞。** 4 个 S1 候选里，最危险的不是「循环 σ」，
  而是 **lossy 护栏 + 组合规则前提 + 默认 Absurd + meta 逃逸**；其中组合规则的设计前提本身就是错的。
- **作为「双引擎」——不成立。** 孪生已证实接受非穷尽 match；把 parity 绿灯当语义保证是误读。
- **作为「文档」——诚实但过期。** 修完 §3.4 的 12 条，才配得上「README 即契约」。

**一句话**：**骨架对、判定弱、护栏有洞、孪生不健全、文档要回写。**
可以当 with-K 教学检查器；不能当证明助手；不能把孪生当 oracle；产品化前按 §6 的 1–5 先堵。

---

## 8. 证据索引与复跑

- 理论规则、T1–T5、F6–F20、T-compose：**[01-theory-derivation.md](01-theory-derivation.md)**
- unify 分支表、4 条假 Ok 候选、Obj 臂、lossy 缺口：**[02-unify-audit.md](02-unify-audit.md)**
- bind_count 不变式、探测/臂差异、subst_cxt、覆盖四档：**[03-match-audit.md](03-match-audit.md)**
- 53 例探针矩阵、套件基线、22 条文档断言、变异实验：**[04-empirical.md](04-empirical.md)**
- 孪生分裂、L08–L12、诚实清单、门禁：**[05-chain-honesty.md](05-chain-honesty.md)**

复跑（主 crate）：

    cargo test --lib L07_sum_type
    cargo test --features l07-twin --test l07_fast_parity
    cargo test --features twins --test l07_blackbox_v3
    cargo test --test chain_inheritance
    cargo test --test l07_mul_succ_left_repro

关键反例入口（已在各分报告附录，源码可复现）：

- H7 组合臂抢跑：`idm (idm k) ≐ idm k`（关块 Err→Ok）。
- g/h 组合 env 不同源：`g b x`（语义 x）vs `h b (succ x)`（语义 succ x）。
- A1/B1 孪生非穷尽：`Tag (f2 x)` 只写 `case c2`。
- `t.len ≐ t.len` 自反失败（缺 Obj 臂）。
- `mul_succ_left`：L07–L12 Err / L13 Ok。

---

## 9. 未证清单（诚实）

1. lossy 护栏的**端到端**假 Ok（只做到 force 级白盒；进入捷径时 fuel 已 0 不可能，需 quote 中途烧到 0）。
2. 组合臂在 `VSub(Match)` / 未解 Flex scrutinee 下的**可达性**（只给推导与窗口）。
3. `val_mentions_lvl` 假阳性导致假 Absurd 的**程序级**可达性（需要「分支体从不引用的 env 槽含目标层级」）。
4. F17 臂内 meta 解**实际**改变判定的反例（未构造；只给回滚补丁）。
5. `head_ty_quote` 地址复用的**实际**误命中（match 的四形态全 Ok；只影响 `close_ty` 记账，难黑盒观测）。
6. `lvl2ix` release 越界降级（debug 会断言；未跑 release 深 η）。
7. L08–L12 lossy 护栏的**触发面**（只证明缺失，未构造反例）。
8. L09–L12 的 parity 计数（只跑了 L08 119 与 L07 102；其余因锁竞争/时间未跑）。
9. 组合臂修复后的完整验收（H7 + msl + parity + 五层 copy-forward）。

---

## 10. 团队分工

| 成员 | 任务 | 报告 |
|---|---|---|
| lead | 立题、分工、交叉验证、终稿 | 本文件 |
| theory | 规则系统、T1–T5、F6–F20、T-compose | [01-theory-derivation.md](01-theory-derivation.md) |
| unify | unify 分支表、假 Ok 候选、Subst/struct_eq、Obj 臂 | [02-unify-audit.md](02-unify-audit.md) |
| match | 模式编译、bind_count、覆盖、subst_cxt、重锚 | [03-match-audit.md](03-match-audit.md) |
| empirical | 53 例探针、套件基线、变异实验、文档断言 | [04-empirical.md](04-empirical.md) |
| chain | 孪生 parity、L08–L12、诚实清单、门禁 | [05-chain-honesty.md](05-chain-honesty.md) |

> 本报告的所有 S1 候选都保留了「机制 / 可达性 / 最小补丁 / 回归钉」四个字段；没有把 [未证] 写成结论。
> 探针已全部删除，`src/**` 与既有 `tests/**` 零改动，未 commit。
