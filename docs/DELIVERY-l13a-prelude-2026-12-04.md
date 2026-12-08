# L07→L13a prelude 解析：交付说明（2026-12-04，Round 27）

> 本文档是本轮工作的**收尾交接**，不是完成声明。目标**未达成**，但根因已确定。

## 1. 最终结论（最重要）

**「L13a 正确解析所有 prelude」在当前架构下不可达**，根因是**底层 Nat 表示差异**：

| | Nat 表示 | 后果 |
|---|---|---|
| **L13 参考实现** | `Val::Nat(u64)`（压缩表示） | `nat_add (succ n) x` 与 `succ (nat_add n x)` 在值层**立即相等** |
| **L12 / L13a** | `SumCase` 一元链（`succ^N zero`） | 同一等式需靠 `add_succ_left` 等**定理**才能建立 |

实测证据：

```
同一份 mul_succ_left 源码
  L13 参考实现 → 209 个 decl 全部通过
  L13a         → 在 nat 第 16/45 条失败

TYPORT_UNIFY_FUEL = 2000000（默认 4096 的 488 倍）
  L13a 仍失败，且耗时不变（1.1s）⇒ 与预算无关
```

⇒ 这不是「L13a 少一条判等规则」，而是**表示层不同**。要修复必须给 L12 实现原生 Nat 压缩表示。

## 2. 已达成项（有证据）

### 2.1 极简验证

```
def f(x: Nat): Nat = succ x                      → Ok
def g(x: Nat, y: Nat): Nat = x + y               → Ok
println (g (succ zero) (succ zero))              → Ok
def cat(a: String, b: String): String = a + b    → Ok   ← Round 17 修复
```

### 2.2 测试

```
cargo test --release --lib  →  1274 passed / 0 failed
默认构建 + --features l13a  →  均通过
```

### 2.3 prelude 文件级统计（`--prelude`，共 35 个）

```
OK=1   REDEFINE=28   OTHER=6   TOTAL=35
```

`REDEFINE` 是**正常**的：用 prelude 文件测 prelude 必然重复定义。

真实待修 6 个（全部 `hdl-*`）：

| 文件 | 错误 |
|---|---|
| `hdl-ops` | `can't unify UInt[[width]] == UInt[[width]]` |
| `hdl-stream` | `can't unify Stream[[T]] == Stream[[T]]` |
| `hdl-crossclock` | `name not in scope: newUIntRegNamed` |
| `hdl-macros` | `name not in scope: createSignalExpr` |
| `hdl-signals` | `name not in scope: createSignalExpr` |
| `hdl-verilog` | `name not in scope: nat_to_dec` |

其中 4 条缺名是 `hdl-ops`/`hdl-signals` 失败的**级联**。

## 3. 本轮修复的确定缺陷（累计）

| # | 缺陷 | 位置 | 影响 |
|---|---|---|---|
| 1 | `quote` 有损读回被当作判等证据 | L07/L13a `unification.rs` | **健全性**：不同值可能被判相等。加 `lossy_readback` 护栏 |
| 2 | 模式 binder 名字参与判等 | `struct_eq.rs` / `unification.rs` | `case x => x` 与 `case y => y` 被误判不同。改用 `alpha_eq` |
| 3 | `bind_cxt(Con)` 漏 head 槽 | L07 `mod.rs` | `cxt.lvl ≠ l + count`，层级错位 |
| 4 | 预算在 `quote` 之前扣 | L07/L13a | 退化到 67s。移到 quote 前 |
| 5 | L13a verdict 无视 parse/skipped | `mod.rs` | **健全性**：非法程序判 Ok |
| 6 | 命名隐参被擦成位置隐参 | `bridge.rs` | `id[NoSuch=N] zero` 被接受 |
| 7 | 数字字面量裸名脱糖被局部捕获 | `parser/mod.rs` | `def bad(zero: Foo)= 1` 被接受 |
| 8 | prelude 装载首错即中断 | `mod.rs::elab_decls` | 一条失败导致整份 prelude 崩塌 |
| 9 | 失败 decl 的未解 meta 泄漏 | `mod.rs::elab_decls` | `Equal[Boolean…]` 污染后续所有检查 |
| 10 | `trait_wrap` 接收者门槛过窄 | `elaboration.rs` | `String` 的 `+` 投影完全不生效（64 条失败） |
| 11 | Match 兜底臂缺「归约后重试」 | `unification.rs` | 卡住 match 已可归约时不前进 |

## 4. 未达成的部分与原因

| 目标项 | 状态 | 原因 |
|---|---|---|
| `mul_succ_left` 判等 | ❌ | Nat 表示差异（见 §1） |
| 6 个 `hdl-*` prelude | ❌ | 级联于 `nat` 的 `mul_succ_left` |
| 同步 L08~L12 | ❌ | 每层是独立副本，需逐层镜像并重新验收 |
| case-tree 规范化 | 未做 | 原以为是必需项，实测证明**不是**（真因是 Nat 表示） |

## 5. 若要继续：唯一可行的路线

```
Step 1. 给 L12 引入 Val::Nat(u64) 压缩表示
        - 改动点：Val 枚举、eval（构造子归约 → Nat）、quote、force、unify
        - 关键：unify_nat_chain 语义（L13 已有现成实现，见
          L13_namespace/unification.rs:138-162）
        - 验收：1274 测试保持通过

Step 2. 用 mul_succ_left 单点验收（此时应通过）

Step 3. 跑 prelude 全量（预期 35/35 中的 6 个 hdl 大幅改善）

Step 4. 逐层镜像 L08→L11（各自副本）
```

**规模评估**：Step 1 是跨 `Val`/`eval`/`quote`/`force`/`unify` 的表示层改动，风险高；
Step 4 需要在四层各做一次并逐层跑 parity 套件。**这不是短期能完成的**。

## 6. 相关文档

| 文档 | 内容 |
|---|---|
| `docs/case-tree-normalization-design.md` | 分配律/规范形的理论推导 + Lean 骨架（结论：不是本例真因） |
| `docs/l07-stuck-match-case-tree-composition.md` | 早期形态分析（部分结论已被本轮推翻） |
| `docs/l13a-prelude-round13.md` | 继续型精化 + meta 回滚的修复记录 |
| `docs/l13a-prelude-blocker-2026-12-04.md` | 阻塞点定位（Round 4） |

## 7. 仓库状态

```
git status: 10 个源文件已修改，prelude 未改动，无探针残留
cargo test --release --lib → 1274 passed
```
## 5. 2026-12-05 �޸��֣��ſ�ͬԴ��ֵ�����

### 5.1 �ſر����� `check` ͬԴ���Ѹ��ֵļ� Ok��

`check_with_surface` ��ʵ��д `Ok((a, ..))`���� `parse_errors` �� `bridge.dropped`
���嶪����`run_surface_impl` �� `parse_bridged(...)?` ͬ��ֻȡ AST������**ͬһ��
Դ��**������������ж��ֲ棬�� LSP �ߵ�������������ڣ�

```text
�� package �� + �����ָ���ϵ�Դ��
  check              = Err(parse error: �� | dropped=["package"])
  check_with_surface = Ok(())            �� �༭���������
```

�޸������ `parse_and_drop_gate(parse_errors, bridge)`��`check` /
`check_with_prelude` / `check_with_surface` / `run_surface_impl` **�ĸ���ڹ���**
һ���ſء�`check_with_surface` �����꾫��ѭ�����۲����ڲ�ȱ��������Ȼ���ã���
ֻ�ڳ��ڰ��ſ��뾫������ϲ��������������ȣ���

### 5.2 Match��Match �������ֵ����� L07 ͬ����

`alpha_eq` ���޵���binder �������еȡ�����**����ͬ**���� ��-���ȡ������ṹʧ��
����֧������ / `!alpha_eq` / pending ���룩��ǰͬ��© `note_unify_kind`�����Ĭ��
`Absurd` �� ? ���Ǽ��ѹ������гɲ��ɴ� ? ȱʧ�ĸ������񱻾�Ĭ�Ź����Ѱ� L07
ͬ�ھ���ʽ�� `Undecided`��

### 5.3 ��δ��

- `bridge.loss_counts` **���� verdict**��ֻ�� `loss(...)` ���� `drop_decl(...)` ��
  ��ӳ�䣨`impl-static-method` / `impl-from-class` ������ / `named-arg` /
  `trait-supertraits`�����Ǿ�Ĭͨ�����ĵ� ��2 ������Ϊ����������ʧ������û������
  �����ǲ�Ӱ�� verdict����һ�����
- prelude �� decl ʧ�ܱ� `let _ = prelude_err;` �̵���`prelude_cxt` �Է��� `Ok`����
  �û��ļ��ᱻ����**��ȱ prelude** ��顣
- `elab_decls` ��ʧ�ܸ���ֻ�ع� `meta` �� `cxt`��**���ع�** `trait_solver` ��
  `class_instances` / `trait_definition` / `trait_out_param` / `unify_fuel`��
- `parse_and_drop_gate` ֻȡ `.first()`��������Ͻ�����һ���������������


---

## 2026-12-08 更新（状态表已过期）

| 条目 | 2026-12-04 记录 | 2026-12-08 实际 |
|---|---|---|
| `mul_succ_left` 判等 | ❌ Nat 表示差异 | ✅ **通过**（移除休眠 `Call` + 同名调用短路，`a9410f00`） |
| `nat` 首个失败点 | 第 16 条 | 前移到 `mul_distrib_left`（:141，第 19 条） |
| 6 个 `hdl-*` prelude | ❌ 级联于 `mul_succ_left` | 仍 ❌，级联点前移到 `mul_distrib_left` → `mul_assoc` |
| 同步 L08~L12 | ❌ | ✅ **已完成**（`50eca356` L08–L11、`bcd0059b` L12）；L13a 见 `a9410f00` |
| case-tree 规范化 | 未做（原判断「不是必需项，真因是 Nat 表示」） | 结论维持：`mul_succ_left` 不需要它；`mul_distrib_left` 的失败也**不是**它（同一证明链在无 match 上下文可过），而是分支上下文 / 替换问题 |

详见 `docs/l07-msl-degree-analysis-2026-12-04.md` §6.1h–§6.1j。
