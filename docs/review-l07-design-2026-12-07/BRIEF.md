# L07 设计正确性推导 · 团队简报（2026-12-07）

## 0. 任务

对 `src/L07_sum_type`（和类型 + 依赖模式匹配）的**设计**做一次从理论到代码到实测的
正确性推导，回答四件事：

1. **设计自身是否可推导**：把 L07 的精化机制（specialization by unification + 显式替换
   `Subst`/`Val::VSub` + 卡住 match 作为中性值 + 覆盖/可达三档）写成推理规则与证明义务，
   检查它是否自洽、关键定理是否成立（若不能证明，给出反例或缺失前提）。
2. **健全性**（soundness）：被接受的程序是否存在「本应拒绝」的情形？尤其：
   循环替换（occurs 不传递）、卡住 match 判等、`Absurd`/不可达判定、覆盖性、
   `struct_eq` 快路径、quote 有损读回、宽松字符串合一。
3. **完备性/诚实性**（completeness & honesty）：该拒绝的确实以「拒绝」而非「假装矛盾」
   出现？README §7 的已知限制是否**准确**、边界是否被测试钉住、有没有未登记的缺口。
4. **结论**：L07 的设计在什么前提下正确、在哪些点上只是「保守不完备」、哪些是真实缺陷；
   给出分级（S1 健全性 / S2 判定或性能 / S3 工程 / S4 文档）与建议。

> 这不是一次普通 code review：**先推导、后对码、再实测**。每条结论必须能说清
> 「为什么它不可能再错」或「它为什么现在会错、错成什么样」。

## 1. 对象与事实锚点

- 参考版：`src/L07_sum_type/{mod,unification,pattern_match,elaboration,cxt,struct_eq}.rs`
- 性能孪生：`src/L07_sum_type/bump_spine_iter/`（默认封印，`--features twins` 构建）
- 设计文档：`docs/l07-dpm-refactor-design.md`、`src/L07_sum_type/README.md` §1/§4/§5/§7
- 历史评审：`docs/compare-l07-vs-dpm/{FINAL,L07-RISKS}.md`、
  `docs/archive/review-l07-hardening-2026-11-08/FINAL.md`
- 近期未完成：`docs/l07-stuck-match-case-tree-composition.md`、
  `docs/case-tree-normalization-design.md`（`mul_succ_left` 因卡住 match 判等不完备而失败）
- 最近修复（2026-12-05，07-§7.1）：Match×Match 慢路径三处结构失败改记 `Undecided`；
  模式比较改 `PatternDetail::alpha_eq`；`lossy_readback` 6 个降级点补 `set(true)`。
  **本轮必须独立复核这三条是否真修、是否有反例。**

## 2. 方法与证据分级

每个结论标注证据等级：

- **[推导]** 从规则/定义推出，给出前提与步骤；
- **[读码]** `文件:行` 逐点对照（引用当前 HEAD 的行号）；
- **[实测]** 真跑过（贴命令 + 输出关键行 + 耗时）；探针源码附在报告附录。
- **[未证]** 只提出假设，未构造反例——必须显式标出，不许写成结论。

判据：宁可少结论，不许把「没验证」写成「已证明」；凡是文件里已写过的说法，
不能只引用，要有独立证据（代码行/运行结果/推导）。

## 3. 分工与文件所有权（写作用域互斥）

| 角色 | 任务 | 只写这个文件 |
|---|---|---|
| theory | T1 理论推导：规则、义务、定理与反例 | `01-theory-derivation.md` |
| unify | T2 合一器/替换/struct_eq 审计 | `02-unify-audit.md` |
| match | T3 模式编译/覆盖/上下文审计 | `03-match-audit.md` |
| empirical | T4 反例构造 + 套件基线 + 文档断言实测 | `04-empirical.md` |
| chain | T5 孪生 parity、L08–L12 外传、诚实清单核对 | `05-chain-honesty.md` |
| lead | T6 终稿 | `FINAL.md` |

## 4. 红线

- **不改** `src/**`、不改既有测试、不 git commit/push。
- 临时探针放 `tests/review_<你的名字>_probe.rs`（唯一文件名），跑完**必须删除**，
  在报告附录给出源码与关键输出；如确实需要保留，先报告 Lead。
- 不并行跑重型 `cargo` 构建超过必要：先 `cargo test --lib L07_sum_type` 热身；
  套件命令见各任务卡。遇到 `target` 锁冲突就重试，不要 kill 别人的 cargo。
- 所有写文件只落在 `docs/review-l07-design-2026-12-07/` 下（`FINAL.md` 仅 Lead）。

## 5. 报告格式（每个任务卡）

```markdown
# <标题>
## 0. 结论摘要（<= 10 行，含最终判定）
## 1. 推导/审计范围与方法
## 2. 逐条发现
### F<n> <一句话>  [级别] [证据等级]
- 主张：
- 推导/代码锚点：
- 反例或实测：
- 判定：成立/不成立/未证
- 建议：
## 3. 已验证为好的部分（避免误伤）
## 4. 未能验证 / 后续
## 附录：探针源码与输出
```

## 6. 共享约定

- 「正确」分四档：**语义健全**（不会接受坏程序）≠ **判定精确**（该接受就接受）≠
  **诊断诚实**（判不出不伪装成矛盾）≠ **文档诚实**。结论必须分档陈述，禁止一句话概括。
- 对 with-K 的定位：L07 是 with-K 教学检查器（README §7.3）；不要把「with-K 本身」
  当 bug，但要检查「代码是否真的按 with-K 语义执行」，以及 without-K 安全论证的缺失
  是否被文档准确描述。
- 判定口径：`Absurd`（确定矛盾）/ `Undecided`（判不出）/ `Fuel`（预算耗尽）三档；
  覆盖义务：`Absurd` 不计，`Undecided`/`Fuel` 按可达计。
