# 03 · 模式编译与覆盖性审计（T3 / match）
> 审计对象：src/L07_sum_type（参考版，HEAD 06f3ac29）。审计者：match（独立 agent）。
> 证据等级：[推导] / [读码] / [实测] / [未证]；级别：S1 健全性 / S2 判定或性能 / S3 工程 / S4 文档。

## 0. 结论摘要（10 行）

1. **bind_count 三方不变式成立**：编译期 walk 绑槽数 = 运行时 eval_aux prepend 次数 = PatternDetail::bind_count，按构造归纳成立；docs/l07-stuck-match-case-tree-composition.md §4 的「未钉死」可以关闭（不是 L07_COMPOSE panic 的原因）。
2. **覆盖性判定四档**：语义健全＝**条件成立**（前提：探针不会把可达构造子判 Absurd；T2 的 σ/合一健全性）；判定精确＝**保守不完备**；诊断诚实＝**模式路径成立、探测路径有一处口径不对称**；文档诚实＝**两处表述过强**。
3. **probe_accessible 与臂内方程不是「同一判定」**：两者共用同一个 unify_indices 与三档映射，但输入不同——探测只有头部索引方程，臂内还叠加嵌套字段模式方程。可复现的分裂方向是「探测可达 / 臂内 Absurd」（P6），对健全性安全、对完备性保守。
4. **Lead 的 head_ty_quote 缓存键假设不成立**（不是活性缺陷）：eval(Tm::Sum) 每次实例化都新建 Rc（mod.rs:1848-1854），不同索引实例的 cases 指针必不同；同指针只可能是同一实例（内容相同、层级相同）。P2 四种嵌套同 enum + 洞形态全部通过。
5. **头部精化的浅 occurs 守卫在良型程序里几乎不可触发**（构造子值 typ = 被匹配值自己的类型，类型不能引用自己的主语；datas 全是 fresh rigid）；链式环由后续 unify 的 shallow+transitive occurs 兜住。
6. **但 transitive occurs 的 VSub 盲区（R2）使「链式环已完全挡住」不能成立**：头部精化用 wrap_sub 存解（pattern_match.rs:812），lookup_hit 再包一层会形成嵌套 VSub——正是 R2 漏检的形状；P7 复现该盲区。[未证] 能否从源程序走到该形状（推导给出不可能性论证的主要障碍，但未穷尽）。
7. **subst_cxt 逐字段正确**：env/names 包裹是分支体可见精化的必要充分条件；lvl/locals/pruning/decl 不动各有硬理由（lvl=env 长度=quote 基准；locals 是绑定期 Tm，改动反而破坏 close_ty 的作用域；pruning 只存 icit；decl 是闭值）。漏包 env/names 只会丢完备性（好程序被拒），不会多接受。
8. **期望类型重锚语义等价，有损时只会更弱**：quote→eval 是布局归一（让 struct_eq 快路径命中）；force/quote 降级时得到的是「未归约/过期」类型，只能造成误拒；重锚不检查 lossy_readback，属诊断改进项。
9. **覆盖探测的三个工程副作用**：探测不回收可变态 prim 副作用（mutable_map/file IO/CheckIssues）；compile 只在探测前充值一次燃料、探测逐 ctor 充值但臂不再充值（臂 1 可能继承探测残余）；scratch 层级与真槽层级的「Pi 绑定器 = scratch[0]」数值碰撞只让探测更宽松（方向安全，完整反例未证）。
10. **最强可执行证据**：cargo test --lib L07_sum_type → 74 passed/0 failed（2.33s）；临时探针 8 项 + 套内 74 项 → 82 passed/0 failed（3.15s），跑完已删除。

## 1. 审计范围与方法

- 对象：pattern_match.rs 全文（927 行，比任务卡说的 761 行多出的部分是 2026-12 的性能/分档改动）；elaboration.rs 的 check/match 臂（156-161）、enum/ctor 注册（350-497）、check_ctor_wf（508-560）；cxt.rs 的 bind/new_binder/define/subst_cxt/bind_slots/decl_insert；mod.rs 的 PatternDetail/PosCover/Subst/force/frcs/eval/quote；unification.rs 的 unify 入口、rigid-solve 双臂、Match×Match 全臂；README §1/§4/§7；docs/l07-stuck-match-case-tree-composition.md §4。
- 方法：先按「规则—义务—代码」对码（每条结论给 file:line），再用 tests/review_match_probe.rs 的 8 个探针实测（#[path] 直编 L07 层，pub(crate) 可见；跑完删除）。探针 P1/P1b/P7 为内部结构/内部 API 级，P2–P6 为源码级黑盒。
- 判定口径沿用 BRIEF §6：Absurd 不计覆盖；Undecided/Fuel 按可达计。

## 2. 逐条发现

### F1 bind_count ≡ walk 绑槽数 ≡ eval_aux prepend 次数：成立  [S2 收口 / 正向] [推导+读码+实测]

- 主张：对任何被 walk/walk_con 成功走查的模式 p，三者相等且同序：
  (a) walk/walk_con 在 cxt 上绑定的槽数（cxt.lvl 增量）；
  (b) 运行时 eval_aux 对同一模式族实际 prepend 的次数；
  (c) PatternDetail::bind_count(p)（mod.rs:298-304）。
- 推导（结构归纳，p 的三种形态）：
  1. Any：walk 的 Any 臂绑 1 槽（pattern_match.rs:519-528）；运行时 eval_aux_arm 的 Any/Bind 臂 prepend 1（pattern_match.rs:856）；bind_count(Any)=1。
  2. Bind：walk_con 在「非和类型头」或「名字不是该类型构造子」两处绑 1 槽（pattern_match.rs:555-573, 580-597）；运行时 Bind 臂 prepend 1（856）；bind_count=1。
  3. Con：walk_con 入口先绑 head 槽 1 个（623-629），然后按构造子 Pi 链逐个绑定器处理：枚举隐式参数用头部 Sum 实参实例化、**不产生槽也不产生 detail**（642-652）；其余绑定器恰产生 1 槽 + 1 detail（None→Any、Any→Any、Con-ctor→递归子 walk_con、非 ctor 带子模式=报错、Bind→Bind：679-749）。若子模式是 ctor，则槽由子 walk_con 的 head 槽承担（724）。故 (a)=1+Σ(a_sub)，(c)=1+Σ(c_sub)，(b)=1+Σ(b_sub)（运行时先 prepend head，再对 datas 逐槽 zip 子模式递归：877-883）。归纳假设即得。
  4. 一致性的另外两根支柱：运行时 SumCase 的 datas 恰好是构造子的用户绑定器（elaboration.rs:448-464 的 body datas = binders；λ 链 = 枚举隐式 ++ binders，隐式不进 datas），与 walk_con 的 details/ctor_datas 一一对应（751-753）；编译期 opts 顺序 = 运行时 zip 顺序 = 用户书写顺序。
- 反例或实测：P1 用独立转写的 eval_aux prepend 模型对 7 个手写模式（含零元、多字段、嵌套、隐式通配、200 层深链）逐点相等；P1b 用源码级 3 层嵌套 cons 模式在运行时读取最内层 binder，输出与预期逐字节一致；套内既有 bind_count_matches_bind_cxt_slots（tests.rs:75-104）覆盖 bind_cxt 一侧。
- 判定：成立。残余边界（良型下不可达的防御分支）：eval_aux 的 Con 臂在 !in_type 时退回「变量模式」只 prepend 1（885-891），但 bind_count(Con)=1+Σsubs，若该分支被良型值触发会读偏 Σsubs 个槽；另一处 subs.len()!=datas.len() 直接不命中（871-873）。二者都只在类型健全性被破坏时才可达 [推导]。
- 建议：把该不变式写回 docs/l07-stuck-match-case-tree-composition.md §4（关闭疑点）；对 !in_type 分支加 debug_assert（或删除，改为明确不变量检查）。
- 对 L07_COMPOSE 的含义：§4 的残留疑点「p1.bind_count 是否与臂体槽数一致」在此关闭；因此该 WIP 的 unbound de Bruijn panic 不能归因于槽数少算一槽，应继续查 compose_case_trees 的层级/env 处理（force 侧默认关闭，unify 侧另有 Lead/empirical 的独立发现，见 F10）。

### F2 探测可达性与臂内可达性不是同一判定；分裂方向安全  [S2] [读码+实测]

- 主张：README §4 末（268-273）「探测一次算出可达集，臂内方程给出同一判定」与 §1.1「可达性、覆盖性、精化由同一套机制给出，不需要三段各自的代码」在「机制复用」意义上成立，在「判定相同」意义上不成立：probe_accessible 只跑头部 Sum 参数 ≟ 构造子返回 Sum 参数（pattern_match.rs:446-452），不知道用户模式的嵌套字段；臂内还额外跑每个嵌套 Con 字段的子特化方程（724 的递归 walk_con → 785）。因此完全存在「顶层探测说可达、臂内整臂 Absurd」的形态。
- 推导/代码锚点：probe_accessible 381-459（无任何子模式信息，参数只有 head_sum/ctor/init_sub/base_solvable）；arm 的 walk_con 543-817（Pi 链 + 递归 + 末尾 unify_indices）；compile 的嵌套位置记账 714-722 与结算 331-364 也只在「臂内成功」后才存在。
- 反例或实测（P6，已运行）：
  enum Vec；enum Box (k: Nat) { box [n: Nat] (v: Vec[Nat] zero) -> Box n }；
  def f (k: Nat, b: Box k) : Nat = match b { case box(cons(x, xs)) => zero }
  探针输出：分支不可达：模式 box(cons(x, xs)) 与被匹配类型不相容（臂内：字段 v 的嵌套方程 zero ≟ succ l 结构冲突）；错误里**没有**「缺少构造子」——顶层探测认为 box 可达、且该臂头部覆盖了 box，故不产生覆盖义务。二者同时成立但判定来源不同。
- 安全方向：这一形态只造成「探测可达 ⊃ 臂可达」，不会造成「探测不可达而臂可达」⇒ 不会静默漏覆盖义务（前提见 F11）。
- 建议：README 改成「探测判定的是构造子在索引族中的存在性（头方程）；臂内可达性在其上叠加字段模式方程；两者共用同一套合一机制与三档失败分类」，并把 P6 作为文档示例；此处属 S4 文档精度，不是代码缺陷。

### F3 Lead 假设：head_ty_quote 缓存键跨嵌套同 enum 命中——不成立  [S3 收口] [读码+实测]

- 主张：缓存键 Rc::as_ptr(cases)（pattern_match.rs:612）不会把不同索引实例认成同一实例；因此嵌套同 enum 字段不会拿到外层 head_ty 的 a_quote。前提「同一 enum 的所有实例化共享同一 cases Rc」是错的。
- 推导/代码锚点：
  1. cases 来自 forced_head 的 Val::Sum（575-578）。Val::Sum 的第三域是 Rc<Vec<Span<SmolStr>>>（mod.rs:500-510）。
  2. eval(Tm::Sum) 每次求值都 Rc::new(cases.clone())（mod.rs:1835-1854，尤其 1853）——即按实例分配新 Rc，而不是克隆既有 Rc。参数化 enum 的每个实例（Vec[Nat] zero、Vec[Nat] (succ n)）都是「枚举 λ 体的一次求值」：外层 scrut_ty 在 def 类型检查时求值；嵌套字段类型由 walk_con 里 closure_apply 构造子望远镜得到（pattern_match.rs:643、753），每个 arm、每个嵌套层各自求值一次 ⇒ 指针必不同。
  3. 指针相同的来源只有两类：(i) 同一个 Val 的 clone（例如逐臂传入的同一个 scrut_ty：缓存设计的本意，内容与层级都相同）；(ii) frcs 对同一实例的重建（mod.rs:1410-1432 共享 cases，params 可被 σ 精化）——但精化副本只会作为「同一个头部值」在同一 walk_con 位置被再次传入，不会摇身变成某个嵌套字段的 head_ty。
  4. 唯一「同 Rc 但跨实例」的形态是无参数 enum：decl 条目直接存一个 Val::Sum，所有使用点 clone 它（同指针）；但其 quoted Tm 是封闭的（无参数 ⇒ 无自由层），任何层级引用都相同 ⇒ 命中无害。
- 反例或实测（P2，全部 Ok）：(a) Vec[Nat] 2 上 cons(x, cons(y, ys)) + 分支体洞；(b) 同形态 + 洞被应用（强制走 meta spine/prune/close_ty）；(c) 无参数递归 enum L + cons(cons(h)) + 洞（这是缓存真会命中的方向）；(d) 外层 binder n 参与的 Vec[Nat] (succ (succ n)) + 洞。四者均无 panic、无错误。
- 残余风险（诚实）：即使 a_quote 错了也**很难被黑盒观测**——a_quote 只被 close_ty 消费（cxt.bind 408 → Locals::Bind；fresh_meta 1047-1051 → close_ty syntax.rs:31-41），错但封闭的类型只会静默改变 meta 的记账类型（供 prune_ty/lams/rename/显示用），不会被重新类型检查；若错值的自由索引下标小于占位层级只会「指向更外层绑定器」（不 panic），更大才会 panic（本形态不会）。因此本结论依赖上面的指针论证（[读码]），不是仅凭 P2 通过 [未证 用于黑盒反证]。
- 附带发现（S4）：同一 Compiler 内 a_quote 对 σ 的精度不一致——walk 的 Any 臂（523）与 walk_con 的两处 Bind 回退（568、592）用未包裹的 quote(head_ty)，而 None/Any 子模式用 wrap_sub(σ, dom) 再 quote（682-698）。二者都定义相等（σ 是定义等式），只影响显示/prune 精度，不是健全性。

### F4 头部精化：构造正确、守卫在良型下近真空、链式环由后续 occurs 兜底但 R2 盲区未封死  [S2] [推导+读码+实测]

- 主张：头部精化的写入值构造正确（typ=头部 Sum、datas=模式变量、顺序同 details）；无条件精化的四条守卫中浅 occurs 在良型程序里几乎不可触发；精化自己不会直接造环；两跳环依赖后续 unify 的 shallow+transitive occurs——但 transitive occurs 的 VSub 盲区（R2）使「环完全不可能」不成立，而头部精化的 wrap_sub 恰好增大该盲区的暴露面。
- 推导/代码锚点：
  1. 写入：若 force(σ, head_val) 是 bare Rigid(x)、x < cxt.lvl、x ∈ solvable、σ 未解 x、且 val_mentions_lvl(ctor_val, x) 为假，则 σ := (x ↦ wrap_sub(σ, ctor_val))（803-815）。ctor_val.typ = head_sum（构造子返回类型与头部索引在 σ 下定义相等，方程已保证）；datas = ctor_datas，每个用户绑定器一个 fresh rigid，顺序与 details 相同（752）；整体再 wrap_sub 一次，使嵌套方程的解经 frcs 的组合链对 datas 可见（1351-1354/1434-1449）。
  2. 浅 occurs 的近真空性：x 是被匹配值本身，ctor_val.typ 是它的类型——良型语法里一个项的类型不能引用该主语（自引用会循环），datas 全是比 x 新的 fresh rigid，故 val_mentions_lvl 在良型下恒假 [推导]。保留它是防御性守卫。
  3. 链式环的不可构造性论证（主要障碍）：需存在某方程把某个头部显式索引值 z 解成含字段绑定器 u 的值（这是唯一能把 u 放进 σ 的方程位置），同时 u 的精化类型必须提到 z（环的另一条边）。但 (i) 构造子的字段类型只能引用枚举的隐式参数值和更早的望远镜绑定器，不能引用枚举的显式索引（check_ctor_wf 在 elaboration.rs:547-559 还强制返回 Sum 的隐式参数位必须是望远镜内的 bare rigid）；(ii) 因此父层的隐式参数方程只能是变量≟变量，产生不了含 u 的解；(iii) 显式索引方程可以把 z 解成含 u 的值，但字段类型里出现过的头部值都已被 σ 强制过，z 若出现在字段类型里就是**语法出现**——同一次 unify 的 shallow occurs（980-982/1006-1008）直接命中；若 z 只是经一个变量间接出现，则那条间接链仍要在更早的方程里建立，而更早的方程同样受 (i)(ii) 限制。
  4. 两跳环的兜底：unify 的两个 rigid-solve 臂都有传递 occurs（987-994/1009-1016），occurs_transitive 会沿 σ 跟随 Rigid、扫描 SumCase 的 typ/datas、闭包 env、Match 的 scrutinee/env/pending（mod.rs:640-692）。
  5. R2 盲区：occurs_transitive 的 VSub 臂只把内层 s2 传给递归（mod.rs:686，文档见 tests.rs:160-203），外层 σ 的后续解不可见。头部精化的解是 VSub(ctor_val, σ_at_refine)（812），lookup_hit 命中时若该值「提到已解层级」会再包一层（mod.rs:565-578 的 mentions_level 对 VSub 恒真）⇒ 形如 VSub(VSub(ctor_val, σ1), σ2)。当环的另一条边落在 σ2 而不在 σ1 时，传递 occurs 会漏检。头部精化因此在结构上比旧设计更容易产生这种嵌套 VSub。
- 反例或实测：P3（单步环 Id x (succ x) → 「分支不可达」；Vec 精化正例 → Ok）；套内 test_occurs_check_transitive_chain / test_occurs_check_keeps_legit_refinement / test_occurs_transitive_vsub_nested_is_documented_limitation 全绿；P7 用内部 API 复现：σ={{0↦7, 7↦9}} 下单层 VSub 的两跳链被检出，嵌套 VSub 漏检（返回 false）。
- 判定：直接/两跳环在当前代码里可拦住（实测）；「不可能存在绕过」**未证**——R2 盲区是真实机制缺口，且头部精化增大其暴露面。可构造性 [未证]：按 F4.3 的障碍，源程序里我没有构造出反例；不建议写成「已证明无环」。
- 建议：把 F4.3 的障碍整理成正式引理（或补一个「环不可能」的证明脚本）；修复 R2（多 σ 查找/不物化 compose）后，head refinement 的 wrap 策略可重新评估；短期在 README §7 的已知限制里把「头部精化的 VSub 包裹会放大 R2 盲区」写明。

### F5 subst_cxt：逐字段安全性；漏包 env/names 只会丢完备性  [S3] [推导+读码+实测]

- 主张：subst_cxt（cxt.rs:456-482）只包 env 槽与名字表类型、不动 lvl/locals/pruning/decl，是正确的设计；分支体的精化可见性由 env+names 的包裹与 force 的 frcs 组合共同提供。
- 逐字段：
  1. env（473-474）：把每个槽包成 VSub(v, σ)。这是分支体与后续类型检查看到精化的必要条件；读点 force 的 VSub 臂 -> frcs 把 σ 推进结构（mod.rs:1199-1204、1345-1466），闭包 env 也逐槽包裹（1401-1408）。漏包：Tm::Var 求值得到裸 rigid，分支体里 x 不能当 zero 用（丢完备性，不会多接受）。
  2. lvl 不动：lvl 是「env 长度 = 下一个 fresh 层级」，包裹不改槽数；且所有 a_quote 都是按各自绑定层级 quote 的 Tm（cxt.bind 408-414），close_ty（syntax.rs:31-41）依赖这个层级索引链。改 lvl 会让 a_quote 的自由索引错位（close_ty 组装出指向错误绑定器/越界的 Pi）——这是绝对不能动的。
  3. locals 不动：locals 记录的是**绑定期**的 a_quote/a（Tm 语法），只被 close_ty 消费。σ 的解是臂内的定义等式（with-K 意义上），因此「未包 σ 的旧语法」与「包了 σ 的新类型」定义相等；不包只影响 meta 记账类型/显示精度。若强行重写 locals，反而要重新 quote 全部绑定器到新层级，风险远大于收益。
  4. pruning 不动：List<Option<Icit>> 只记录「该槽是否待插入隐式实参」，与槽值/类型无关；包裹不改槽位存在性 ⇒ 对齐保持。无可包裹内容。
  5. decl 不动：decl 条目是顶层闭值（enum 体、构造子 λ、def 值）；模式 σ 是单次 match 的局部替换，不应进入全局表。把 σ 施到 decl 上会破坏全局共享（且 decl 值不含局部层级）。
  6. names（461-471）：把名字表**全部**条目的类型换成 wrap(ty)。分支体用 lookup_src 取得类型（cxt.rs:334-337），因此依赖类型的分支体（如 symm 的 refl[A] a）能看到 x:=zero。递归包裹足够：类型里出现的其它 rigid 的解由 VSub 在 force 时逐层推出（frcs 的组合/结构扫描覆盖闭包 env、Sum/SumCase 槽、Match 的 env）。嵌套 subst_cxt（内层 match 在已包过的上下文上再包）形成 VSub(VSub(...))，frcs 的 VSub 臂先 compose 再推进（1351-1354），语义正确。
- 反例或实测：P4 正向（Eq x zero 的 refl 分支里把 zero 与 x 互用：need_refine 通过）；反向（同分支里证 Eq (succ x) zero：输出 can't unify Eq[Nat, succ zero, zero] == Eq[Nat, succ zero, succ zero]，未多接受）；重锚正例（Eq (add a zero) a 的两臂经 cong_succ 通过）。P5 的嵌套覆盖与 P3 的正例也依赖该上下文。
- 残余：README §1.3 末段已声明「σ 只对被包裹过的值生效；meta 解与 decl 条目不在范围」——这是文档化的可见性边界（完备性，不是健全性）。names 类型的递归包裹对该边界内的值（σ 作用域）是充分的。
- 判定：成立。建议把上表逐字段写进源码注释（已有简版），防止后续「顺手也包一下 locals」。

### F6 期望类型重锚：目的、等价性与有损方向  [S3] [推导+读码+实测]

- 主张：quote→eval 重锚（pattern_match.rs:259-274）是布局归一而非语义改写；完整时语义等价；降级时只会得到更弱（更少归约）的类型，只会误拒；spec 不穿参到分支体检查是正确的。
- 推导/代码锚点：force(wrap_sub(σ, expected)) 先得到 σ 之下的期望；若顶层仍是 Flex 则跳过（263-265，避免给未解 meta 造布局）；否则 quote 到臂层级 cxt_arm.lvl 再在 cxt_arm.env 里 eval。quote 会把所有 rigid 层级按当前臂层级映射成 de Bruijn 索引（mod.rs:1911-1926），eval 用臂 env 重建同构值；于是期望里的卡住 match/meta 解物化副本与 arm 体的 env 布局一致，unify 的结构快路径（struct_eq::val_eq 比较 env）才能命中（unification.rs:1202-1210）。语义上不重锚也正确（force 惰性展开），只是完备性/燃料不同。
- 有损读回：force 的降级点返回原值（mod.rs:1176-1181、1224-1227、1249-1250、1273-1276、1296-1298、1317-1319、1328-1331），quote 的 VSub 兜底解包内层（1919-1924）——这些都在「停止推进」的方向，读回值不会凭空多出等式，因此重锚后的类型只能是「更少归约/更旧」，检查更严（误拒），不会多接受 [推导]。但重锚没有检查 lossy_readback（unification.rs 的 quote 捷径有检查），燃料耗尽时的错误会以普通 can't unify 出现，诊断不诚实（S3）。
- 另一处不对称（转 T2）：quote 的 VSub 兜底与 frcs 的 Rigid 读点燃料耗尽分支（mod.rs:1364-1372）都不置 lossy_readback，而 unification.rs:1234-1250 的注释把「顶层 VSub 未推开」列为必须放弃判等的情形——这里可能有缺口，但属 T2 的 struct_eq/unify 审计范围，本报告不重复归因。
- 实测：P4 的 rebase 程序通过（Eq (add a zero) a 的两臂），说明等待精化才可归约的期望类型在臂内被正确归约；P3 的 Vec 正例同理。
- 判定：成立（语义等价+有损单向）。建议：重锚失败/降级时设置 lossy_readback 并在错误文案标注，或至少在 README §7 说明。

### F7 覆盖探测的记账、快照与工程副作用  [S2/S3] [读码+实测]

- 主张：探测与臂内共用 unify_indices 与三档；meta 快照回滚正确；σ 不会被探测污染；嵌套覆盖两段式记账与路径下标正确；但侧效应与燃料有三处工程缺口。
- 五点核对：
  1. 同源：probe_accessible 的判定体（446-452）与 walk_con 的判定体（784-795）调用同一个 Self::unify_indices（467-508），三档映射见 F9。
  2. 快照：探测在循环前 refuel（408），随后 meta_snapshot（409），结束 meta_restore（457）；σ 只在局部 SpecSolve.acc 里增长（439-443），从不写 self.sub；因此「σ 回滚」是天然的（不写），「meta 回滚」是显式的。逐 ctor 独立 refuel（408）与注释一致。
  3. 嵌套记账：走查中只记 (path, field_sum)（714-722），臂走查成功后才以 final σ/solvable/lvl 提升（235-243）；结算在全部臂之后（331-364），field_sum 再置于 nc.sub 下 force（335-338，非 Sum 则跳过）；覆盖集只取 self.pats（成功臂），PosCover 语义（mod.rs:361-382）与运行时首匹配一致；路径字段下标用 details.len()（716-722 与 751 同序），与 cover_at 的下标（374）同源。P5 实测：Vec 穷尽嵌套接受；Pair 的一层缺口输出「match 不完整：模式位置 pair#1 缺少构造子 succ」；三层路径输出「pair#1 → pair#1」；补齐两臂后接受；catch-all 之后的臂输出「分支不可达：模式 pair(x, y) 被前面的通配臂遮蔽」。
  4. scratch vs 真槽：探测的构造子绑定器用 Lvl(lvl.0+scratch) 且推入 solvable（421-429），臂内用 cxt.lvl 处的真 vvar；层级数值仅在 unify 的 Pi 臂与层级身份处可见。已定位的理论偏差：probe 调 unify_indices 时传的 lvl 是 scratch 基（= cxt.lvl / nc.lvl），而 unify 的 Pi 臂用同一个 l 作为 Pi 绑定器层级（unification.rs:941-962），于是「第一个 scratch 模式槽」与「第一个 Π 内绑定器」数值相等——探测侧可能出现不应有的身份等同/求解；臂内 Pi 绑定器层级 = cxt.lvl > 所有真槽，不会碰撞。方向分析：碰撞只会把不同变量认成同一个 ⇒ 更多等式成功/解泄漏，使探测更宽松（多要覆盖），不会把可达判 Absurd；完整反例 [未证]。另：顶层探测的 solvable 不含 head 槽（臂内有），但头部方程的参数不可能引用被匹配值本身（同 F4.2 理由），故不影响判定 [推导]。
  5. 工程缺口：(i) 投射性副作用不回收——探测里的 force 会归约 prim（mod.rs:1263-1321、1308-1321），若构造子望远镜/头部类型参数里出现 change_mutable/file_write_all_text/report_check_issue，探测会真实执行它们且不随 meta 快照回滚（mutable_map、文件、CheckIssues 都无快照）；[未证] 源程序可构造性（类型级 impure prim 很怪），但机制成立。(ii) 燃料串扰——compile 只在探测前 meta_refuel 一次（167）；探测逐 ctor 再充（408）；臂循环之前不再充值，因此 臂1 继承最后一个探测的残余燃料，探测越重臂越可能 Fuel->Undecided（README §7.2 没提这一点）。(iii) 探测只在 !fully_covered 时跑（189-207），所以多数穷尽 match 不受影响。
- 判定：记账与快照正确；三处工程缺口为 S3（副作用最重，建议探测前后对 mutable_map 做快照或在探测中禁用 prim 归约；臂循环前再 refuel 一次）。

### F8 eval_aux 首匹配与 pending：顺序/icit/类型保持  [S3 正向] [推导+读码+实测]

- 主张：运行时首匹配 = 用户书写顺序（对通过检查的程序）；pending 的拼接顺序/icit 与 quote 往返一致；类型保持。
- 推导/代码锚点：compile 只把 Matched 臂按用户顺序推进 self.pats（231-283），被遮蔽/荒谬/无法判定的臂都不进 pats（且此时程序已被拒）；Accepted 程序所有臂都 Matched，故首匹配顺序=源码顺序。eval_aux 线性遍历（836-840）；Any/Bind 无条件 prepend（856）；Con 先校验值确为 SumCase 且名字在值自身类型的构造子表中（857-869），再 subs.len()==datas.len()（871-873），先 prepend 被匹配值，再对 datas.zip(subs) 逐个 force+递归（877-883）。pending：v_app 把实参追加到末尾（1741-1744）；force 的 Match 臂在选中分支后按应用序逐个 v_app（1214-1222）；quote 的 Match 臂用左折 App 重建（2204-2210）。三者一致 ⇒ 顺序与 icit 保持；选中分支后再应用实参是 match 的 β 同余（match v {{...}} u ≡ 分支内应用），类型保持 [推导]。
- 实测：P1b（嵌套模式全槽位读取）、P4（分支体+重锚）与套内 test_stuck_match_splice / test_stuck_match_applied_with_outer_binder / test_struct_eq_compares_match_pending_values 全绿。
- 判定：成立。与 Lead 转来的 unify 侧 case-tree 组合完备性回归（unification.rs:1191-1195，S2，已由 empirical 走变异实验）是**不同位置**：那是 unify 的 Match×Match 归一抢先返回 Undecided，不在 eval_aux/force 的运行时语义里；本报告不重复归因。

### F9 特化方程的顺序、方向、acc 与三档映射  [S3 正向+一处口径] [推导+读码]

- 主张：方程按枚举参数声明序逐槽；头部一侧在前；每方程入口在 acc 之下重解释两侧；acc 跨方程累积、结束时取回；失败三档在探测与臂内的一致映射只有 Msg 一处不对称。
- 推导/代码锚点：
  1. 顺序：unify_indices 对 (hp, rp) 按 Zip 顺序逐对（485-505）；hp/rp 来自 Val::Sum 的参数向量（头部参数 + 构造子返回参数），顺序 = enum 声明序（隐式在前、显式索引在后）。
  2. 头部在前：unify(a=head_param, b=ret_param)（493-501）。rigid-solve 的第一臂匹配 (Rigid(x), v)（unification.rs:973-998），所以两侧都是可解变量时解 x_head := v_ret（老的变量 := 新的变量，467-471 的注释）。方向本身不是健全性前提（新:=老也良作用域），但头部在前让模式变量保持 fresh、且与上下文顺序一致；反过来会改变记录的 σ 形状/诊断。属约定，建议在文档里明确「不依赖方向的语义结论」。
  3. acc 与 wrap：每个 unify 递归入口都按当时 acc 重新包裹两侧（unification.rs:926-937）；因而先解出的方程对后到子项自动可见，调用方无需预包。unify_indices 内每个方程前 reset_unify_kind/reset_match_cmp_budget（489-492）——per-equation 口径正确。
  4. 取回：walk_con 在整组方程结束后 self.sub = spec.acc（786），即使失败也先取回（随后臂边界由 compile 的 sub_snap 回滚，318）；探测侧 spec.acc 只留局部。
  5. 三档：Absurd → 臂 Unreachable（790）/探测不可达（450）；Undecided 与 Fuel → 臂 Undecided（792）/探测可达（450）；Msg（内部不变量：参数数不符、返回类型非 Sum）→ 臂硬错误（794）/探测可达（452）。Msg 的不对称是安全的：臂侧最终仍报错拒绝，探测侧保守要求覆盖。
  6. 单调 rank：note_unify_kind 只升不降（mod.rs:816-832、1120-1125），一个方程内一次 Fuel 即整方程 Fuel；三档语义与 README §4.1/§7 一致。
- 实测：P6 的 undecided 程序输出「无法判定：模式 refl(a) 的索引方程无法判定…」且不含「分支不可达」（分档不混）；P3 的单步环输出「分支不可达」（真 Absurd）——两档分离实测成立。
- 判定：成立。建议：Msg 档在探测里也可以记一次内部告警（当前静默当作可达）。

### F10 文档诚实性：两处过强、一处可关闭、一处置信需更新  [S4] [读码+实测]

- 主张：
  1. README §4（268-273）「探测一次算出可达集，臂内方程给出同一判定」过强（F2，反例 P6）。
  2. README §1.1（17-28）「可达性、覆盖性、精化由同一套机制给出，不需要三段各自的代码」需限定为「同一套方程+合一」：覆盖判定还依赖 covers（898-906）/cover_at（mod.rs:369-382）/NestedCheck 记账，这些不是方程机制的代码；表述可加一句「覆盖的树结构记账在方程之外」。
  3. docs/l07-stuck-match-case-tree-composition.md §4 的 bind_count 疑点可关闭（F1）；因此 L07_COMPOSE 的 panic 不是槽数问题。
  4. README §7 已知限制 4（397-399，「probe 与臂内方程理论上可能不同步……现有测试未触发」）：现在有机制级实例（F2/P6，安全方向）与 Pi/scratch 层级碰撞（F7.4，方向也安全），应更新为「不同步是设计使然：探测只覆盖头方程，手臂内更弱；现有实例均落在保守方向」。
  5. README §7.1 的「6 个降级点补 set(true)」与代码不完全对应（mod.rs 里 force 的置位点我数到 8 处：1176、1180、1226、1249、1275、1297、1318、1330；另有 frcs Rigid 燃料耗尽 1364-1372 与 quote 的 VSub 兜底 1919-1924 未置位）——这与 unification.rs 注释声称的「顶层 VSub 未推开也被护栏拦住」可能有缺口，交 T2 复核。
- 实测：P5 的三层缺口路径文案、P6 的两条文案、P3 的两档文案均与 README §4.1 的契约一致（「分支不可达」vs「无法判定」vs「match 不完整：模式位置 …」）。

### F11 覆盖性总判定（四档）  [S1 条件成立 / S2 保守 / S3 偏差 / S4 已列] [推导+读码+实测]

- 语义健全（S1）：在「探针不会把可达构造子判 Absurd」的前提下成立。支撑：(i) 探测与臂共用同一合一与三档，Undecided/Fuel/Msg 一律按可达（450-452）——保守方向；(ii) 探针只可能因结构冲突判 Absurd，而结构冲突来自头部索引参数，对同一 enum 的构造子存在性是可靠的（[推导]，与 F4.2 同源：头部类型不能引用被匹配值）；(iii) 层级数值差异只带来「探测更宽松」的偏差（F7.4）而不是更紧；(iv) 嵌套覆盖在成功臂上结算、只用成功臂的 PatternDetail 做覆盖证据（331-364），荒谬/遮蔽臂不贡献覆盖——与运行时首匹配一致。未证：上述 (ii)(iii) 的完整反例穷尽；探针 Absurd 误报的构造（若存在则属 S1）。运行期兜底：即使覆盖漏了，eval_aux 会返回 None 使 match 卡住（不成中性值继续），不会 panic；但那是类型系统已拒绝的程序，不在语义内。
- 判定精确（S2）：保守不完备，具体有 4 个下界：(a) 探测把 Undecided/Fuel 当可达 ⇒ 可要求对其实不可达构造子的覆盖（误拒）；(b) F2 的探测/臂分裂（误拒，臂报不可达）；(c) F7.4 的 Pi/scratch 层级碰撞（可能误拒）；(d) 嵌套探测用记录臂的 σ 计算可达集，跨臂实例化只做并集（更保守）。没有发现「应报缺口而静默接受」的方向。
- 诊断诚实（S3/S4）：模式路径的三档文案诚实（实测）；不对称点：探测 Msg→可达而臂内 Msg→硬错误；臂燃料可能被探测挤占（F7.5(ii)）导致「无法判定」文案在环境相关时出现；重锚降级不置位（F6）。
- 文档诚实（S4）：见 F10。

## 3. 已验证为好的部分（避免误伤）

- 逐臂下钻纪律「先绑后钻、每个绑定器一槽、隐式枚举参数不产槽、icit 对齐、子模式递归」在代码与运行时两侧逐点一致（F1）；bind_count 文档、bind_cxt 与 quote 的 l + count 折叠（mod.rs:2184-2203）同源。
- 头部精化的写入值构造（typ=头部 Sum、datas=模式变量、整体 wrap_sub）与 SumCase 的语义/运行时布局一致（F4.1）。
- subst_cxt 的「槽位布局永不漂移」设计确实把旧实现那类 de Bruijn 错位按构造排除（F5）；lvl/locals/pruning/decl 的不动是必要条件，不是省事。
- 三档失败分类与 Absurd/Undecided/Fuel 的单调合并、per-equation reset 正确（F9）；实测文案分离。
- 覆盖记账的两段式（走查中记录、成功臂后带终态 σ 结算）解决了「字段走查时外层方程未解、σ 里没有索引精化」的时序问题（235-243、335-338）；P5 的一/三层缺口与穷尽接受都正确。
- eval_aux 的借用化未改变首匹配/pending 语义；quote 的 Match 往返与 force 的 pending 应用顺序一致（F8）。
- check_ctor_wf 对隐式返回参数「必须是望远镜内 bare rigid」的限制（elaboration.rs:547-559）不只是良构性检查，也是 F4 环不可能性的关键前提——这是设计里少见的「一个检查同时守住两件事」。
- 测试套：--lib L07_sum_type 74 passed/0 failed（2.33s，与 Lead 基线一致；README §8 的 70 是旧数，交 T4/T5 文档项）。

## 4. 未能验证 / 后续

1. [未证] 「探针判 Absurd ⇒ 该构造子确实不可达」的完整反例穷尽（F11）。建议造一个 Pi/scratch 层级碰撞的枚举（索引类型为 Π、构造子望远镜含同层级 Π 绑定器）做定向测试；我推导出碰撞只增宽松，但没有覆盖所有 unify 规则臂。
2. [未证] 头部精化链式环在 R2 盲区下的源程序可构造性（F4.5）。已给主要障碍（check_ctor_wf 的 bare-rigid 限制 + 字段类型不能引用显式索引），但未形式化到「不可能」。
3. [未证] 探测期 impure prim 副作用的源程序（F7.5(i)）：机制成立（无快照），类型级 impure prim 的可写性未实测。
4. [未证] 燃料串扰的量化（F7.5(ii)）：需要深构造子望远镜 + 多 ctor 的负载才能把探测残余压到臂 1 需要以下；未构造。
5. 转交：unify 侧 case-tree 组合抢先（unification.rs:1191-1195，Lead/empirical 的 S2 完备性回归）与 T2 的 lossy_readback 未置位点（F6 末），本报告只作背景/交叉引用。
6. 未跑 --features l07-twin parity（T5 范围）。

## 附录：探针源码与输出

### A.1 运行命令与结果（2026-12-07，HEAD 06f3ac29）

~~~text
cargo test --lib L07_sum_type
running 74 tests
test result: ok. 74 passed; 0 failed; 0 ignored; 0 measured; 1219 filtered out; finished in 2.33s

cargo test --test review_match_probe -- --nocapture
running 82 tests
test result: ok. 82 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 3.15s
（82 = 套内 L07 74 + 本探针 8；探针已删除）
~~~

### A.2 探针关键输出（--nocapture 摘录）

~~~text
PROBE p3 shallow =>
分支不可达：模式 refl(a) 与被匹配类型不相容
PROBE p4 bad =>
can't unify Eq[[Nat], Nat::succ(Nat::zero), Nat::zero] == Eq[[Nat], Nat::succ(Nat::zero), Nat::succ(Nat::zero)]
PROBE p6 msg =>
分支不可达：模式 box(cons(x, xs)) 与被匹配类型不相容
PROBE p6 undecided =>
无法判定：模式 refl(a) 的索引方程无法判定（卡住的相等性，或无法解出替换/rename）
PROBE p5 absurd_nested =>
分支不可达：模式 cons(a, nil) 与被匹配类型不相容
PROBE p5 nested_missing =>
match 不完整：模式位置 pair#1 缺少构造子 succ
PROBE p5 deep_missing =>
match 不完整：模式位置 pair#1 → pair#1 缺少构造子 succ
PROBE p5 shadow =>
分支不可达：模式 pair(x, y) 被前面的通配臂遮蔽
~~~

### A.3 探针源码（tests/review_match_probe.rs，524 行；已删除）

~~~rust
//! T3（match）L07 模式编译/覆盖审计临时探针。**评审后删除**。
//!
//! #[path] 直编 L07 层（同 tests/l07_fast_parity.rs 模式）：只编 list/parser_lib +
//! L07，避免 LSP 全仓构建；(pub(crate)) 项因此可在本 crate 根访问。
#![allow(dead_code)]

#[path = "../src/list.rs"]
mod list;
#[path = "../src/parser_lib.rs"]
mod parser_lib;
#[path = "../src/parser_lib_resilient.rs"]
mod parser_lib_resilient;
#[path = "../src/L07_sum_type/mod.rs"]
mod L07_sum_type;

use std::rc::Rc;

use parser_lib::Span;
use smol_str::SmolStr;

use L07_sum_type::{Lvl, PatternDetail, Subst, Val};

fn run_src(src: &str) -> Result<String, String> {
    let input = src.to_owned();
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || L07_sum_type::run(&input, 0).map_err(|e| e.0))
        .unwrap()
        .join()
        .unwrap()
}

fn ok(src: &str) -> String {
    match run_src(src) {
        Ok(o) => o,
        Err(e) => panic!("expected Ok, got Err:\n{e}\n---- src ----\n{src}"),
    }
}

fn err_msg(src: &str) -> String {
    match run_src(src) {
        Err(e) => e,
        Ok(o) => panic!("expected Err, got Ok:\n{o}\n---- src ----\n{src}"),
    }
}

fn sp<T>(data: T) -> Span<T> {
    Span { data, start_offset: 0, end_offset: 0, path_id: 0 }
}

fn con(name: &str, subs: Vec<PatternDetail>) -> PatternDetail {
    PatternDetail::Con(sp(SmolStr::new(name)), subs)
}
fn var(name: &str) -> PatternDetail {
    PatternDetail::Bind(sp(SmolStr::new(name)))
}
fn any() -> PatternDetail {
    PatternDetail::Any(sp(()))
}

/// eval_aux 运行时 prepend 规则的独立模型（读码转写，非调用实现）：
/// Any/Bind 各 prepend 1；Con 先 prepend head 再逐 datas zip 子模式递归。
/// 注意：它刻意不复用 PatternDetail::bind_count 的代码。
fn runtime_slots(p: &PatternDetail) -> u32 {
    match p {
        PatternDetail::Any(_) | PatternDetail::Bind(_) => 1,
        PatternDetail::Con(_, subs) => 1 + subs.iter().map(runtime_slots).sum::<u32>(),
    }
}

// ── P1：bind_count 三方不变式的结构钉子 ────────────────────────────────────
#[test]
fn p1_bind_count_matches_runtime_slot_model() {
    // 手工样本：零元构造子 / 嵌套 / 多字段 / 隐式通配（编译期 Any 与 Bind 同形）。
    let samples = vec![
        any(),
        var("x"),
        con("zero", vec![]),
        con("succ", vec![var("n")]),
        con("cons", vec![var("h"), var("t")]),
        con("cons", vec![any(), con("cons", vec![var("x"), con("nil", vec![])])]),
        con("succ", vec![con("succ", vec![con("succ", vec![var("n")])])]),
    ];
    for p in &samples {
        assert_eq!(p.bind_count(), runtime_slots(p), "bind_count != eval_aux prepend 模型: {p:?}");
    }
    assert_eq!(samples[2].bind_count(), 1, "zero 只有 head 槽");
    assert_eq!(samples[3].bind_count(), 2, "succ(n) = head + 1 字段");
    assert_eq!(samples[5].bind_count(), 5, "cons(_, cons(x, nil)) = 1+1+(1+1+1)");

    // 深链：bind_count 与模型同步增长
    let mut p = con("nil", vec![]);
    for _ in 0..200 {
        p = con("cons", vec![any(), p]);
    }
    assert_eq!(p.bind_count(), 401, "200 层 cons(_,·)");
    assert_eq!(p.bind_count(), runtime_slots(&p), "深链 bind_count != 模型");
}

// ── P1b：源码级——嵌套模式全槽位被读取，顺序/数目错位会立刻读偏 ─────────────
#[test]
fn p1b_nested_pattern_slot_order_at_runtime() {
    let src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def third (v: Vec[Nat] (succ (succ (succ zero)))) : Nat =
    match v {
        case cons(a, cons(b, cons(c, nil))) => c
    }

println (third (cons zero (cons (succ zero) (cons (succ (succ zero)) nil))))
"#;
    assert_eq!(ok(src), "Nat::succ(Nat::succ(Nat::zero))\n");
}

// ── P2：Lead 假设——head_ty_quote 缓存键跨嵌套同 enum 命中 ─────────────────
#[test]
fn p2_nested_same_enum_head_quote_cache() {
    // 参数化同 enum 嵌套解构 + 分支体洞（close_ty 消费嵌套 head 槽 a_quote）。
    let vec_src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def f (v: Vec[Nat] (succ (succ zero))) : Nat =
    match v {
        case cons(x, cons(y, ys)) => _
    }
"#;
    assert_eq!(ok(vec_src), "", "嵌套 Vec + 洞应通过（不 panic、不带错误）");

    // 洞被应用：强制走 meta spine / prune / close_ty 的 lams 路径。
    let vec_applied = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def f (v: Vec[Nat] (succ (succ zero))) : Nat =
    match v {
        case cons(x, cons(y, ys)) => (_ y)
    }
"#;
    assert_eq!(ok(vec_applied), "", "嵌套 Vec + 洞应用应通过");

    // 无参数递归 enum：head_ty 是 decl 表同一个值（cases Rc 确实跨嵌套命中），
    // 这是缓存键真会命中的形态——验证命中方向本身无副作用。
    let list_src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum L {
    nil
    cons(h: L)
}

def g (v: L) : Nat =
    match v {
        case nil => zero
        case cons(nil) => zero
        case cons(cons(h)) => _
    }
"#;
    assert_eq!(ok(list_src), "", "嵌套 nullary enum + 洞应通过");

    // 外层 binder 参与：嵌套字段类型引用外层上下文（free var 在 a_quote 里）。
    let ctx_src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def f (n: Nat, v: Vec[Nat] (succ (succ n))) : Nat =
    match v {
        case cons(x, cons(y, ys)) => _
    }
"#;
    assert_eq!(ok(ctx_src), "", "外层 binder + 嵌套同 enum + 洞应通过");
}

// ── P3：头部精化 / 环守卫 ─────────────────────────────────────────────────
#[test]
fn p3_head_refinement_occurs_guard() {
    // 单步环：头部精化之前，方程先解 x := succ x（浅 occurs 拦）。
    let shallow = err_msg(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def bad(x: Nat, e: Eq[Nat] x (succ x)): Nat =
    match e {
        case refl(a) => zero
    }
"#,
    );
    println!("PROBE p3 shallow =>\n{shallow}");
    assert!(shallow.contains("分支不可达"), "浅 occurs 应报不可达: {shallow}");

    // 头部精化本身写入的 σ（x := SumCase）不应与后续方程形成环：
    // Vec 解构 + 依赖返回，构造子槽位相互引用（正向对照）。
    let head_chain = ok(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

def f (v: Vec[Nat] (succ (succ zero))) : Vec[Nat] (succ (succ zero)) =
    match v {
        case cons(x, xs) => cons x xs
    }
"#,
    );
    assert_eq!(head_chain, "");
}

// ── P4：subst_cxt 下分支体上下文（正反两面） ───────────────────────────────
#[test]
fn p4_subst_cxt_branch_body() {
    // 正向：分支体必须看见 x := zero（refl 分支里把 x 当 zero 用）。
    let need_refine = ok(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def f (x: Nat, e: Eq[Nat] x zero) : Eq[Nat] zero x =
    match e {
        case refl(a) => refl zero
    }
"#,
    );
    assert_eq!(need_refine, "");

    // 反向：不得把 succ x 证成 zero（若精化被错误地全序化/不检查，就可能接受）。
    let bad = err_msg(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def bad (x: Nat, e: Eq[Nat] x zero) : Eq[Nat] (succ x) zero =
    match e {
        case refl(a) => refl (succ x)
    }
"#,
    );
    println!("PROBE p4 bad =>\n{bad}");
    assert!(!bad.is_empty(), "错误应可诊断");

    // 期望类型重锚：期望里的卡住 match 在臂内被 σ 推到可归约形态。
    let rebase = ok(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def add(x: Nat, y: Nat): Nat =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def cong_succ (x: Nat, y: Nat, e: Eq[Nat] x y) : Eq[Nat] (succ x) (succ y) =
    match e {
        case refl(a) => refl (succ a)
    }

def f (a: Nat) : Eq[Nat] (add a zero) a =
    match a {
        case zero => refl zero
        case succ(n) => cong_succ (add n zero) n (f n)
    }
"#,
    );
    assert_eq!(rebase, "");
}

// ── P5：嵌套覆盖记账 ──────────────────────────────────────────────────────
#[test]
fn p5_nested_coverage_accounting() {
    let hdr = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}
"#;
    // 穷尽：Vec 2 的 cons 分支里尾部必须 cons、再尾部必须 nil。
    let exhaustive = ok(&[hdr, r#"
def f (v: Vec[Nat] (succ (succ zero))) : Nat =
    match v {
        case cons(a, cons(b, nil)) => a
    }
"#].concat());
    assert_eq!(exhaustive, "");

    // 注意：Vec 上 cons(a, nil) 不是覆盖缺口而是「分支不可达」——nil 的索引
    // zero 与头部 succ zero 结构冲突，整个臂在嵌套方程处已 Absurd（P6 同形）。
    let absurd_nested = err_msg(&[hdr, r#"
def f (v: Vec[Nat] (succ (succ zero))) : Nat =
    match v {
        case cons(a, nil) => a
    }
"#].concat());
    println!("PROBE p5 absurd_nested =>\n{absurd_nested}");
    assert!(
        absurd_nested.contains("分支不可达"),
        "嵌套索引冲突应报不可达: {absurd_nested}"
    );

    // 真正的嵌套覆盖缺口：非索引位置（Pair 的字段）只写了一部分构造子。
    let pair_hdr = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Pair[A, B] {
    pair(x: A, y: B)
}
"#;
    let nested_missing = err_msg(&[pair_hdr, r#"
def f (p: Pair[Nat, Nat]) : Nat =
    match p {
        case pair(zero, y) => y
    }
"#].concat());
    println!("PROBE p5 nested_missing =>\n{nested_missing}");
    assert!(
        nested_missing.contains("缺少构造子 succ"),
        "嵌套缺口应被抓: {nested_missing}"
    );
    assert!(
        nested_missing.contains("模式位置"),
        "嵌套缺口应带位置: {nested_missing}"
    );

    // 三层路径记账：Pair[Pair[Nat,Nat], Nat] 的最内层缺口。
    let deep_missing = err_msg(&[pair_hdr, r#"
def f (p: Pair[Pair[Nat, Nat], Nat]) : Nat =
    match p {
        case pair(pair(zero, y), z) => y
    }
"#].concat());
    println!("PROBE p5 deep_missing =>\n{deep_missing}");
    assert!(
        deep_missing.contains("缺少构造子 succ") && deep_missing.contains("pair#1 → pair#1"),
        "三层路径缺口应带路径: {deep_missing}"
    );

    // 补齐两臂后嵌套位置不再报缺口（覆盖集沿路径并集）。
    let nested_full = ok(&[pair_hdr, r#"
def f (p: Pair[Nat, Nat]) : Nat =
    match p {
        case pair(zero, y) => y
        case pair(succ(n), y) => y
    }
"#].concat());
    assert_eq!(nested_full, "");

    // 通配臂覆盖全部：尾部用变量模式 => 无嵌套义务。
    let covered_by_var = ok(&[hdr, r#"
def f (v: Vec[Nat] (succ (succ zero))) : Nat =
    match v {
        case cons(a, rest) => a
    }
"#].concat());
    assert_eq!(covered_by_var, "");

    // 通配臂之后不可达臂报错（用 Pair：第一个臂是变量模式 => 无条件首匹配）。
    let shadow = err_msg(&[pair_hdr, r#"
def f (p: Pair[Nat, Nat]) : Nat =
    match p {
        case q => zero
        case pair(x, y) => y
    }
"#].concat());
    println!("PROBE p5 shadow =>\n{shadow}");
    assert!(shadow.contains("分支不可达"), "通配后的臂应报不可达: {shadow}");
}

// ── P6：探测（ctor 存在性）与臂内方程（模式可达性）不同步的具体形态 ─────────
#[test]
fn p6_probe_vs_arm_reachability() {
    // ctor box 在 Box k 上可达（头方程 k ≟ n 可解），但字段 v: Vec Nat zero
    // 只能 nil；模式 box(cons(..)) 的**嵌套**方程 zero ≟ succ l 是 Absurd。
    // 顶层探测只说头方程 => 说可达；臂内方程说不可达。
    let src = r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Vec[A](len: Nat) {
    nil -> Vec[A] zero
    cons[l: Nat](x: A, xs: Vec[A] l) -> Vec[A] (succ l)
}

enum Box (k: Nat) {
    box [n: Nat] (v: Vec[Nat] zero) -> Box n
}

def f (k: Nat, b: Box k) : Nat =
    match b {
        case box(cons(x, xs)) => zero
    }
"#;
    let msg = err_msg(src);
    // 臂内：嵌套方程 Absurd => 分支不可达。
    println!("PROBE p6 msg =>\n{msg}");
    assert!(msg.contains("分支不可达"), "臂内应判不可达: {msg}");
    // 顶层覆盖探测：ctor box 被该臂覆盖，且头方程可解，不应产生「缺少构造子」。
    assert!(!msg.contains("缺少构造子"), "顶层探测不应判 box 不可达: {msg}");

    // 判不出来 vs 结构矛盾的分档对照（臂序不同的卡住 match）。
    let undecided = err_msg(
        r#"
enum Nat {
    zero
    succ(x: Nat)
}

enum Eq[A](x: A, y: A) {
    refl(a: A) -> Eq a a
}

def add(x: Nat, y: Nat): Nat =
    match x {
        case zero => y
        case succ(n) => succ (add n y)
    }

def f (x: Nat, y: Nat, e: Eq[Nat] (add x zero) (add y zero)): Nat =
    match e {
        case refl(a) => a
    }
"#,
    );
    println!("PROBE p6 undecided =>\n{undecided}");
    assert!(undecided.contains("无法判定"), "臂序/卡住 match 应报无法判定: {undecided}");
    assert!(!undecided.contains("分支不可达"), "判不出不得伪装成矛盾: {undecided}");
}

// ── P7：σ 链的 VSub 嵌套下传递 occurs 的可观测缺口（R2，内部 API） ──────────
#[test]
fn p7_occurs_transitive_nested_vsub_gap() {
    let empty: Rc<Subst> = Rc::new(Subst::default());
    // σ = {0 ↦ 7, 7 ↦ 9}（链头最新）
    let sigma = Subst::extend(
        &Subst::extend(&empty, Lvl(0), Val::Rigid(Lvl(7), list::List::new())),
        Lvl(7),
        Val::Rigid(Lvl(9), list::List::new()),
    );
    // 单层包裹：两跳链检出。
    let single = Val::VSub(Rc::new(Val::Rigid(Lvl(0), list::List::new())), sigma.clone());
    assert!(sigma.occurs_transitive(&single, Lvl(9)), "单层 VSub 应检出两跳链");
    // 嵌套包裹（头部精化 wrap_sub 后经 lookup_hit 再包一层正是这个形状）：
    // 外层 σ 在 VSub 臂被丢弃 => 漏检（R2 已知限制）。
    let nested = Val::VSub(
        Rc::new(Val::VSub(Rc::new(Val::Rigid(Lvl(0), list::List::new())), empty.clone())),
        sigma.clone(),
    );
    assert!(
        !sigma.occurs_transitive(&nested, Lvl(9)),
        "若此处变 true：R2 已修复，需更新 README/设计稿（否则是意外回归）"
    );
}
~~~

### A.4 探针覆盖对照

| 探针 | 覆盖任务点 | 结果 |
|---|---|---|
| P1 | bind_count 三方不变式（结构模型 + 深链） | pass |
| P1b | 嵌套模式运行时槽位顺序 | pass（third = succ (succ zero)） |
| P2 | Lead head_ty_quote 假设（Vec/List/nullary/外层 binder 四形态） | pass（全 Ok；不成立） |
| P3 | 头部精化单步环 + Vec 精化正例 | pass（分支不可达 / Ok） |
| P4 | subst_cxt 正/反 + 期望类型重锚 | pass（Ok / can't unify / Ok） |
| P5 | 嵌套覆盖：穷尽、缺口、三层路径、补齐、遮蔽 | pass |
| P6 | 探测 vs 臂内分裂 + 三档分档 | pass |
| P7 | R2 嵌套 VSub 传递 occurs 盲区 | pass（单层检出、嵌套漏检） |
