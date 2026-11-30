import io, os, re, subprocess

LEDGERS = [
    ("L07_sum_type", "L08_product_type", "L07_sum_type-to-L08_product_type.tsv", "allow-L08.tsv"),
    ("L08_product_type", "L09_mltt", "L08_product_type-to-L09_mltt.tsv", "allow-L09.tsv"),
    ("L09_mltt", "L10_typeclass", "L09_mltt-to-L10_typeclass.tsv", "allow-L10.tsv"),
    ("L10_typeclass", "L11_macro", "L10_typeclass-to-L11_macro.tsv", "allow-L11.tsv"),
    ("L11_macro", "L12_canonical", "L11_macro-to-L12_canonical.tsv", "allow-L12.tsv"),
    ("L12_canonical", "L13_namespace", "L12_canonical-to-L13_namespace.tsv", "allow-L13.tsv"),
]

FEATURES = {
    "L08": "本章新特性：struct/new 语法糖、左结合投影链、struct 模式糖、Point.mk 渲染、(Obj,Obj) 合同臂",
    "L09": "本章新特性：Type N 分层宇宙（Tm/Val::U(u32)、check_universe、enum universe_lvl）",
    "L10": "本章新特性：trait/typeclass（Synth 求解、trait 三表、trait_wrap、trait 文法）",
    "L11": "本章新特性：macro_rules（token/元变量/重复、解析期展开、深度护栏）",
    "L12": "本章新特性：Val 级 trait 求解（替换 Typ 桥接）、Tm/Val::Call 内联节点",
    "L13": "生产层架构分叉：Span<SmolStr>/4 元 Sum/Val::Nat/update_cxt 载体/FUNC_PROF（见 L13-triage.md）",
}

# 孪生的活性口径（2026-11-27 订正）：
# gen_allow.py 原来对**所有** bump_spine_iter 条目一律标 FROZEN（"孪生已封印"）。
# 这条只对 L07–L12 成立：那几层的孪生是 feature-gated 实验镜子（`#[cfg(feature = "lNN-twin")]`，
# 默认不编译）。**L13 的孪生不是封印镜像**：`src/L13_namespace/mod.rs:26` 是
# `pub(crate) mod bump_spine_iter;`（无 cfg），`src/lib.rs` 的 `Engine::lsp_default()`
# 默认选 `Engine::Twin`（只有 `TYPORT_LSP_ENGINE=reference` 才换参考版）。
# 也就是说 L13 孪生是 **LSP 默认引擎**，它的继承缺口是真缺口，必须逐条判定。
# 见 plan §6.3。
TWIN_PRODUCT_LAYERS = {"L13"}

# 参考版侧的「搬家判定」只在**本轮正在重构的层**上生效（2026-11-27，R8）。
# 理由：`relocated_to` 会改变 allow 文件的条目分类，而 allow 是各层继承门禁的一部分；
# 顺手把 L08–L12 的分类也改掉等于替别的层改口径。只动目标层。
REF_SIDE_SCOPED_LAYERS = {"L13"}

# 参考版侧「L12 有、L13 用**另一套 API** 实现同类能力」的条目（2026-11-27，R8 实测）。
# 这些不是缺口，也不该算「本章新特性」——它们是产品层换了对外契约。
REF_API_REPLACED = {
    "check_with_surface": (
        "L12 的 `check_with_surface(input, path_id) -> (Option<Error>, LspSurface)` 便捷包装；"
        "L13 的观察面是 **Infer 级**（`lsp_collect` + hover/completion/inlay/println 五表），"
        "由 `surface::LspSurface` 快照导出、经 `lib.rs` 的 LSP 层消费。能力在，API 形状不同"
    ),
    "run_surface_impl": (
        "同上：L12 `check_with_surface` 的内实现（带 `surface::SurfaceQuery`）；"
        "L13 没有该 query 结构，观察面过滤走 `hover_query`/`inlay_query` 字段"
    ),
    "DEMO_SRC": (
        "L12 的内置演示源常量（`the`/`refl` 等）。L13 的 demo 负载是 `legacy_tests::test_demo` 的内联串"
    ),
    "quote_deep": (
        "L12 的深项 quote 迭代化入口（`README §7.6` 栈安全）；L13 的对应保护是 `pretty` 的 MAX_DEPTH "
        "与 `force`/`quote` 的迭代实现（`quote_inner` 本身已是迭代资源受限）——两版防栈溢出的手段不同"
    ),
    "infer_owned": (
        "L12 的 `infer_owned`（owned-form 的 decl 推断，返回 owned 结果）；L13 对应 `infer`/`infer_in_place`/"
        "`infer_after_prefix` 家族（见 elaboration.rs），没有单列 owned 变体"
    ),
}

# 明确属于 **L12 独有机制**、L13 本层**没有对应数据面**的条目（不是"待回填的缺口"）。
# 每条带证据；这些条目在 L13 上"缺失"是**正确的**，标 REPLACED。
L12_ONLY_MECHANISMS = {
    "shift_tm_bump": (
        "builtin η 展开的项位移器（只服务 L12 `quote_arm` 的 prim 分支）。"
        "L13 参考版 `quote_inner` 的 `Val::Decl` 臂**不做 η 展开**（`quote_sp` 只是结构性 "
        "App 拼接，与 L12 的 prim_names 分支不同）；实测两引擎对 `def f = string_concat` 与 "
        "`def g = string_concat \"a\"` 的 println 都打 `string_concat` / `string_concat a`，逐字节一致"
    ),
    "prim_eta_quote": (
        "L12 的 builtin η 展开本体，依赖 `DeclEntryF::prim_names`（builtin 参数名表）——"
        "L13 的 `DeclEntry` **没有**该数据面（prim 是 `PrimId` 枚举，25 个变体）。补它等于给 "
        "L13 新造一张 arity/参数名表并改变显示口径，属新特性而非继承；且 L13 参考版无此机制"
    ),
    "quote_arg": (
        "L12 `prim_eta_quote` 的递归实参引入助手；随 prim η 展开一同不移植（无调用者）"
    ),
    "QNoEta": (
        "L12 为「链装配的函数部分不许 η」引入的 QJob 变体；L13 无 η 展开故无该分档需求"
    ),
    "prim_names_static": (
        "L12 的 builtin 参数名静态表（`string_concat => [\"x\", \"y\"]` …）；"
        "L13 的 prim 以 `PrimId` 标识、不携带参数名，无消费者"
    ),
}


def _chapter(path):
    """'src/L13_namespace' → 'L13'；'src/L12_canonical' → 'L12'。

    注意 `next_`/`ch` 在历史代码里是两种形态：`ch` 取的是**全路径** split('_')[0]
    （曾因此把 L13 误算成 "src/L13"），这里统一按最后一段目录名取章号。
    """
    seg = path.replace("\\", "/").rstrip("/").split("/")[-1]
    return seg.split("_")[0]


# L12 → L13 孪生的**改名对**（2026-11-27，R5 实测）：
# 同名搜索找不到，但本层有一个**语义对应**的实现，只是换了名字。每条都实测过
# 两端签名/职责（不是猜的）。这些条目不是缺口，标 RENAMED。
RENAMED_TWINS = {
    # 注意：walk_con→walk_pat **不是**纯改名——L12 的 walk_con 逐列下传 σ（32 处 wrap_sub/
    # refine_acc），L13 的 walk_pat 走 update_cxt（13 处）。**同一个职责、不同的精化载体**。
    # 因此这条在参考版侧标 CARRIER 而不是 RENAMED（见 CARRIER_ITEMS）。
    "walk_con": ("walk_pat", ""),
    "prim_reduce": ("prim_exec", "同一个 builtin 归约执行体：L12 叫 prim_reduce（args: &[Val]），"
                                 "L13 叫 prim_exec（用 PrimId 分派、实参 V 打包）"),
    "v_to_val": ("v_to_ref_val", "同一个 V→参考 Val 解码桥：L12 叫 v_to_val，L13 叫 v_to_ref_val"
                                 "（L13 参考版也叫 v_to_ref_val，跨层名字统一）"),
    "trait_wrap": ("trait_wrap", "L13 孪生的 trait_wrap 在 typeclass.rs（同名，只是换了文件）"),
    "solve_trait_ref": ("solve_trait_ref", "同上，在 typeclass.rs"),
    "solve_multi_trait_ref": ("solve_multi_trait_ref", "同上，在 typeclass.rs"),
    # ── R5 追加（逐条看过两端实现才写进来，不是按名猜）──
    "decl_insert": ("decl_reg", "同一职责（decl 表条目写入 + prim-ness 版本号 bump）：L12 叫 decl_insert，"
                                "L13 叫 decl_reg / decl_reg_in（多了 typ_pretty 观察面缓存与 Rc 写时复制）"),
    "wrap_names": ("state_journal_record", "L12 的 wrap_names 是「名字表改动入撤销日志」；L13 把它扩成"
                                          "七表通用的 STATE_JOURNAL/StateUndo（含 SymbolTable/ImportMap/names）"),
    "wrap_types": ("state_journal_record", "同上：L12 wrap_types（类型表入日志）在 L13 并入 STATE_JOURNAL 的 StateUndo 枚举"),
    "ReclaimOnExit": ("ReclaimOnClear", "L12 的 ReclaimOnExit（Drop 时收桶）在 L13 改名为 ReclaimOnClear"
                                        "（显式 reclaim(min_entries)，调用点从 Drop 改为轮界显式调用）"),
    "NO_NAME_MAP": ("NO_CONV_MEMO", "L12 的 L06_NO_NAME_MAP 消融开关在 L13 未移植（L13 的名字解析走 namespace"
                                    " 前缀/后缀回退，没有「线性找名」那条可消融路径）；保留同族消融口径 NO_CONV_MEMO"),
    "is_selfref_val": ("Tm::Decl", "L12 的 vapp1 直接展开登记的 def 值、故需「登记值是否自引用」守卫；"
                                   "L13 的 eval(Tm::Decl) 走 decl 表查名（未登记才卡 XCell::Decl 存根），"
                                   "展开点在 eval 而非 vapp1，不需要该守卫"),

    # ── R5 追加第二批（同上，逐条核对过）──
    "eval_aux_case": ("eval_aux", "L12 把「逐臂首匹配」抽成单独的 eval_aux_case；L13 内联进 eval_aux 的首匹配循环"),
    "unify_with": ("unify", "L12 的 Machine::unify_with 是带 decl 表的合一薄包装；L13 的 decl 表在 Cxt 里，直接调 unify/unify_catch"),
    "TraitAssertion": ("Assertion", "L12 的 TraitAssertion 只是 Assertion 的类型别名；L13 直接 use Instance，不造别名"),
    "TraitInstance": ("Instance", "同上：Instance 的别名"),
    "DeclEntryF": ("DeclEntry", "L12 的 decl 条目叫 DeclEntryF；L13 叫 DeclEntry（多 span/typ_pretty/ty 观察面字段）"),
    "restore_names": ("state_journal_rollback", "L12 的 restore_names 恢复名字快照；L13 并入 STATE_JOURNAL 帧回滚"),
    "unwind_names": ("state_journal_rollback", "同上"),
    "name_mark": ("state_journal_open_frame", "L12 用 name_mark 记名字表水位；L13 用 STATE_JOURNAL 开帧"),
    "is_flex_v": ("is_flex", "纯改名：is_flex_v(spine,v) → is_flex(spine,v)"),
    "MutableMap": ("Mutable", "L12 的 mutable 全局是 `RefCell<FxHashMap<SmolStr,V>>` 的类型别名 MutableMap；"
                              "L13 把它封成结构体 `Mutable`（同一职责，多了 def-replay 备忘）"),
    # ── R17：三个被误标 CARRIER 的**通用工具**（与 σ 无关），L13 有不同名的对应实现 ──
    # ── R31：整文件缺失（observe.rs）里**有等价实现**的几项 ──
    "tm_has_unsolved_meta": ("no_metas", "L12 observe.rs 的 tm_has_unsolved_meta 判「项里还有未解 meta」；"
                                    "L13 用 Tm::no_metas（同一判据，且支持 seen 集防环）"),
    "drain_check_issues": ("check_issues", "L12 把累计的 check_issues 取走并入诊断；L13 走 accumulated_errors"
                                        " / check_issues 表（mod.rs 同名族）"),
    "push_println_span": ("println_spans", "L12 把 println 的 span 压进观测表；L13 在 surface.rs 维护 println_spans"
                                "（同一职责，随观察面快照一起发布）"),
    "simpl_decl": ("declb_of", "L12 的 simpl_decl 造「Decl 占位 + Sum 保留」的简化 decl 表（供卡住 match 的"
                              "分支体中性重求值）；L13 叫 declb_of（同一职责，带 Rc 缓存与 TWIN_DECLB_CACHE）"),
    "vapp_ok": ("is_appliable", "L12 的 vapp_ok 判「这个值能否安全应用」（λ/Flex/Rigid 可，Lit/Sum/SumCase 不可）；"
                                "L13 叫 is_appliable（与参考版同名）"),
    "force_deep": ("force", "L12 的 force_deep = force 到 WHNF + 递归 force 结构字段（Sum/SumCase 重建点用）；"
                            "L13 把这些字段的 force 内联在 force 的 Sum/SumCase 臂里（不单列函数）"),

    # ── R5 追加第三批（最后一组，同样逐条核对）──
    "str_pi": ("Type N", "L12 的 str_pi 把「字符串参数表 → Π 链」；L13 的 decl 表/类型链走 Tm::Decl + 显式 Pi 构造，无同名助手"),
    "check_ty": ("check_universe", "L12 的 check_ty 是 check_universe 的类型位薄包装；L13 直接调 check_universe"),
    "st2g_app": ("string_to_global_type", "L12 的 st2g_app 造 string_to_global_type 应用项；L13 直接在 eval/prim 里按 PrimId 分派"),
    "sum_case_names": ("case_spans_cached", "L12 的 sum_case_names 取构造子名表；L13 用 case_spans_cached（带 span 与缓存）"),
    "bind_prefix_of_telescope": ("telescope", "L12 数「telescope 前缀多少个 binder」；L13 的 binder 计数在 binds/TCons 上直接读"),
    "PI_NAME": ("\"_\"", "L12 的合成 Π binder 名常量 PI_NAME=\"x\"；L13 用 \"_\"（同职责：只服务 pretty）"),

    "burn": ("fuel-1", "L12 用 Cell<u32> 共享燃料池 + burn() 递减；L13 的燃料是 unify 的 fuel:u32 参数随对携带就地 --，无共享池"),
    "span_of": ("empty_span", "L12 的 span_of(name) 造零 span；L13 直接用 empty_span()/Span 构造"),
    "Drop for ReclaimOnExit": ("reclaim", "L12 用 Drop 自动收桶；L13 改成显式 reclaim(min_entries) 调用（ReclaimOnClear）"),
}


# 泛用名条目的**人工裁定表**（2026-11-27 R18）。
# 这些名字太短/太常见，自动搬家判定不可靠；逐条读过 L12 实现后给出结论。
# 键 = (文件, 条目)，值 = (结论, 理由)。只对目标层生效。
HAND_RESOLVED = {
    ("bump_spine_iter/compiler.rs", "walk"): (
        "CARRIER",
        "L12 的 `Compiler::walk` 是 `walk_con` 的子走查入口（σ 逐列下传家族的一员），"
        "L13 的对应是 `walk_pat`（update_cxt 载体）——与 `walk_con` 同档"),
    ("bump_spine_iter/compiler.rs", "Walk"): (
        "CARRIER",
        "同上：`enum Walk` 是 `walk_con`/`walk` 的返回值类型（Matched/Unreachable），"
        "随该族一起换载体；L13 用 Result 直接表达三态"),
    ("bump_spine_iter/subst.rs", "drop"): (
        "CARRIER",
        "`impl Drop for SubEntryV` —— 递减 `SUBSTV_ALIVE` 的 RAII 钩子，属 SubstV 载体家族"),
    ("bump_spine_iter/entry.rs", "drop"): (
        "CARRIER",
        "`impl Drop for ReclaimOnExit` —— 作用域结束调 `vsub_reclaim()`，属 σ 家族回收设施"),
    ("bump_spine_iter.rs", "subst"): (
        "CARRIER",
        "`mod subst;` 声明本身：L12 的 σ 载体模块，L13 根本没有该模块"),
    ("bump_spine_iter/prim.rs", "BUDGET"): (
        "REPLACED",
        "`BUDGET: OnceLock` 是 `TYPORT_UNIFY_FUEL` 环境覆盖的缓存（L12 的燃料池口径）；"
        "L13 的燃料是 unify 的 `fuel: u32` 随对携带，无共享池"),
    ("bump_spine_iter/prim.rs", "Fuel"): (
        "REPLACED",
        "`type Fuel = Cell<u32>` —— L12 的共享燃料池；L13 无此类型（同上）"),
    ("bump_spine_iter/subst.rs", "BUDGET"): (
        "CARRIER",
        "σ 链深度预算（`VSUB_REGS` 同族的回收阈值），随载体一起不在本层"),
    # ── R32：observe.rs 的 4 条"缺口"实为**内联**（逐条读过 L13 实现）──
    ("observe.rs", "render_val"): (
        "MORPHOSIS",
        "L12 的 render_val = render_by_shape 回落 + quote + pretty；L13 把这套**内联进** "
        "elaboration.rs 的 push_hover（2995-3001 行：先 render_by_shape，否则 quote→pretty）"),
    ("observe.rs", "push_hover_rendered"): (
        "MORPHOSIS",
        "L12 的 push_hover_rendered 是「拿到已渲染串就直推」的小助手；L13 在 push_hover / "
        "push_hover_cached 里**直接** hover_table.push（4 处），不再单列助手"),
    ("observe.rs", "push_inlay_label"): (
        "MORPHOSIS",
        "同上：L12 的 push_inlay_label 做 inlay_wanted 判 + 推表；L13 在 elaboration.rs 的 "
        "inlay 点位**直接** inlay_hint_table.push（2 处）"),
    ("observe.rs", "local_binder_span"): (
        "MORPHOSIS",
        "L12 的 local_binder_span 走 Locals 链找 binder 的 span；L13 的 Locals::Bind 携带 "
        "a_quote（cxt.rs:1220），使用处直接 x.to_span()/def_span 参数，不需要单独回查函数"),
    ("bump_spine_iter/subst.rs", "std"): (
        "MORPHOSIS",
        "`use std::sync::atomic::...` 的导入噪声（解析器把 `std` 当条目名）——不是条目"),
}


def hand_resolved(f, item):
    return HAND_RESOLVED.get((f, item))


def renamed_twin(base):
    return RENAMED_TWINS.get(base)


def _candidate_names(item):
    """条目名的三种形态：原样 → `<..> for Name` 剥离的 Name → `for Name` 剥离的 Name。

    两侧（孪生/参考版）共用：`Drop for SubEntryV` 这类 impl 条目要先剥出 `SubEntryV`
    才能命中 CARRIER 表（R5 实测踩过：标识符守卫放在 CARRIER 之前会误吞）。
    """
    out = [item]
    for pat in (r">\s*(\w+)\s+for\s", r"\bfor\s+(\w+)(?:\s|\b)"):
        m = re.search(pat, item)
        if m and m.group(1) not in out:
            out.append(m.group(1))
    return out


# **载体条目**（σ 显式替换 = L12 的机制；L13 用 update_cxt/refresh）。这些不是"没做完的
# 活"，是「两代内核」本身：移植它们等于换载体（B 档，需用户批准，plan §6.1 有 5 轮失败史）。
# 标 CARRIER 与 ARCH-DIVERGED 区分开，避免和"可回填的缺口"混在一起数。
CARRIER_ITEMS = {
    "SubstV", "SubEntryV", "Drop for SubEntryV", "SpecSolve", "SUBSTV_ALIVE", "VSUB_REGS",
    "vsub_reclaim", "lookup_hit", "compose", "cons_all", "mentions_level", "occurs_transitive",
    "wrap_sub", "push_env", "env_slots", "visit_rigid", "wrap_sp",
    # 2026-11-27 R11：`walk_con` 与孪生 `walk_pat` 是**同一职责、不同精化载体**
    # （L12 逐列下传 σ 32 处 wrap_sub/refine_acc；L13 走 update_cxt 13 处），
    # 不是纯改名 ⇒ 归载体档，不归 RENAMED。
    "walk_con",
    # `val_mentions_lvl` 是 `walk_con` 的 occurs 守卫（L12 在构造子分支里用它判「构造子值
    # 是否引用被解层级」）。它随 `walk_con` 一起消失 ⇒ 同属载体家族。
    "val_mentions_lvl",
    # R17：simpl_decl / vapp_ok / force_deep 是**通用工具**（与 σ 无关），L13 有不同名的对应
    # 实现（declb_of / is_appliable / 内联 force），已移入 RENAMED_TWINS。
    "frcs", "frcs_env", "force_arg", "is_empty", "extend", "has",
}
CARRIER_REASON = (
    "σ 显式替换载体（L12 的 SubstV/VSub/frcs 家族）：L13 的精化载体是 update_cxt/refresh，"
    "移植这条等于换内核 = plan §6.1 的 B 档（5 轮失败史：prelude 28× 慢、12k 层 meta 解链栈溢出、"
    "GADT 覆盖误报）。按 §1.2 登记为 ARCH-DIVERGED 的**载体分叉**，不在 A 档范围内"
)


def twin_alive(next_):
    return _chapter(next_) in TWIN_PRODUCT_LAYERS


_LAYER_CACHE = {}


def _layer_texts(root):
    """(rel, text) 全层缓存（按 root 目录缓存，跨条目复用）。"""
    if root in _LAYER_CACHE:
        return _LAYER_CACHE[root]
    out = []
    for dirpath, _, files in os.walk(root):
        for fn in files:
            if not fn.endswith(".rs"):
                continue
            p = os.path.join(dirpath, fn)
            rel = os.path.relpath(p, root).replace("\\", "/")
            try:
                out.append((rel, io.open(p, encoding="utf-8").read()))
            except Exception:
                pass
    _LAYER_CACHE[root] = out
    return out


def relocated_to(next_, item, this_file):
    """条目是否**只换了个文件**（同层其它 .rs 里出现同名标识符）。

    这是 plan §1.2 的 MORPHOSIS 判定：条目没消失，只是搬家。返回落点相对路径或 None。
    只接受纯标识符名（函数/类型/常量），impl 条目前缀先剥掉。
    """
    m = re.search(r">\s*(\w+)\s+for\s", item)
    base = m.group(1) if m else item
    if not re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", base):
        return None
    # **泛用名不参与搬家判定**（R17 修）：`go`/`new`/`Val`/`Tm`/`Infer`/`Val` 这种名字
    # 在任何一个文件里都必然能找到定义，按它判「搬家」等于把所有条目都判成搬家。
    # 只对**有辨识度的名字**（长度 ≥7 或含下划线）做搬家判定。
    if len(base) < 7 and "_" not in base:
        return None
    # `next_` 是**章名**（"L13_namespace"），不是路径——历史代码里曾被直接当下标用。
    root = next_ if "/" in next_ or os.sep in next_ else os.path.join("src", next_)
    # **要求"是定义，不是任意出现"**（R12 修）：早先只用 `\bname\b` 全文搜索，会把
    # 无关的局部变量/注释命中（`frame` 命中 Tarjan SCC 循环里的 `frame`）。
    # 现在只认这些形态：`fn name`、`struct/enum/trait/type/const/static/union name`、
    # `impl ... for name`、`name:`（结构体字段）、`name =`（const/type 别名）。
    def_pats = [
        r"\bfn\s+" + re.escape(base) + r"\b",
        r"\b(?:struct|enum|trait|type|const|static|union)\s+" + re.escape(base) + r"\b",
        r"\bimpl[^\n]*\bfor\s+" + re.escape(base) + r"\b",
        r"\b" + re.escape(base) + r"\s*:",
        r"\b" + re.escape(base) + r"\s*=",
    ]
    pat = re.compile("|".join(def_pats))
    for rel, txt in _layer_texts(root):
        if rel == this_file:
            continue
        if pat.search(txt):
            return rel
    return None


def classify(prev, next_, f, item, status="changed"):
    """返回 (结论, 理由)。

    `status` 是账本里的 status 列：`changed` = 条目在本层**存在**（有删除行 = 形态改写，
    属 C2 载体面）；`missing` = 同名条目在本层找不到（才是真缺口候选）。
    """
    ch = _chapter(next_)
    if f.startswith("bump_spine_iter"):
        if not twin_alive(next_):
            return ("FROZEN", "孪生引擎已封印（feature 默认关、parity 编空、lib 零引用），只登记不回填")
        if status == "changed":
            return ("MORPHOSIS",
                    "条目在 L13 孪生里**存在**、只是按本层值/项表示改写（C2 载体面："
                    "Span<SmolStr>/4 元 Sum/Nat/Call/index SumCase），不是缺口")
        # L13：先判"是否只是换文件"，再判是否 L12 独有机制，剩下的才是真缺口。
        #
        # 条目名有三种形态，按**从精确到宽松**依次试，避免「Drop for SubEntryV」
        # 这类 impl 条目被标识符守卫误吞（R5 实测踩过一次）：
        #   1. `item` 原样（`Drop for SubEntryV`、`<'a> Walk<'a>`）
        #   2. `<..> for Name` 剥离后的 Name
        #   3. `for Name`（无尖括号）剥离后的 Name
        candidates = [item]
        for pat in (r">\s*(\w+)\s+for\s", r"\bfor\s+(\w+)(?:\s|\b)"):
            m = re.search(pat, item)
            if m and m.group(1) not in candidates:
                candidates.append(m.group(1))
        for cand in candidates:
            if cand in L12_ONLY_MECHANISMS:
                return ("REPLACED", L12_ONLY_MECHANISMS[cand])
            if cand in CARRIER_ITEMS:
                return ("CARRIER", CARRIER_REASON)
        base_item = candidates[0]
        for cand in candidates:
            if re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", cand):
                base_item = cand
                break
        else:
            # 全是非标识符（impl/enum 头）：按形态差异登记，不是缺口。
            return ("MORPHOSIS", "非标识符条目（impl/enum 头或其内部写法）：按形态差异登记，不是缺口")
        # 先看是不是"改了名"（语义对应、只是名字不同）——比"换文件"更强的一档。
        rn = renamed_twin(base_item)
        if rn and (rn[0] != base_item or rn[1]):
            return ("RENAMED", "L12 的 %s 在 L13 对应 %s——%s" % (base_item, rn[0], rn[1] if len(rn) > 1 else ""))
        loc = relocated_to(next_, item, f)
        if loc:
            return ("MORPHOSIS",
                    "同名条目在 L13 同层其它文件里（%s）——搬家不是缺口，回归由该文件的测试覆盖" % loc)
        # 先查人工裁定表（R18）：这些名字太短/太常见，逐条读过实现后给了结论。
        hr = hand_resolved(f, item)
        if hr:
            return hr
        # 泛用名（`walk`/`drop`/`Fuel`/`BUDGET`/`std`…）无法可靠判定是"搬家"还是"消失"：
        # 它们在任何一个文件里都能找到同名定义。这类**不下"真缺口"结论**，
        # 归入"泛用名，需人工复核"档（`*_triage_needed.md` 的候选）。
        if len(base_item) < 7 and "_" not in base_item:
            return ("GENERIC-NAME",
                    "泛用名（长度 <7 且无下划线）：同名定义在任意文件里都可能出现，"
                    "自动判定不可靠 ⇒ 归入人工复核候选，不判为缺口也不判为搬家")
        return ("ARCH-DIVERGED",
                "L13 孪生是 LSP 默认引擎（lib.rs lsp_default → Engine::Twin，非 feature-gated），"
                "该条目在本层同名搜索也找不到：真缺口，按 plan §6.3 与参考版同等待遇登记，待 P2/P3 回填")
    # 载体条目即使是 `changed`（存在但被按本层载体改写）也**不是**本章新特性。
    # R12 发现的顺序 bug：`changed` 在孪生分支里短接到 MORPHOSIS，但参考版分支没有
    # 这个短接，于是 `frcs`（changed）落到 FEATURE（= 「本章新特性」）——错得离谱。
    #
    # **同样只对目标层生效**（否则 L09 里同名的 `Subst`/`frcs` 会被一起改掉）。
    if _chapter(next_) in REF_SIDE_SCOPED_LAYERS:
        for cand in _candidate_names(item):
            if cand in L12_ONLY_MECHANISMS:
                return ("REPLACED", L12_ONLY_MECHANISMS[cand])
            if cand in CARRIER_ITEMS:
                return ("CARRIER", CARRIER_REASON)
    # 章名重命名：L07_DEBUG_ON -> L08_DEBUG_ON 等
    m = re.search(r"^(L\d\d)_(DEBUG_ON|LOOP)", item)
    if m:
        return ("RENAME", "章名重命名 %s_* → %s_*（调试开关随层改名）" % (m.group(1), ch))
    if item in ("span_from_name", "unify", "unify_sp", "unify_iter", "rename_iter", "pretty", "raw_span"):
        return ("PATH", "crate 路径/模块前缀改名（L0N_sum_type → %s），逻辑不变" % next_)
    # 参考版侧：missing 的条目先判"是否搬了家"。L13 的 observe.rs 整文件就是这类
    # 典型（它的 push_hover/push_inlay_hint 内联在 elaboration.rs，见 L13-triage §5.1）。
    # 只有**本层确实找不到**的才算"参考版缺口"（ARCH-DIVERGED 的参考版对应物），
    # 否则它本来就只是形态差异，不该被算成"本章新特性"。
    #
    # **只对正在重构的层生效**（`REF_SIDE_SCOPED_LAYERS`）：其它层的 allow 文件保持
    # 原样，避免"改一层顺手改坏另一层的门禁口径"。
    # **改名对与载体表对 `changed` 同样适用**（R17 修）：`changed` 只说明「条目在本层存在
    # 但被改写」——如果本层的对应实现**换了名字**（`simpl_decl`→`declb_of`），它就是
    # RENAMED 而不是「本章新特性」。R12 只给载体表补了这个口子，本轮补上改名表。
    # **`missing-file` 必须走"真缺口"路径（R31 修）**：整个 L12 文件在本层不存在时，
    # 它里面的条目**不能**默认判成 FEATURE（= 「本章新特性」）——L13 侧根本没有它们。
    # 先试搬家/改名，找不到才落 ARCH-DIVERGED。`observe.rs` 的 21 条即属此类。
    if status == "missing-file" and _chapter(next_) in REF_SIDE_SCOPED_LAYERS:
        rn = renamed_twin(item)
        if rn and rn[1] and (rn[0] != item or rn[1]):
            return ("RENAMED", "参考版侧（整文件缺失）：L12 的 %s 在 L13 对应 %s——%s"
                    % (item, rn[0], rn[1]))
        loc = relocated_to(next_, item, f)
        if loc:
            return ("MORPHOSIS",
                    "参考版侧（整文件缺失）：同名条目在 L13 的其它文件里（%s）——搬家不是缺口" % loc)
        # 人工裁定表优先（R32）：这 4 条经实测确认是**内联**（不是缺口），
        # 逐条读过 L13 实现后写进 HAND_RESOLVED。
        hr = hand_resolved(f, item)
        if hr:
            return hr
        if len(item) < 7 and "_" not in item:
            return ("GENERIC-NAME",
                    "泛用名（长度 <7 且无下划线）+ 整文件缺失：自动判定不可靠，归入人工复核候选")
        if f == "tests.rs":
            # R33：87 条 tests.rs 条目。**其中 71 条已作为集成测试回灌**（
            # tests/l13_inherited_from_l12{,_b,_c}.rs，39 + 32），只是账本只扫
            # src/L13_namespace/，看不到 tests/ 目录。剩下 16 条打 L12 内部 API
            # （Val::/Tm::/Subst/sigma.occurs_transitive），属载体差异。
            return ("ARCH-DIVERGED",
                    "L12 tests.rs 的 %s：账本按「层内同名文件」比，L13 没有 src/L13_namespace/tests.rs；"
                    "该用例已回灌到 tests/l13_inherited_from_l12*.rs（集成层），"
                    "或者因直接打 L12 内部表示（Val/Tm/Subst）而无法搬 —— 逐条见 R33 日志" % item)
        return ("ARCH-DIVERGED",
                "参考版侧：L12 的 %s 在 L13 **整文件不存在且找不到同名去处** —— 真缺口"
                "（observe.rs 的观察面在 L13 是内联进 elaboration.rs 的，只有少数几项连带消失）"
                % item)

    if not f.startswith("tests") and _chapter(next_) in REF_SIDE_SCOPED_LAYERS:
        # 改名对同样适用于参考版侧（`walk_con`→`walk_pat` 在两侧都成立：L12 的
        # `pattern_match::walk_con` 与 L13 的 `walk_pat` 是同一职责）。
        rn = renamed_twin(item)
            # 只有带理由的改名对才算 RENAMED（空理由 = 职责相近但载体不同，交给后面的档）。
        if rn and rn[1] and (rn[0] != item or rn[1]):
            return ("RENAMED", "参考版侧：L12 的 %s 在 L13 对应 %s——%s"
                    % (item, rn[0], rn[1]))
        if status != "changed":
            pass
        # 载体条目在参考版侧同样是 CARRIER（不是"本章新特性"）：`walk_con`/`frcs`/
        # `occurs_transitive` 这批是 σ 家族，L13 参考版要么没有、要么换了载体。
        for cand in _candidate_names(item):
            if cand in L12_ONLY_MECHANISMS:
                return ("REPLACED", L12_ONLY_MECHANISMS[cand])
            if cand in CARRIER_ITEMS:
                return ("CARRIER", CARRIER_REASON)
        loc = relocated_to(next_, item, f)
        if loc:
            return ("MORPHOSIS",
                    "参考版侧：同名条目在 L13 的其它文件里（%s）——搬家不是缺口" % loc)
        if item in REF_API_REPLACED:
            return ("REPLACED", REF_API_REPLACED[item])
    return ("FEATURE", FEATURES.get(ch, "本章增量"))

out_dir = "docs/inheritance"
for prev, next_, ledger, allow in LEDGERS:
    rows = io.open(os.path.join(out_dir, ledger), encoding="utf-8").read().strip().split("\n")[1:]
    lines = ["# 继承门禁白名单（%s ← %s）" % (next_, prev),
             "# 每行：文件<TAB>条目<TAB>结论<TAB>理由",
             "# 结论取值：FEATURE(本章新特性) / RENAME(章名重命名) / PATH(路径改名) /",
             "#           FROZEN(孪生封印) / REPLACED(本章主动替换/本层无该机制) / MOTION(合并移位) /",
             "#           MORPHOSIS(同名不同形/换文件) / ARCH-DIVERGED(载体分叉或产品路径孪生真缺口)",
             "# 由 tools/gen_allow.py 从账本生成；条目消失或变 identical 时本行必须删除。"]
    counts = {}
    for line in rows:
        c = line.split("\t")
        if len(c) < 7 or c[5] == "identical":
            continue
        verdict, reason = classify(prev, next_, c[0], c[2], c[5])
        counts[verdict] = counts.get(verdict, 0) + 1
        lines.append("%s\t%s\t%s\t%s" % (c[0], c[2], verdict, reason))
    io.open(os.path.join(out_dir, allow), "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")
    keys = ("FROZEN", "CARRIER", "RENAMED", "REPLACED", "MORPHOSIS",
            "ARCH-DIVERGED", "GENERIC-NAME", "FEATURE", "RENAME", "PATH")
    print("%-14s %s" % (allow, " / ".join("%d %s" % (counts.get(k, 0), k) for k in keys if counts.get(k)))
);
