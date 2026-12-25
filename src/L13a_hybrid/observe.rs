//! observe：L12 参考版的观察面（L11 observe.rs 的平移，逐项继承）。
//!
//! 契约见 super::surface：表里只放 owned Span<()> + String；push 期用站点
//! 上下文把值引读成串（quote → pretty_tm），消费端不再需要 live Val。
//!
//! 与 L06 的差异：
//! - 引读要传 decl 表（quote 签名 quote(&Decls, Lvl, Val)）；
//! - Value 是按值 Val（不是 Rc<Val>），故渲染/校验接口收 Val；
//! - 多一条构造子 hover（限定键 E.c，按 key 记忆化渲染串）；
//! - 登记面用 Infer 侧的旁表（decl_spans / decl_pretty）承载 def/enum 的
//!   span 与登记期渲染串，不动 cxt::DeclEntry 的所有构造点。
//!
//! 总闸 lsp_collect 默认 false（与 L13 相反：L07 的 run/bench 口径不带渲染）。

use std::rc::Rc;

use smol_str::SmolStr;

use crate::parser_lib::{Span, ToSpan};

/// 从名字造一个零 span（显示用途：pretty 只需要 `data`）。
fn span_from_name(name: &str) -> Span<SmolStr> {
    let mut s: Span<SmolStr> = crate::L13a_hybrid::empty_span(SmolStr::new(""));
    s.data = SmolStr::new(name);
    s
}

use super::parser::syntax::Decl;
use super::syntax::Locals;
use super::surface::{inlay_label, split_issue_lines, HoverEntry, LspSurface, SurfaceQuery};
use super::*;

impl Infer {
    /// 悬停条目是否要采：采集总闸 + 可选的按偏移采集过滤。
    #[inline]
    pub(crate) fn hover_wanted(&self, span: Span<()>) -> bool {
        self.lsp_collect && self.hover_query.map_or(true, |q| span.contains(q))
    }

    /// inlay 条目是否要采：采集总闸 + 可选的可见区过滤。
    #[inline]
    pub(crate) fn inlay_wanted(&self, offset: u32) -> bool {
        self.lsp_collect && self.inlay_query.map_or(true, |(lo, hi)| offset >= lo && offset <= hi)
    }

    /// push 期渲染：站点上下文引读 + pretty（与 run 的 println 同管线）。
    pub(crate) fn render_val(&self, cxt: &Cxt, v: Val) -> String {
        // 方案 3（形状认回 decl）：类型里的卡住 match 若能按形状认回某个 def，
        // 就打回 `g n` 而不是 `match n { … }`——无类型注解的 def 也因此保真。
        if let Some(s) = self.render_by_shape(cxt, v.clone()) {
            return s;
        }
        let q = self.quote(cxt.decl(), cxt.lvl, v);
        pretty_tm(0, cxt.names(), &q)
    }

    /// 形状认回：逐层剥离 Π，若余定义域是能认回 def 的 `Val::Match`，就合成
    /// `head args` 形态的项；否则返回 None（调用方回落到普通引读）。
    fn render_by_shape(&self, cxt: &Cxt, vtyp: Val) -> Option<String> {
        if self.decl_shapes.borrow().is_empty() {
            return None;
        }
        let decl = cxt.decl();
        // 剥 Π：收集 binder 名与域（显示用）
        let mut t = self.force(decl, vtyp);
        let mut l = cxt.lvl;
        let mut binders: Vec<(String, Val)> = Vec::new();
        loop {
            match t {
                Val::Pi(name, _, dom, cod) => {
                    binders.push((name.data.to_string(), (*dom).clone()));
                    let u = Val::vvar(l);
                    t = self.force(decl, self.closure_apply(decl, &cod, u));
                    l = l + 1;
                }
                ref m @ Val::Match(..) => {
                    let head = super::shape::match_to_decl(self, m)?;
                    let Val::Match(scrut, _, _, pending) = m else { return None };
                    // 尾部：`head scrut args…`
                    let mut tail = Tm::App(
                        Box::new(Tm::Decl(SmolStr::new(&head)),
                        ),
                        Box::new(self.quote(decl, l, (**scrut).clone())),
                        super::parser::syntax::Icit::Expl,
                    );
                    for (u, i) in pending.iter() {
                        tail = Tm::App(
                            Box::new(tail),
                            Box::new(self.quote(decl, l, u.clone())),
                            *i,
                        );
                    }
                    // 重新套上 Π（域用 normal quote）
                    let mut tm = tail;
                    for (bname, dom) in binders.iter().rev() {
                        tm = Tm::Pi(
                            span_from_name(bname),
                            super::parser::syntax::Icit::Expl,
                            Rc::new(self.quote(decl, l, dom.clone())),
                            Rc::new(tm),
                        );
                    }
                    // 名字表不需要手工前置：pretty 的 Pi 臂会按每层 binder 的
                    // name_span 自行 `fresh` + `prepend`，正好与这条 Pi 链对齐。
                    return Some(pretty_tm(0, cxt.names(), &tm));
                }
                _ => return None,
            }
        }
    }

    /// 登记处类型渲染 + final 判定（引出项无未解 meta 时，串与使用处实时渲染
    /// 一致，可直接复用）。
    pub(crate) fn render_typ_pretty(&self, cxt: &Cxt, v: Val) -> (String, bool) {
        // 方案 3：先试形状认回（无类型注解的 def 也走这里）。
        if let Some(s) = self.render_by_shape(cxt, v.clone()) {
            return (s, true);
        }
        let q = self.quote(cxt.decl(), cxt.lvl, v);
        let fin = !self.tm_has_unsolved_meta(&q);
        (pretty_tm(0, cxt.names(), &q), fin)
    }

    /// 项里是否有未解 meta（迭代走查、零分配）。
    pub(crate) fn tm_has_unsolved_meta(&self, t: &Tm) -> bool {
        let mut stack: Vec<&Tm> = vec![t];
        while let Some(x) = stack.pop() {
            match x {
                Tm::Var(_)
                | Tm::Decl(_)
                | Tm::U(_)
                | Tm::LiteralType
                | Tm::LiteralIntro(_)
                | Tm::Prim(_) => {}
                Tm::Obj(x, _) | Tm::AppPruning(x, _) => stack.push(x),
                Tm::Lam(_, _, b) => stack.push(b),
                Tm::App(f, a, _) => {
                    stack.push(f);
                    stack.push(a);
                }
                Tm::Pi(_, _, a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                Tm::Let(_, a, t2, u) => {
                    stack.push(a);
                    stack.push(t2);
                    stack.push(u);
                }
                Tm::Meta(m) => {
                    if matches!(self.lookup_meta(*m), MetaEntry::Unsolved(_)) {
                        return true;
                    }
                }
                Tm::Sum(_, params, _) => {
                    for (_, tm, ty, _) in params {
                        stack.push(tm);
                        stack.push(ty);
                    }
                }
                Tm::SumCase { typ, datas, .. } => {
                    stack.push(typ);
                    for (_, tm, _) in datas {
                        stack.push(tm);
                    }
                }
                Tm::Match(scrut, arms) => {
                    stack.push(scrut);
                    for (_, body) in arms {
                        stack.push(body);
                    }
                }
            }
        }
        false
    }

    /// 深度扫描：项（以及已解 meta 的解值）里第一个**源码 `_` 洞**创建的未解 meta。
    ///
    /// 与上面的 `tm_has_unsolved_meta` 不同：那个是 inlay 渲染前的快筛，只看
    /// `Tm::Meta` 槽本身是否 Unsolved（quote 已经把 solved 展开）；这里用于
    /// def 体检查后的「未求解 hole」判定，必须**跟随 `Solved` 的解值**——
    /// 解值里可能还嵌着别的未解 meta（L13 的 `no_metas` 同口径）。
    ///
    /// 只认 `meta_hole` 标记的 meta（源码 `_` 创建）。L13 的 no_metas 扫全部
    /// 未解 meta；L13a 的隐参/trait_wrap 路径还有历史遗留的未解 meta（被
    /// best-effort unify 放过，见 docs/l13a-correctness-2026-12-17.md §2.5），
    /// 直接全量扫描会把 hdl-ops prelude 的合法声明也拦下。hole 判定只针对用户
    /// 写下的 `_`，与「未求解 hole 检查」语义一致。
    ///
    /// 指针去重防共享子图/间接 meta 环；迭代走查防深链爆栈。
    pub(crate) fn first_unsolved_hole_meta_in_tm<'a>(
        &'a self,
        decl: &'a Decls,
        t: &'a Tm,
    ) -> Option<MetaVar> {
        use rustc_hash::FxHashSet;
        // 非空 spine 的已解 Flex 走 quote 回退（与 L13 val_no_metas 同款）；
        // level 只影响 de Bruijn 打印，取足够大的值避免 lvl2ix 下溢。
        const NM_QUOTE_LVL: Lvl = Lvl(u32::MAX / 2);
        let mut seen_tm: FxHashSet<usize> = FxHashSet::default();
        let mut seen_val: FxHashSet<usize> = FxHashSet::default();
        let mut tm_stack: Vec<&'a Tm> = vec![t];
        let mut val_stack: Vec<&'a Val> = Vec::new();
        loop {
            while let Some(x) = tm_stack.pop() {
                if !seen_tm.insert(x as *const Tm as usize) {
                    continue;
                }
                match x {
                    Tm::Var(_)
                    | Tm::Decl(_)
                    | Tm::U(_)
                    | Tm::LiteralType
                    | Tm::LiteralIntro(_)
                    | Tm::Prim(_) => {}
                    Tm::Obj(h, _) | Tm::AppPruning(h, _) => tm_stack.push(h.as_ref()),
                    Tm::Lam(_, _, b) => tm_stack.push(b.as_ref()),
                    Tm::App(f, a, _) => {
                        tm_stack.push(f.as_ref());
                        tm_stack.push(a.as_ref());
                    }
                    Tm::Pi(_, _, a, b) => {
                        tm_stack.push(a.as_ref());
                        tm_stack.push(b.as_ref());
                    }
                    Tm::Let(_, a, b, c) => {
                        tm_stack.push(a.as_ref());
                        tm_stack.push(b.as_ref());
                        tm_stack.push(c.as_ref());
                    }
                    Tm::Meta(m) => match self.lookup_meta(*m) {
                        MetaEntry::Unsolved(_) => {
                            if self.meta_hole.get(m.0 as usize).copied().unwrap_or(false) {
                                return Some(*m);
                            }
                        }
                        MetaEntry::Solved(sol, _) => val_stack.push(sol),
                    },
                    Tm::Sum(_, params, _) => {
                        for (_, v, ty, _) in params.iter() {
                            tm_stack.push(v);
                            tm_stack.push(ty);
                        }
                    }
                    Tm::SumCase { typ, datas, .. } => {
                        tm_stack.push(typ.as_ref());
                        for (_, v, _) in datas.iter() {
                            tm_stack.push(v);
                        }
                    }
                    Tm::Match(scrut, arms) => {
                        tm_stack.push(scrut.as_ref());
                        for (_, b) in arms.iter() {
                            tm_stack.push(b);
                        }
                    }
                }
            }
            let Some(v) = val_stack.pop() else { break };
            if !seen_val.insert(v as *const Val as usize) {
                continue;
            }
            match v {
                Val::Flex(m, sp) => match self.lookup_meta(*m) {
                    MetaEntry::Unsolved(_) => {
                        if self.meta_hole.get(m.0 as usize).copied().unwrap_or(false) {
                            return Some(*m);
                        }
                        // 非 hole 的未解 meta 本身不报——但它 spine 的实参里可能还
                        // 引用了未求解的 hole meta，继续走查。
                        for (a, _) in sp.iter() {
                            val_stack.push(a);
                        }
                    }
                    MetaEntry::Solved(sol, _) => {
                        if sp.is_empty() {
                            val_stack.push(sol);
                        } else {
                            let q = self.quote(decl, NM_QUOTE_LVL, Val::Flex(*m, sp.clone()));
                            if let Some(r) = self.first_unsolved_hole_meta_in_tm(decl, &q) {
                                return Some(r);
                            }
                        }
                    }
                },
                Val::Rigid(_, sp) | Val::Decl(_, sp) | Val::Prim(_, sp) => {
                    for (a, _) in sp.iter() {
                        val_stack.push(a);
                    }
                }
                Val::Obj(o, _, sp) => {
                    val_stack.push(o.as_ref());
                    for (a, _) in sp.iter() {
                        val_stack.push(a);
                    }
                }
                Val::Lam(_, _, cl) => {
                    for e in cl.0.iter() {
                        val_stack.push(e);
                    }
                    tm_stack.push(cl.1.as_ref());
                }
                Val::Pi(_, _, dom, cl) => {
                    val_stack.push(dom.as_ref());
                    for e in cl.0.iter() {
                        val_stack.push(e);
                    }
                    tm_stack.push(cl.1.as_ref());
                }
                Val::U(_) | Val::LiteralType | Val::LiteralIntro(_) => {}
                Val::Sum(_, params, _) => {
                    for (_, a, ty, _) in params.iter() {
                        val_stack.push(a.as_ref());
                        val_stack.push(ty.as_ref());
                    }
                }
                Val::SumCase { typ, datas, .. } => {
                    val_stack.push(typ.as_ref());
                    for (_, a, _) in datas.iter() {
                        val_stack.push(a.as_ref());
                    }
                }
                Val::Match(scrut, env, cases, pending) => {
                    val_stack.push(scrut.as_ref());
                    for e in env.iter() {
                        val_stack.push(e);
                    }
                    for (_, b) in cases.iter() {
                        tm_stack.push(b);
                    }
                    for (a, _) in pending.iter() {
                        val_stack.push(a);
                    }
                }
                Val::VSub(inner, _) => val_stack.push(inner.as_ref()),
            }
        }
        None
    }

    // ── 观察面 push 方法 ──────────────────────────────────────────────────

    /// 观察面 hover：(使用处 span, 定义处 span, 渲染串)。
    pub(crate) fn push_hover(&mut self, cxt: &Cxt, t_span: Span<()>, def_span: Span<()>, v: Val) {
        if !self.hover_wanted(t_span) {
            return;
        }
        let rendered = self.render_val(cxt, v);
        self.hover_table.push((t_span, def_span, rendered));
    }

    /// 已有渲染串的 hover（def 定义处：渲染一次喂两处消费）。
    pub(crate) fn push_hover_rendered(&mut self, t_span: Span<()>, def_span: Span<()>, rendered: &str) {
        if !self.hover_wanted(t_span) {
            return;
        }
        self.hover_table.push((t_span, def_span, rendered.to_owned()));
    }

    /// 全局名使用处 hover：登记期串 final 时直取缓存，否则实时渲染。
    pub(crate) fn push_hover_decl(&mut self, cxt: &Cxt, t_span: Span<()>, key: &str, v: Val) {
        if !self.hover_wanted(t_span) {
            return;
        }
        let entry_span = self.decl_spans.get(key).copied().unwrap_or_else(|| empty_span(()));
        if let Some((s, true)) = self.decl_pretty.get(key) {
            self.hover_table.push((t_span, entry_span, (**s).clone()));
            return;
        }
        let rendered = self.render_val(cxt, v);
        self.hover_table.push((t_span, entry_span, rendered));
    }

    /// 构造子使用处 hover（SumCase / Obj 限定键）：闭合值的渲染与站点上下文
    /// 无关，按限定键记忆化。
    pub(crate) fn push_ctor_hover(&mut self, cxt: &Cxt, t_span: Span<()>, key: &str, v: Val) {
        if !self.hover_wanted(t_span) {
            return;
        }
        let def_span = self.decl_spans.get(key).copied().unwrap_or_else(|| empty_span(()));
        if let Some(s) = self.ctor_pretty.get(key) {
            self.hover_table.push((t_span, def_span, (**s).clone()));
            return;
        }
        let rendered = self.render_val(cxt, v);
        self.hover_table.push((t_span, def_span, rendered.clone()));
        self.ctor_pretty.insert(SmolStr::new(key), Rc::new(rendered));
    }

    /// inlay：含未解 meta 的类型跳过，标签超 80 字符截断。
    pub(crate) fn push_inlay_hint(&mut self, cxt: &Cxt, offset: u32, v: Val) {
        if !self.inlay_wanted(offset) {
            return;
        }
        let q = self.quote(cxt.decl(), cxt.lvl, v);
        if self.tm_has_unsolved_meta(&q) {
            return;
        }
        let label = inlay_label(&pretty_tm(0, cxt.names(), &q));
        self.push_inlay_label(offset, label);
    }

    /// 已渲染的 inlay（def 返回类型：peel/quote/names 由调用方拼好）。
    pub(crate) fn push_inlay_label(&mut self, offset: u32, label: String) {
        if !self.inlay_wanted(offset) {
            return;
        }
        // 同一 (offset, label) 只留一条：class 的 Phase A 校验 + create 体复检、
        // inherent impl 的限定 def + 字典 def 会对同一源码 let 重跑 check/infer，
        // 每次都要 push。inlay 是源码位置上的展示（同位置同文本多一条没有意义）。
        if self.inlay_hint_table.iter().any(|(o, l)| *o == offset && l == &label) {
            return;
        }
        self.inlay_hint_table.push((offset, label));
    }

    /// 该名字 span 是否是宏转写器的模板字面量（= 整个宏调用区间）：splice_transcriber
    /// 把模板 token 的 span 改写成整个调用区间（诊断锚点），它不是源码里一个
    /// 真实的标识符 token——不能拿它的 end_offset 当 inlay 锚点。
    pub(crate) fn is_macro_template_span(&self, span: &Span<SmolStr>) -> bool {
        self.macro_invocation_spans
            .iter()
            .any(|&(s, e)| span.start_offset == s && span.end_offset == e)
    }

    /// println 观察条目。
    pub(crate) fn push_println_span(&mut self, span: Span<()>, rendered: &str) {
        if !self.lsp_collect {
            return;
        }
        self.println_spans.push((span, rendered.to_owned()));
    }

    /// 自检行排水（只读：L07 把 CheckIssues 当用户可见值打印，不能清空）。
    pub(crate) fn drain_check_issues(&mut self, decl_idx: usize) {
        if !self.lsp_collect {
            return;
        }
        // 先在借用下读长度并直接切出增量后缀：原先每次调用（LSP 每个顶层 decl 一次）
        // 在比较游标之前就整串 clone() 全部 CheckIssues，无新告警也白拷全文。
        let fresh: Vec<String> = {
            let map = self.mutable_map.borrow();
            let Some(Val::LiteralIntro(s)) = map.get("CheckIssues") else {
                return;
            };
            let mut start = self.issue_drained;
            if start > s.data.len() {
                start = 0;
            }
            if start == s.data.len() {
                return;
            }
            while start < s.data.len() && !s.data.is_char_boundary(start) {
                start += 1;
            }
            let slice = &s.data[start..];
            self.issue_drained = s.data.len();
            split_issue_lines(slice).map(|l| l.to_owned()).collect()
        };
        for line in fresh {
            self.check_issue_lines.push((decl_idx, line));
        }
    }

    /// 失败 decl 的名字集记入通道。
    pub fn note_failed_decl(&mut self, d: &Decl) {
        for n in super::surface::failed_decl_names(d) {
            if !self.failed_decls.contains(&n) {
                self.failed_decls.push(n);
            }
        }
    }

    /// 单通道克隆（LSP 单请求用）：只付一张表的代价（与 L13
    /// `surface.rs` 同名接口对齐）。
    #[inline]
    pub fn lsp_hover(&self) -> Vec<HoverEntry> {
        self.hover_table.clone()
    }

    /// 见 [`Self::lsp_hover`]。
    #[inline]
    pub fn lsp_completion(&self) -> Vec<(Span<()>, String)> {
        self.completion_table.clone()
    }

    /// 见 [`Self::lsp_hover`]。
    #[inline]
    pub fn lsp_inlay(&self) -> Vec<(u32, String)> {
        self.inlay_hint_table.clone()
    }

    /// 应用一次查询口径（`SurfaceQuery`：光标 + inlay 可见区）。
    pub fn set_surface_query(&mut self, q: SurfaceQuery) {
        self.hover_query = q.hover;
        self.inlay_query = q.inlay;
    }

    /// println 通道（L13 口径：每个 println 体的 span + 渲染串）。
    pub fn println_spans(&self) -> Vec<(Span<()>, String)> {
        self.println_spans.clone()
    }

    /// 清空**显示类**观察表（hover / completion / inlay / 形状登记 / 构造子
    /// hover 渲染缓存）。与 L13 参考版 `clear_observation_tables` 同范围：
    /// 不动 decl 旁表（decl_spans / decl_pretty 是跨轮定位与渲染缓存）、
    /// 也不动 println / check_issues / failed_decls（由驱动逐 decl 排水）。
    pub fn clear_observation_tables(&mut self) {
        self.hover_table.clear();
        self.hover_table.shrink_to_fit();
        self.completion_table.clear();
        self.inlay_hint_table.clear();
        self.decl_shapes.borrow_mut().clear();
        self.ctor_pretty.clear();
    }

    /// 本轮 owned 快照（move 出内部 Vec，零克隆；供一次性文件驱动收尾使用）。
    pub fn take_lsp_surface(&mut self) -> LspSurface {
        LspSurface {
            hover: std::mem::take(&mut self.hover_table),
            completion: std::mem::take(&mut self.completion_table),
            inlay_hint: std::mem::take(&mut self.inlay_hint_table),
            println_spans: std::mem::take(&mut self.println_spans),
            check_issues: std::mem::take(&mut self.check_issue_lines),
            failed_decls: std::mem::take(&mut self.failed_decls),
        }
    }

    /// 本轮 owned 快照。
    pub fn lsp_surface(&self) -> LspSurface {
        LspSurface {
            hover: self.hover_table.clone(),
            completion: self.completion_table.clone(),
            inlay_hint: self.inlay_hint_table.clone(),
            println_spans: self.println_spans.clone(),
            check_issues: self.check_issue_lines.clone(),
            failed_decls: self.failed_decls.clone(),
        }
    }

    /// 同 path 内包含 offset 的最窄条目。
    pub fn hover_entry_at(&self, path_id: u32, offset: usize) -> Option<&HoverEntry> {
        self.hover_table
            .iter()
            .filter(|x| x.0.path_id == path_id)
            .filter(|x| x.0.contains(offset))
            .min_by_key(|x| x.0.end_offset - x.0.start_offset)
    }

    /// 局部 binder 的定义处 span：Locals 链按层回走（只在采集开启时调用）。
    pub(crate) fn local_binder_span(&self, cxt: &Cxt, blvl: Lvl) -> Span<()> {
        let mut cur = cxt.lvl.0;
        let mut ls = &cxt.locals;
        loop {
            cur -= 1;
            match ls {
                Locals::Here => return empty_span(()),
                Locals::Bind(prev, x, _) => {
                    if cur == blvl.0 {
                        return x.to_span();
                    }
                    ls = prev.as_ref();
                }
                Locals::Define(prev, x, _, _) => {
                    if cur == blvl.0 {
                        return x.to_span();
                    }
                    ls = prev.as_ref();
                }
            }
        }
    }

    /// 逐层剥 Π（返回余定义域、新层级、外→内参数名）。
    pub(crate) fn peel_pi_collect(&self, cxt: &Cxt, vtyp: Val) -> (Val, Lvl, Vec<String>) {
        let mut t = self.force(cxt.decl(), vtyp);
        let mut lvl = cxt.lvl;
        let mut peeled: Vec<String> = Vec::new();
        while let Val::Pi(name, _, _, cod) = t {
            peeled.push(name.data.to_string());
            let u = Val::vvar(lvl);
            t = self.force(cxt.decl(), self.closure_apply(cxt.decl(), &cod, u));
            lvl = lvl + 1;
        }
        (t, lvl, peeled)
    }
}
