use std::rc::Rc;

use crate::{
    list::List,
    parser_lib::{Span, ToSpan},
};
use smol_str::SmolStr;

use super::{
    Closure, Cxt, DeclTm, Error, Infer, Lvl, MetaEntry, MetaVar, Tm, Val,
    cxt::DeclEntry,
    empty_span, lvl2ix,
    parser::syntax::{Decl, Either, Icit, Raw},
    pattern_match::Compiler,
    pretty::pretty_tm,
    surface,
    typeclass::{Assertion, Instance},
    unification::PartialRenaming,
};
impl Infer {
    fn insert_go(&mut self, cxt: &Cxt, t: Tm, va: Val) -> Result<(Tm, Val), Error> {
        match self.force(cxt.decl(), va) {
            Val::Pi(_, Icit::Impl, a, b) => {
                let m = self.fresh_meta(cxt.decl(), cxt, (*a).clone());
                let mv = self.eval(cxt.decl(), &cxt.env, &m);
                self.insert_go(
                    cxt,
                    Tm::App(Box::new(t), Box::new(m), Icit::Impl),
                    self.closure_apply(cxt.decl(), &b, mv),
                )
            }
            va => Ok((t, va)),
        }
    }

    fn insert_t(&mut self, cxt: &Cxt, act: Result<(Tm, Val), Error>) -> Result<(Tm, Val), Error> {
        act.and_then(|(t, va)| self.insert_go(cxt, t, va))
    }

    /// 隐式参数插入；如果项本身已经是隐式 λ 则不再插入（用户显式给出了隐式参数）。
    pub(crate) fn insert(&mut self, cxt: &Cxt, act: Result<(Tm, Val), Error>) -> Result<(Tm, Val), Error> {
        act.and_then(|x| match x {
            (t @ Tm::Lam(_, Icit::Impl, _), va) => Ok((t, va)),
            (t, va) => self.insert_t(cxt, Ok((t, va))),
        })
    }

    fn insert_until_go(
        &mut self,
        cxt: &Cxt,
        name: Span<SmolStr>,
        t: Tm,
        va: Val,
    ) -> Result<(Tm, Val), Error> {
        match self.force(cxt.decl(), va) {
            Val::Pi(x, Icit::Impl, a, b) => {
                if x.data == name.data {
                    Ok((t, Val::Pi(x, Icit::Impl, a, b)))
                } else {
                    let m = self.fresh_meta(cxt.decl(), cxt, (*a).clone());
                    let mv = self.eval(cxt.decl(), &cxt.env, &m);
                    self.insert_until_go(
                        cxt,
                        name,
                        Tm::App(Box::new(t), Box::new(m), Icit::Impl),
                        self.closure_apply(cxt.decl(), &b, mv),
                    )
                }
            }
            _ => Err(Error::new(format!("no named implicit arg {}", name.data))),
        }
    }

    fn insert_until_name(
        &mut self,
        cxt: &Cxt,
        name: Span<SmolStr>,
        act: Result<(Tm, Val), Error>,
    ) -> Result<(Tm, Val), Error> {
        act.and_then(|(t, va)| self.insert_until_go(cxt, name, t, va))
    }

    pub fn check(&mut self, cxt: &Cxt, t: Raw, a: Val) -> Result<Tm, Error> {
        // 递归 let/match 的 body/臂体不并入当前节点的 span（避免深链二次
        // 扫描）；体内表达式由各自的 check/infer_expr 调用单独取 span。
        let sp = match &t {
            Raw::Let(..) | Raw::Match(..) => empty_span(()),
            _ => surface::raw_span(&t),
        };
        let has = sp.end_offset > sp.start_offset;
        let saved = self.current_span;
        if has {
            self.current_span = Some(sp);
        }
        let res = self.check_inner(cxt, t, a);
        self.current_span = saved;
        res.map_err(|e| e.with_span_if_none(if has { Some(sp) } else { saved }))
    }

    fn check_inner(&mut self, cxt: &Cxt, t: Raw, a: Val) -> Result<Tm, Error> {
        let decl = cxt.decl();
        match (t, self.force(decl, a)) {
            // λ 检查：命名隐式 `[x = e]` 对准同名隐式 Π；显式对显式
            (Raw::Lam(x, i, t), Val::Pi(x_t, i_t, a, b_closure))
                if (i_t == Icit::Impl && matches!(&i, Either::Name(n) if n == &x_t))
                    || i == Either::Icit(i_t) =>
            {
                let body = self.check(
                    &cxt.bind(x.clone(), Rc::new(self.quote(decl, cxt.lvl, (*a).clone())), (*a).clone()),
                    *t,
                    self.closure_apply(decl, &b_closure, Val::vvar(cxt.lvl)),
                )?;
                Ok(Tm::Lam(x, i_t, Rc::new(body)))
            }
            // 非 λ 项 against 隐式 Π：插入一个隐式绑定器
            (t, Val::Pi(x, Icit::Impl, a, b_closure)) => {
                let body = self.check(
                    &cxt.new_binder(super::tmspan(&x), Rc::new(self.quote(decl, cxt.lvl, (*a).clone()))),
                    t,
                    self.closure_apply(decl, &b_closure, Val::vvar(cxt.lvl)),
                )?;
                Ok(Tm::Lam(super::tmspan(&x), Icit::Impl, Rc::new(body)))
            }
            // let
            (Raw::Let(x, a, t, u), a_prime) => {
                let a_is_hole = matches!(a.as_ref(), Raw::Hole);
                let (a_checked, va, t_checked, vt) = if matches!(a.as_ref(), Raw::Hole) {
                    // 无类型注解的 let：直接推导 t 的类型，避免为 binder 造一个
                    // 闭合 meta。fresh_meta 的 close_ty 在 n 层嵌套 let 的 hole
                    // 链上是 O(n²)（每层都重建整条 Locals 的 Pi/Let 类型）；
                    // 深 let 探针 n=1000 从 ~168ms 降到 ~2.4ms。
                    let (t_checked, ty) = self.infer_expr(cxt, *t)?;
                    // 无注解 let 的推断类型**不物化为 Tm**（L07/L08 同款，2026-11-23）：
                    // 该 Tm 只被 `close_ty` 拼进 meta 类型的 `Tm::Let`，`eval(Tm::Let)` 不读它，
                    // `prune_ty`/`lams` 只在值层 Π 上工作，显示层用名字表的值——是死代码。
                    // 物化会把 2^n 的类型树写成项。占位 `Tm::U` 永不求值/打印。
                    let a_checked = Tm::U(0);
                    let vt = self.eval(decl, &cxt.env, &t_checked);
                    (a_checked, ty, t_checked, vt)
                } else {
                    let a_checked = self.check_ty(cxt, *a)?;
                    let va = self.eval(decl, &cxt.env, &a_checked);
                    let t_checked = self.check(cxt, *t, va.clone())?;
                    let vt = self.eval(decl, &cxt.env, &t_checked);
                    (a_checked, va, t_checked, vt)
                };
                // 观察面：let 绑定名定义处 hover；无注解 let 补推断类型 inlay。
                if self.lsp_collect {
                    if a_is_hole {
                        self.push_inlay_hint(cxt, x.to_span().end_offset, va.clone());
                    }
                    self.push_hover(cxt, x.to_span(), x.to_span(), va.clone());
                }
                let u_checked = self.check(
                    &cxt.define(x.clone(), Rc::new(t_checked.clone()), vt, Rc::new(a_checked.clone()), va),
                    *u,
                    a_prime,
                )?;
                Ok(Tm::Let(
                    x,
                    Box::new(a_checked),
                    Box::new(t_checked),
                    Box::new(u_checked),
                ))
            }
            // 洞
            (Raw::Hole, a) => {
                // 观察面：期望类型已知（无未解 meta）时补一条 inlay；洞没有源码
                // span，锚点退到当前最内层 binder 尾（顶层 def 体 ⇒ 0）。
                if self.lsp_collect {
                    let pos = if cxt.lvl.0 > 0 {
                        self.local_binder_span(cxt, cxt.lvl - 1).end_offset
                    } else {
                        0
                    };
                    self.push_inlay_hint(cxt, pos, a.clone());
                }
                Ok(self.fresh_meta(decl, cxt, a))
            }
            // match：编译 + 逐分支检查
            (Raw::Match(expr, clauses), expected) => {
                let (tm, typ) = self.infer_expr(cxt, *expr)?;
                let mut compiler = Compiler::new();
                compiler.compile(self, typ, tm.clone(), &clauses, cxt, expected)?;
                Ok(Tm::Match(Box::new(tm), compiler.pats))
            }
            // 一般情形：推断 + 合一
            (t, expected) => {
                let x = self.infer_expr(cxt, t);
                let (t_inferred, inferred_type) = self.insert(cxt, x)?;
                self.unify_catch(decl, cxt, expected, inferred_type)?;
                Ok(t_inferred)
            }
        }
    }

    /// 类型注解的 universe 检查（`Type N` 分层宇宙）：推断注解项，要求其
    /// 类型是 `Val::U(u)` 并返回层级 u。未解 meta 的类型按 L09 规则解为
    /// `U(0)`（空 spine 直接解；非空 spine 经带 occurs 的 rename 造 λ 解）。
    /// `def`/`enum` 类型、`let` 注解、Π 的域与余域都走这里。
    pub fn check_universe(&mut self, cxt: &Cxt, t: Raw) -> Result<(Tm, u32), Error> {
        let x = self.infer_expr(cxt, t);
        let (t_inferred, inferred_type) = self.insert(cxt, x)?;
        match inferred_type {
            Val::U(u) => Ok((t_inferred, u)),
            Val::Flex(m, sp) => {
                let (pren, prune_non_linear) = self
                    .invert(cxt.decl(), cxt.lvl, sp.clone())
                    .map_err(|_| Error::new("invert failed".to_owned()))?;
                let mty = match self.meta[m.0 as usize] {
                    MetaEntry::Unsolved(ref a) => a.clone(),
                    // fuel 窗口：已解 meta 被 force 当未解返回——按预算失败处理
                    _ => return Err(Error::new("when check universe, meta already solved".to_owned())),
                };
                if let Some(pr) = prune_non_linear {
                    self.prune_ty(cxt.decl(), &pr, mty.clone())
                        .map_err(|_| Error::new("prune failed".to_owned()))?;
                }
                if pren.dom.0 == 0 {
                    match self.force(cxt.decl(), mty.clone()) {
                        Val::U(_) => {
                            self.overwrite_meta(m, MetaEntry::Solved(Val::U(0), mty));
                            Ok((t_inferred, 0))
                        }
                        other => {
                            let other = self.force(cxt.decl(), other);
                            Err(Error::new(format!(
                                "meta type {} is not a universe",
                                pretty_tm(0, cxt.names(), &self.quote(cxt.decl(), cxt.lvl, other))
                            )))
                        }
                    }
                } else {
                    let mut pren = PartialRenaming {
                        occ: Some(m),
                        ..pren
                    };
                    let rhs = self
                        .rename(cxt.decl(), &mut pren, Val::U(0))
                        .map_err(|_| {
                            Error::new("when check universe, try to rename failed".to_owned())
                        })?;
                    let solution = self.eval(
                        cxt.decl(),
                        &List::new(),
                        &self.lams(cxt.decl(), pren.dom, mty.clone(), rhs),
                    );
                    self.overwrite_meta(m, MetaEntry::Solved(solution, mty));
                    Ok((t_inferred, 0))
                }
            }
            _ => {
                // 错误尾注走 pretty 而非 Val 的 Debug 转储——大值树会印出巨量
                // 结构且不可读（这是 L07 elaboration.rs:190-192 写明的原始理由，
                // L09 重写 check_universe 时把机制和理由一起丢了）。前缀
                // "expected universe, got" 被 blackbox 钉住，只改尾部。
                Err(Error::new(format!(
                    "expected universe, got {}",
                    pretty_tm(0, cxt.names(), &self.quote(cxt.decl(), cxt.lvl, inferred_type))
                )))
            }
        }
    }

    /// 类型注解检查入口（Def/enum 类型 / let 注解 / Π 域与余域）：
    /// 统一走 [`Self::check_universe`]，返回被检查的注解项。
    fn check_ty(&mut self, cxt: &Cxt, t: Raw) -> Result<Tm, Error> {
        Ok(self.check_universe(cxt, t)?.0)
    }

    /// 持久化入口（保持旧签名/外部调用不变）：浅克隆 `cxt` 后委托给
    /// [`Infer::infer_owned`]。
    pub fn infer(&mut self, cxt: &Cxt, t: Decl) -> Result<(DeclTm, Val, Cxt), Error> {
        self.infer_owned(cxt.clone(), t)
    }

    /// 顺序声明路径入口：接管 `Cxt` 所有权，使 decl 表 `Rc` 强计数为 1，
    /// `decl_insert_mut` 可原地写。旧实现每个 def 先 `clone` 整表再
    /// `make_mut`（强计数恒 2 ⇒ 深拷），在 strchain/global 的 2^(k+1) 个
    /// 顶层 def 上是 O(D²)；改为所有权传递后降至 O(D)（见
    /// `docs/optimal-design/L07-upgrade-bench-2026-11-09.md`）。
    /// **声明精化的上下文不变量**：`infer_owned` 返回的上下文与入口**同层级**，
    /// 只有声明表增长。
    ///
    /// 各臂在检查方法体/字段时只**临时** bind 参数（trait impl 参数、方法参数
    /// 等），那些层级属于检查本身，不能泄进后续 decl：旧实现每处理一个 impl
    /// 就 `lvl += n`，后续每个 `fresh_meta` 都带越来越长的 pruning spine，
    /// unify/invert 随之变慢并可失败（L13a 07-registers/27-blackbox/18-utils 同源，
    /// 旧 L13a fb749f22 修法回灌）。实现上只保留最终声明表，层级/环境/名字表
    /// 回退到入口快照（`Cxt::with_decl_from`）。
    pub fn infer_owned(&mut self, cxt: Cxt, t: Decl) -> Result<(DeclTm, Val, Cxt), Error> {
        let entry = cxt.clone();
        let (d, v, out) = self.infer_owned_inner(cxt, t)?;
        Ok((d, v, entry.with_decl_from(&out)))
    }

    fn infer_owned_inner(&mut self, mut cxt: Cxt, t: Decl) -> Result<(DeclTm, Val, Cxt), Error> {
        match t {
            Decl::Def {
                name,
                params,
                ret_type,
                body,
            } => {
                let typ = params.iter().rev().fold(ret_type.clone(), |a, b| {
                    Raw::Pi(b.0.clone(), b.2, Box::new(b.1.clone()), Box::new(a))
                });
                let bod = params.iter().rev().fold(body.clone(), |a, b| {
                    Raw::Lam(b.0.clone(), Either::Icit(b.2), Box::new(a))
                });
                let typ_tm = self.check_ty(&cxt, typ)?;
                let vtyp = self.eval(cxt.decl(), &cxt.env, &typ_tm);
                // 重定义检查（L13 `fake_bind` 移植）：名字已登记（builtin /
                // 先前 def / enum）→ 定向报错，不再静默覆盖。先类型后重定义，
                // 与 L13 检查顺序一致。
                if cxt.decl().contains_key(name.data.as_str()) {
                    return Err(Error::new(format!("redefine {}", name.data)));
                }
                // 递归：先把名字登记成指向自身的中性占位，检查体，再用真实值覆盖。
                // 就地插入（L13 `fake_bind` + `decl` 模式）：cxt 由调用方移交、
                // Rc 计数=1，make_mut 原地写；旧实现每次先 clone 整表再 make_mut
                // ⇒ 强计数恒 2 ⇒ 每个顶层 def 深拷整张表（strchain/global 的
                // O(D²) 放大器）。
                cxt.decl_insert_mut(
                    name.data.to_string(),
                    DeclEntry { prim: None, eta: None, prim_names: None,
                        ty: vtyp.clone(),
                        val: Val::Decl(SmolStr::new(&name.data), List::new()),
                    },
                );
                let t_tm = self.check(&cxt, bod, vtyp.clone())?;
                // L10：def 体检查完后统一求解本 def 期间挂起的 trait 期望 meta。
                self.solve_multi_trait(cxt.decl(), &cxt, MetaVar(0)).map_err(|_| {
                    let span = self.take_trait_error_span();
                    Error(
                        self.take_trait_error()
                            .unwrap_or_else(|| "trait solve failed".to_owned()),
                        span,
                    )
                })?;
                // 注册值归约到 WHNF：builtin 副作用（可变全局写 / 文件 IO）
                // 在声明序上驱动——L06「应用时触发」的等价物（否则
                // change_mutable 等只在别处 force 到它时才生效）。递归
                // 自引用由 force 的占位守卫兜住，不会展开。
                let vt = self.force(cxt.decl(), self.eval(cxt.decl(), &cxt.env, &t_tm));
                // 观察面（def 登记处）：span 旁表 + 登记期渲染串 + def-site hover；
                // 无显式返回类型注解时补一条 inlay（锚点 = 最后参数结束 +1）。
                // 形状登记（方案 3）：把 def 返回类型里的 match 形状记下来，供显示层
                // 在展开出的 `Val::Match` 上认回这个名字（无类型注解的 def 也能保真）。
                // 只在 lsp_collect 时做（纯显示用途，cost 可忽）。
                if self.lsp_collect {
                    let shapes = super::shape::shapes_for(self, cxt.decl(), vtyp.clone(), vt.clone());
                    if !shapes.is_empty() {
                        self.decl_shapes
                            .borrow_mut()
                            .insert(SmolStr::new(&name.data), shapes);
                    }
                }
                if self.lsp_collect {
                    let key = SmolStr::new(&name.data);
                    self.decl_spans.insert(key.clone(), name.to_span());
                    let want_def_hover = self
                        .hover_query
                        .map_or(true, |q| name.to_span().contains(q));
                    if want_def_hover {
                        // 方案 4（源码注解渲染）：有显式类型注解的 def 直接打**源码文本**——
                        // 于是 `def g(n: Nat): T n` 显示 `(n: Nat) → T n`，而不是求值后
                        // 展开的 `match n { … }`。无注解（ret_type 是洞）仍走值渲染。
                        let src_ty = super::raw_pretty::has_source_type(&ret_type).then(|| {
                            super::raw_pretty::def_type_from_source(&params, &ret_type)
                        });
                        let rendered_vtyp = vtyp.clone();
                        let (s, fin) = match src_ty {
                            Some(s) => (s, true),
                            None => self.render_typ_pretty(&cxt, rendered_vtyp),
                        };
                        self.decl_pretty.insert(key.clone(), (Rc::new(s.clone()), fin));
                        self.push_hover_rendered(name.to_span(), name.to_span(), &s);
                    }
                    if matches!(ret_type, Raw::Hole) {
                        let pos = params
                            .last()
                            .map(|p| surface::raw_span(&p.1).end_offset + 1)
                            .unwrap_or_else(|| name.to_span().end_offset);
                        if self.inlay_wanted(pos) {
                            let (ret_val, ret_lvl, peeled) = self.peel_pi_collect(&cxt, vtyp.clone());
                            let q = self.quote(cxt.decl(), ret_lvl, ret_val);
                            if !self.tm_has_unsolved_meta(&q) {
                                let mut names = cxt.names();
                                for pn in peeled.iter().rev() {
                                    names = names.prepend(SmolStr::new(&*pn));
                                }
                                let label = surface::inlay_label(&pretty_tm(0, names, &q));
                                self.push_inlay_label(pos, label);
                            }
                        }
                    }
                }
                cxt.decl_insert_mut(
                    name.data.clone(),
                    DeclEntry { prim: None, eta: None, prim_names: None,
                        ty: vtyp,
                        val: vt,
                    },
                );
                Ok((DeclTm::Def, Val::U(0), cxt))
            }
            Decl::Println(t) => Ok((
                DeclTm::Println(self.infer_expr(&cxt, t)?.0),
                Val::U(0),
                cxt,
            )),
            Decl::Enum {
                name,
                params,
                cases,
            } => {
                // 隐式参数是类型参数：无标注（Hole）的域钉为 U。域洞若保留，
                // 第 2+ 个参数的域 meta 会带 pruning（形如 `?m A` 的部分应用
                // meta），使用点解 `?m A := U` 时 invert 无法倒序 Decl 头
                // spine（Nat 等）而失败——显式提供隐式实参（`P1[Nat][Bool]`）
                // 即报 can't unify。语言定义上方括号参数就是类型参数（任意
                // 类型的索引留给圆括号），钉 U 从声明处消除该 meta；用户
                // 显式标注的域（`[A : Nat]`）与显式参数（索引）不动。
                let params: Vec<(Span<SmolStr>, Raw, Icit)> = params
                    .into_iter()
                    .map(|(n, a, i)| {
                        let a = if i == Icit::Impl && matches!(a, Raw::Hole) {
                            Raw::U(0)
                        } else {
                            a
                        };
                        (n, a, i)
                    })
                    .collect();
                // enum 的 universe 层级（L09 分层宇宙）：取参数域与构造子字段域
                // 的 universe 最大者——enum 本体的类型是 `Type N` 上的 Π 链，
                // 高宇宙 enum（`HighLvl[Nat] : Type 2`）由此成立。扫描不改变
                // 检查结果：`infer_expr`/`check_universe` 只用于取层级（洞会被
                // check_universe 解为 U(0)，与随后正式检查同口径）。
                let mut universe_lvl = 0;
                for p in params.iter() {
                    if let Ok((Tm::U(lvl), _)) = self.infer_expr(&cxt, p.1.clone()) {
                        universe_lvl = std::cmp::max(lvl, universe_lvl);
                    }
                }
                for case in cases.iter() {
                    for c in case.1.iter() {
                        if let Ok((_, lvl)) = self.check_universe(&cxt, c.1.clone()) {
                            universe_lvl = std::cmp::max(lvl, universe_lvl);
                        }
                    }
                }
                // enum 类型本体：λ params → Sum(name, [(p, Var p, type-of-p, icit)], cases)
                let new_params: Vec<_> = params
                    .iter()
                    .map(|x| (x.0.clone(), x.2, Raw::Var(x.0.clone())))
                    .collect();
                // 构造子缺省返回类型：Name 逐个应用到隐式参数（显式索引留给构造子的 -> 给出）
                let default_ret = params
                    .iter()
                    .filter(|x| x.2 == Icit::Impl)
                    .fold(Raw::Var(name.clone()), |ret, x| {
                        Raw::App(
                            Box::new(ret),
                            Box::new(Raw::Var(x.0.clone())),
                            Either::Icit(Icit::Impl),
                        )
                    });
                // 构造子类型：Pi(枚举隐式参数 ++ 构造子绑定器) -> (用户 -> ret || 缺省)
                let new_cases = cases
                    .iter()
                    .map(|(case_name, p, bind)| {
                        let ty = params
                            .iter()
                            .filter(|x| x.2 == Icit::Impl)
                            .cloned()
                            .chain(p.clone())
                            .rev()
                            .fold(bind.clone().unwrap_or(default_ret.clone()), |ret, x| {
                                Raw::Pi(x.0.clone(), x.2, Box::new(x.1.clone()), Box::new(ret))
                            });
                        (case_name.clone(), ty)
                    })
                    .collect::<Vec<_>>();
                let sum = Raw::Sum(
                    name.clone(),
                    new_params,
                    new_cases.iter().map(|x| x.0.clone()).collect(),
                    universe_lvl,
                );
                let typ = params
                    .iter()
                    .rev()
                    .fold(Raw::U(universe_lvl), |a, b| {
                        Raw::Pi(b.0.clone(), b.2, Box::new(b.1.clone()), Box::new(a))
                    });
                let bod = params.iter().rev().fold(sum, |a, b| {
                    Raw::Lam(b.0.clone(), Either::Icit(b.2), Box::new(a))
                });
                let typ_tm = self.check_ty(&cxt, typ)?;
                let vtyp = self.eval(cxt.decl(), &cxt.env, &typ_tm);
                // 重定义检查（L13 `fake_bind` 移植）：同名 enum / def / builtin
                // → 定向报错，不再静默覆盖。
                if cxt.decl().contains_key(name.data.as_str()) {
                    return Err(Error::new(format!("redefine {}", name.data)));
                }
                // 先占位再检查本体（本体内部引用自身时报"指向自身的中性值"）；
                // 就地插入，避免每个 enum 深拷整表。
                cxt.decl_insert_mut(
                    name.data.clone(),
                    DeclEntry { prim: None, eta: None, prim_names: None,
                        ty: vtyp.clone(),
                        val: Val::Decl(SmolStr::new(&name.data), List::new()),
                    },
                );
                let t_tm = self.check(&cxt, bod, vtyp.clone())?;
                let vt = self.eval(cxt.decl(), &cxt.env, &t_tm);
                cxt.decl_insert_mut(
                    name.data.clone(),
                    DeclEntry { prim: None, eta: None, prim_names: None,
                        ty: vtyp,
                        val: vt,
                    },
                );
                // 逐构造子注册：体 = λ(隐式参数, 字段) → SumCase{typ: ret, datas: 字段自身}
                for ((case_name, binders, ret), (ctor_name, ctor_ty)) in
                    cases.into_iter().zip(new_cases.into_iter())
                {
                    let body_ret = Raw::SumCase {
                        typ: Box::new(ret.unwrap_or(default_ret.clone())),
                        case_name: case_name.clone(),
                        datas: binders
                            .iter()
                            .map(|(n, _, i)| (n.clone(), Raw::Var(n.clone()), *i))
                            .collect(),
                    };
                    let bod = params
                        .iter()
                        .filter(|x| x.2 == Icit::Impl)
                        .cloned()
                        .chain(binders)
                        .rev()
                        .fold(body_ret, |a, b| {
                            Raw::Lam(b.0.clone(), Either::Icit(b.2), Box::new(a))
                        });
                    let typ_tm = self.check_ty(&cxt, ctor_ty)?;
                    let vtyp = self.eval(cxt.decl(), &cxt.env, &typ_tm);
                    // 构造子良构性（2026-09-18）：ret 必须是本 enum 的 Sum
                    // 且参数位是 telescope 内的 bare rigid（防 phantom 构造
                    // 子注入，见 check_ctor_wf）
                    self.check_ctor_wf(&cxt, &name.data, &ctor_name.data, &vtyp)?;
                    let t_tm = self.check(&cxt, bod, vtyp.clone())?;
                    let vt = self.eval(cxt.decl(), &cxt.env, &t_tm);
                    let entry = DeclEntry { prim: None, eta: None, prim_names: None,
                        ty: vtyp,
                        val: vt,
                    };
                    // 观察面：登记 enum 与构造子的定义处 span（限定键 E.c 与
                    // 裸名都记，def_span 统一指向源码 name token）。
                    if self.lsp_collect {
                        self.decl_spans.insert(SmolStr::new(&name.data), name.to_span());
                        // 限定键 + 裸名别名都记（裸名引用走 Raw::Var → push_hover_decl）
                        self.decl_spans.insert(
                            SmolStr::new(format!("{}.{}", name.data, ctor_name.data)),
                            ctor_name.to_span(),
                        );
                        self.decl_spans
                            .insert(SmolStr::new(&ctor_name.data), ctor_name.to_span());
                    }
                    // 限定名 `Enum.case` + 裸名别名（后注册者覆盖同名裸名）
                    cxt.decl_insert_mut(
                        SmolStr::new(format!("{}.{}", name.data, ctor_name.data)),
                        entry.clone(),
                    );
                    cxt.decl_insert_mut(ctor_name.data.clone(), entry);
                }
                Ok((DeclTm::Enum, Val::U(0), cxt))
            }
            Decl::TraitDecl {
                name,
                mut params,
                methods,
            } => {
                // trait 声明 = 带 out 掩码与方法表的 enum：Self 作第一个隐式参数，
                // 方法签名成为构造子字段（this: Self 显式接收者 + 方法参数）。
                self.trait_solver.new_trait(name.data.to_string());
                let mut param = vec![(name.clone().map(|_| SmolStr::new("Self")), Raw::Hole, Icit::Impl)];
                param.append(&mut params);
                let out_param = param
                    .iter()
                    .map(|x| match &x.1 {
                        Raw::App(t, ..)
                            if matches!(t.as_ref(), Raw::Var(d) if d.data.as_str() == "outParam") =>
                        {
                            true
                        }
                        _ => false,
                    })
                    .collect::<Vec<_>>();
                self.trait_definition.insert(
                    name.data.to_string(),
                    (param.clone(), out_param.clone(), methods.clone()),
                );
                self.trait_out_param.insert(name.data.to_string(), out_param);
                let (_, _, c) = self.infer_owned(
                    cxt,
                    Decl::Enum {
                        name: name.clone(),
                        params: param,
                        cases: vec![(
                            name.map(|x| SmolStr::new(format!("{x}.mk"))),
                            methods
                                .into_iter()
                                .map(|x| {
                                    (
                                        x.0.clone(),
                                        std::iter::once((
                                            x.0.clone().map(|_| SmolStr::new("this")),
                                            Raw::Var(x.0.map(|_| SmolStr::new("Self"))),
                                            Icit::Expl,
                                        ))
                                        .chain(x.1.into_iter())
                                        .rev()
                                        .fold(x.2, |a, b| {
                                            Raw::Pi(b.0.clone(), b.2, Box::new(b.1.clone()), Box::new(a))
                                        }),
                                        Icit::Expl,
                                    )
                                })
                                .collect(),
                            None,
                        )],
                    },
                )?;
                Ok((DeclTm::Trait, Val::U(0), c))
            }
            Decl::ImplDecl {
                name,
                params,
                trait_name,
                trait_params,
                methods,
                need_create,
            } => {
                // impl 声明：把方法登记为实例（Synth 表），再合成一个以实例类型
                // 为参数的 def（构造 trait 的单构造子 enum 值）。
                let mut cxt = cxt;
                if need_create {
                    let new_methods = methods
                        .iter()
                        .filter_map(|x| match x {
                            Decl::Def {
                                name,
                                params,
                                ret_type,
                                ..
                            } => Some((name.clone(), params.clone(), ret_type.clone())),
                            _ => None,
                        })
                        .collect::<Vec<_>>();
                    let (_, _, nc) = self.infer_owned(
                        cxt,
                        Decl::TraitDecl {
                            name: trait_name.clone(),
                            params: params.clone(),
                            methods: new_methods,
                        },
                    )?;
                    cxt = nc;
                }
                for (x, a, _) in params.iter() {
                    let (a_checked, _) = self.check_universe(&cxt, a.clone())?;
                    let a_eval = self.eval(cxt.decl(), &cxt.env, &a_checked);
                    cxt = cxt.bind(
                        x.clone(),
                        Rc::new(self.quote(cxt.decl(), cxt.lvl, a_eval.clone())),
                        a_eval,
                    );
                }
                // 观察面：impl 方法名指向 trait 声明的方法名，渲染 impl 侧签名。
                if self.lsp_collect && !need_create {
                    let trait_methods = self
                        .trait_definition
                        .get(trait_name.data.as_str())
                        .map(|x| x.2.clone());
                    if let Some(trait_methods) = trait_methods {
                        for decl in methods.iter() {
                            if let Decl::Def {
                                name: def_name,
                                params: m_params,
                                ret_type: m_ret,
                                ..
                            } = decl
                            {
                                if let Some((tm_name, _, _)) = trait_methods
                                    .iter()
                                    .find(|(mn, ..)| mn.data == def_name.data)
                                {
                                    let mty = m_params.iter().rev().fold(m_ret.clone(), |a, b| {
                                        Raw::Pi(
                                            b.0.clone(),
                                            b.2,
                                            Box::new(b.1.clone()),
                                            Box::new(a),
                                        )
                                    });
                                    let mty_val = self
                                        .infer_expr(&cxt, mty)
                                        .map(|(t, _)| self.eval(cxt.decl(), &cxt.env, &t))
                                        .unwrap_or(Val::U(0));
                                    self.push_hover(
                                        &cxt,
                                        def_name.to_span(),
                                        tm_name.to_span(),
                                        mty_val,
                                    );
                                }
                            }
                        }
                    }
                }
                let self_typ = self.check_universe(&cxt, name.clone())?.0;
                let self_typ = self.force(
                    cxt.decl(),
                    self.eval(cxt.decl(), &cxt.env, &self_typ),
                );
                let mut trait_param = vec![self_typ];
                for a in trait_params.iter() {
                    let (a_checked, _) = self.check_universe(&cxt, a.clone())?;
                    let a_eval = self.force(
                        cxt.decl(),
                        self.eval(cxt.decl(), &cxt.env, &a_checked),
                    );
                    trait_param.push(a_eval);
                }
                let out_param = self
                    .trait_out_param
                    .get(trait_name.data.as_str())
                    .cloned()
                    .ok_or_else(|| Error::new(format!("trait `{}` not declared", trait_name.data)))?;
                let trait_param = trait_param
                    .into_iter()
                    .zip(out_param.iter())
                    .filter(|x| !*x.1)
                    .map(|x| x.0)
                    .collect::<Vec<_>>();
                let typ_name = format!("{:?}{:?}", trait_name.data, trait_param);
                let inst = Instance {
                    assertion: Assertion {
                        name: trait_name.data.to_string(),
                        arguments: trait_param,
                    },
                    dependencies: List::new(),
                    lvl: trait_name.clone().map(|_| SmolStr::new(&typ_name)),
                };
                self.trait_solver
                    .impl_trait_for(trait_name.data.to_string(), inst);
                // 合成实例值：Trait.mk self traitParams... method-lambdas...
                let mut ret = std::iter::once(name.clone())
                    .chain(trait_params.iter().cloned())
                    .fold(
                        Raw::Var(trait_name.clone().map(|x| SmolStr::new(format!("{x}.mk")))),
                        |ret, x| Raw::App(Box::new(ret), Box::new(x), Either::Icit(Icit::Impl)),
                    );
                for decl in methods.iter() {
                    if let Decl::Def {
                        name: def_name,
                        params,
                        ret_type: _,
                        body,
                    } = decl
                    {
                        ret = Raw::App(
                            Box::new(ret),
                            Box::new(Raw::Lam(
                                def_name.clone().map(|_| SmolStr::new("this")),
                                Either::Icit(Icit::Expl),
                                Box::new(params.iter().rev().fold(body.clone(), |ret, x| {
                                    Raw::Lam(x.0.clone(), Either::Icit(x.2), Box::new(ret))
                                })),
                            )),
                            Either::Icit(Icit::Expl),
                        );
                    }
                }
                let ret_type = trait_params.iter().fold(
                    Raw::App(
                        Box::new(Raw::Var(trait_name.clone())),
                        Box::new(name.clone()),
                        Either::Icit(Icit::Impl),
                    ),
                    |a, b| Raw::App(Box::new(a), Box::new(b.clone()), Either::Icit(Icit::Impl)),
                );
                let (_, _, c) = self.infer_owned(
                    cxt,
                    Decl::Def {
                        name: empty_span(SmolStr::new(&typ_name)),
                        params: params.clone(),
                        ret_type,
                        body: ret,
                    },
                )?;
                Ok((DeclTm::TraitImpl, Val::U(0), c))
            }
        }
    }

    /// 构造子返回类型良构性：实例化构造子类型的全部绑定器后，ret 的
    /// WHNF 必须是 `enum_name` 的 `Sum`，且其隐式参数位逐一等于 telescope
    /// 内的 bare rigid。允许构造子重绑定参数（`p[A,B](a,b) -> Pack[A][B]
    /// a b`——使用点经特化方程解回枚举参数，v3_multi_index_gadt 钉），
    /// 拒绝参数位为非变量的特化（`c -> Foo[Bool]`）与非本 enum 的 ret
    /// （`c -> Nat`）：后者向构造子名字空间注入永不匹配任何模式的
    /// phantom 值，对覆盖检查完备的 match 在封闭输入上卡死。
    fn check_ctor_wf(
        &mut self,
        cxt: &Cxt,
        enum_name: &str,
        ctor_name: &str,
        ctor_vtyp: &Val,
    ) -> Result<(), Error> {
        let decl = cxt.decl();
        let base = cxt.lvl.0;
        let mut ty = ctor_vtyp.clone();
        let mut bound = 0u32;
        let ret = loop {
            match self.force(decl, ty) {
                Val::Pi(_, _, _, closure) => {
                    let u = Val::vvar(Lvl(base + bound));
                    bound += 1;
                    ty = self.closure_apply(decl, &closure, u);
                }
                ret => break ret,
            }
        };
        let ret_sum = match self.force(decl, ret) {
            s @ Val::Sum(..) => s,
            _ => {
                return Err(Error::new(format!(
                    "构造子 {ctor_name} 的返回类型不是和类型"
                )))
            }
        };
        let (sname, sparams) = match &ret_sum {
            Val::Sum(n, ps, _) => (n, ps),
            _ => unreachable!(),
        };
        if sname.data != enum_name {
            return Err(Error::new(format!(
                "构造子 {ctor_name} 的返回类型是 {}，不是 {enum_name}",
                sname.data
            )));
        }
        let non_rigid = sparams
            .iter()
            .filter(|(_, _, _, i)| *i == Icit::Impl)
            .map(|(_, v, _, _)| v.as_ref())
            .find(|v| {
                !matches!(v, Val::Rigid(l, sp) if base <= l.0 && l.0 < base + bound && sp.is_empty())
            });
        if let Some(v) = non_rigid {
            let _ = v;
            return Err(Error::new(format!(
                "构造子 {ctor_name} 的返回类型参数必须是 {enum_name} 的参数变量（参数不得特化，特化请用显式索引）"
            )));
        }
        Ok(())
    }

    /// L10：接收者方法调用脱糖。`x.foo(args)` 在投影字段查找失败后，扫全部
    /// trait 方法表找同名方法，对每个候选以 `(接收者类型, Any×out位数)` 构造
    /// 断言让 Synth 试解；命中后拼一个 Let 包裹的「实例参数应用」项交给常规
    /// 推断（`$this` / `$$` 合成参数 + 方法 β 应用）。找不到可解候选报
    /// `has no object`（与 L09 的投影失败口径一致）。
    /// 把 trait 方法的声明签名渲染成 hover 串（`(this: Self) → ...`）。
    /// 只在观察面命中时调用；用临时上下文绑定 trait 参数并在返回前回滚 meta。
    fn render_trait_method_type(
        &mut self,
        cxt: &Cxt,
        trait_params: &[(Span<SmolStr>, Raw, Icit)],
        m_params: &[(Span<SmolStr>, Raw, Icit)],
        m_ret: &Raw,
    ) -> Option<String> {
        let snap = self.meta_snapshot();
        let mut out: Option<String> = None;
        'blk: {
            let mut tcxt = cxt.clone();
            for (pn, pty, picit) in trait_params.iter() {
                let ty_val = if *picit == Icit::Impl && matches!(pty, Raw::Hole) {
                    Val::U(0)
                } else {
                    let Ok((tm, _)) = self.infer_expr(&tcxt, pty.clone()) else { break 'blk; };
                    self.eval(tcxt.decl(), &tcxt.env, &tm)
                };
                tcxt = tcxt.bind(
                    pn.clone(),
                    Rc::new(self.quote(tcxt.decl(), tcxt.lvl, ty_val.clone())),
                    ty_val,
                );
            }
            let self_span = trait_params
                .first()
                .map(|x| x.0.clone())
                .unwrap_or_else(|| empty_span(SmolStr::new("Self")));
            let mut mty = m_ret.clone();
            for (pn, pty, picit) in m_params.iter().rev() {
                mty = Raw::Pi(pn.clone(), *picit, Box::new(pty.clone()), Box::new(mty));
            }
            mty = Raw::Pi(
                self_span.clone().map(|_| SmolStr::new("this")),
                Icit::Expl,
                Box::new(Raw::Var(self_span.map(|_| SmolStr::new("Self")))),
                Box::new(mty),
            );
            if let Ok((tm, _)) = self.infer_expr(&tcxt, mty) {
                let v = self.eval(tcxt.decl(), &tcxt.env, &tm);
                out = Some(self.render_val(&tcxt, v));
            }
        }
        self.meta_restore(snap);
        out
    }

    fn trait_wrap(
        &mut self,
        cxt: &Cxt,
        t: Span<SmolStr>,
        a: Val,
        x: Box<Raw>,
        tm: Tm,
        receiver_span: Span<()>,
    ) -> Result<Option<(Tm, Val)>, Error> {
        let recv_disp = pretty_tm(0, cxt.names(), &tm);
        let decl = cxt.decl();
        // L12 Val 级求解：接收者类型直接作为断言第 1 实参（不再经 Typ 桥）。
        // 门槛与原 to_typ 同口径：只有可作类型的接收者才尝试 trait 候选，
        // 其余保留原投影错误（has no field / cannot project field）。
        let recv_typ = self.force_deep(decl, a);
        // 门槛：只有「可作类型」的接收者才尝试 trait 候选。除 Sum/U/Rigid 外，
        // **LiteralType（String 等基元类型）、未解 meta（Flex）与 Pi 也放行**：
        // `cong(x => x + b, e1)` 里 lambda 域是 fresh meta、`x + b` 的接收者
        // 类型是 Flex；`"a" + "b"` 的接收者是 LiteralType；函数值也可有 trait 方法。
        // 放行后由后续合一钉住实例；不放行则只能报 cannot project field（旧 L13a
        // 04aba1ad / 898410ad / 4e27e412 修法，L12 Val 级求解同码）。
        let typ_ok = matches!(
            &recv_typ,
            Val::Sum(..) | Val::U(_) | Val::LiteralType | Val::Pi(..) | Val::Flex(..)
        ) || matches!(&recv_typ, Val::Rigid(_, sp) if sp.is_empty());
        if !typ_ok {
            return Ok(None);
        }
        // 观察面：接收者可匹配的 trait 方法补全。
        if self.lsp_collect {
            let defs: Vec<(String, Vec<(Span<SmolStr>, Vec<(Span<SmolStr>, Raw, Icit)>, Raw)>)> =
                self.trait_definition
                    .iter()
                    .map(|(k, v)| (k.clone(), v.2.clone()))
                    .collect();
            let mut seen: Vec<String> = Vec::new();
            for (tn, methods) in defs {
                if self.trait_solver.receiver_match_count(&tn, &recv_typ) == 0 {
                    continue;
                }
                for m in methods.iter() {
                    let name = m.0.data.to_string();
                    if !seen.contains(&name) {
                        seen.push(name.clone());
                        self.completion_table.push((receiver_span, name));
                    }
                }
            }
        }
        // 通配实参（out 位/后续参数）：未解 Flex 在 val_match 里匹配一切。
        let wildcard = Val::Flex(MetaVar(u32::MAX), List::new());
        // clone 方法表（旧实现同款；trait_wrap 每调用一次的已知成本项）
        let table = self.trait_definition.clone();
        let mut traits = Vec::new();
        let mut has_method = false;
        for (trait_name, (trait_params, out_param, methods)) in table.iter() {
            let Some(method) = methods.iter().find(|m| m.0.data == t.data) else {
                continue;
            };
            has_method = true;
            let len = out_param.iter().filter(|x| !**x).count();
            let mut args = vec![wildcard.clone(); len];
            if !args.is_empty() {
                args[0] = recv_typ.clone();
            }
            self.trait_solver.clean();
            if self
                .trait_solver
                .synth(Assertion {
                    name: trait_name.clone(),
                    arguments: args,
                })
                .is_some()
            {
                traits.push((
                    trait_name.clone(),
                    trait_params.clone(),
                    method.clone(),
                ));
            }
        }
        let Some((trait_name, trait_params, (methods_name, methods_params, ret_type))) =
            traits.into_iter().next()
        else {
            if has_method {
                return Err(Error::new(format!(
                    "`{}`: has no object `{}`",
                    recv_disp, t.data
                )));
            }
            return Ok(None);
        };
        // 观察面：trait 方法使用处 hover（def_span 指向 trait 声明里的方法名）。
        if self.lsp_collect && self.hover_wanted(t.to_span()) {
            if let Some((trait_params_def, _, methods)) =
                self.trait_definition.get(trait_name.as_str()).cloned()
            {
                if let Some((m_span, m_params, m_ret)) =
                    methods.iter().find(|m| m.0.data == t.data)
                {
                    if let Some(s) =
                        self.render_trait_method_type(cxt, &trait_params_def, m_params, m_ret)
                    {
                        self.push_hover_rendered(t.to_span(), m_span.to_span(), &s);
                    }
                }
            }
        }
        // 合成项：let $m : Π(params ++ [$this: Self, $$: Trait self params] ++ methodParams)
        //              -> ret = λ... . $$.$m $this args ; $m x
        let params = {
            let mut params = trait_params.clone();
            params.push((
                methods_name.clone().map(|_| SmolStr::new("$this")),
                Raw::Var(methods_name.clone().map(|_| SmolStr::new("Self"))),
                Icit::Expl,
            ));
            params.push((
                methods_name.clone().map(|_| SmolStr::new("$$")),
                trait_params
                    .iter()
                    .map(|x| x.0.clone())
                    .fold(
                        Raw::Var(methods_name.clone().map(|_| SmolStr::new(&trait_name))),
                        |ret, x| {
                            Raw::App(Box::new(ret), Box::new(Raw::Var(x)), Either::Icit(Icit::Impl))
                        },
                    ),
                Icit::Impl,
            ));
            params.append(&mut methods_params.clone());
            params
        };
        let body = std::iter::once((
            Raw::Var(methods_name.clone().map(|_| SmolStr::new("$this"))),
            Icit::Expl,
        ))
        .chain(methods_params.iter().map(|x| (Raw::Var(x.0.clone()), x.2)))
        .fold(
            Raw::Obj(
                Box::new(Raw::Var(methods_name.clone().map(|_| SmolStr::new("$$")))),
                methods_name.clone(),
            ),
            |ret, (x, icit)| Raw::App(Box::new(ret), Box::new(x), Either::Icit(icit)),
        );
        let decl_raw = Raw::Let(
            methods_name.clone().map(|x| SmolStr::new(format!("${x}"))),
            Box::new(params.iter().rev().fold(ret_type.clone(), |a, b| {
                Raw::Pi(b.0.clone(), b.2, Box::new(b.1.clone()), Box::new(a))
            })),
            Box::new(params.iter().rev().fold(body, |a, b| {
                Raw::Lam(b.0.clone(), Either::Icit(b.2), Box::new(a))
            })),
            Box::new(Raw::App(
                Box::new(Raw::Var(methods_name.clone().map(|x| SmolStr::new(format!("${x}"))))),
                x,
                Either::Icit(Icit::Expl),
            )),
        );
        Ok(Some(self.infer_expr(cxt, decl_raw)?))
    }

    /// 投影/成员访问的字段候选（name span、名字、字段类型值）：Sum 索引参数、
    /// 单构造子 struct（`.mk`）构造子的 Π 链绑定器、构造子值（SumCase）字段。
    fn member_candidates(
        &self,
        cxt: &Cxt,
        recv_tm: &Tm,
        ty: &Val,
    ) -> Vec<(Span<()>, SmolStr, Val)> {
        let decl = cxt.decl();
        let mut out: Vec<(Span<()>, SmolStr, Val)> = Vec::new();
        match ty {
            Val::Sum(_, params, cases) => {
                for (pn, _, pty, _) in params.iter() {
                    out.push((pn.to_span(), pn.data.clone(), (**pty).clone()));
                }
                if cases.len() == 1 && cases[0].data.contains(".mk") {
                    if let Some(e) = cxt.decl_get(&cases[0].data) {
                        let impl_vals: Vec<Val> = params
                            .iter()
                            .filter(|(_, _, _, i)| *i == Icit::Impl)
                            .map(|(_, v, _, _)| (**v).clone())
                            .collect();
                        let mut impl_idx = 0usize;
                        let mut cty = e.ty.clone();
                        loop {
                            match self.force(decl, cty) {
                                Val::Pi(bname, _icit, bdom, closure) => {
                                    out.push((bname.to_span(), bname.data.clone(), (*bdom).clone()));
                                    let u = if impl_idx < impl_vals.len() {
                                        let v = impl_vals[impl_idx].clone();
                                        impl_idx += 1;
                                        v
                                    } else {
                                        let proj = Tm::Obj(
                                            Box::new(recv_tm.clone()),
                                            super::tmspan(&bname),
                                        );
                                        self.eval(decl, &cxt.env, &proj)
                                    };
                                    cty = self.closure_apply(decl, &closure, u);
                                }
                                _ => break,
                            }
                        }
                    }
                }
            }
            Val::SumCase {
                typ,
                case_name,
                datas,
            } => {
                let (sname, params) = match self.force(decl, (**typ).clone()) {
                    Val::Sum(sname, params, _) => (sname, params),
                    _ => return out,
                };
                for (pn, _, pty, _) in params.iter() {
                    out.push((pn.to_span(), pn.data.clone(), (**pty).clone()));
                }
                let ctor_key = format!("{}.{}", sname.data, case_name.data);
                if let Some(e) = cxt.decl_get(&ctor_key) {
                    let impl_vals: Vec<Val> = params
                        .iter()
                        .filter(|(_, _, _, i)| *i == Icit::Impl)
                        .map(|(_, v, _, _)| (**v).clone())
                        .collect();
                    let mut impl_idx = 0usize;
                    let mut cty = e.ty.clone();
                    loop {
                        match self.force(decl, cty) {
                            Val::Pi(bname, _icit, bdom, closure) => {
                                out.push((bname.to_span(), bname.data.clone(), (*bdom).clone()));
                                let u = if impl_idx < impl_vals.len() {
                                    let v = impl_vals[impl_idx].clone();
                                    impl_idx += 1;
                                    v
                                } else if let Some((_, v, _)) =
                                    datas.iter().find(|(n, _, _)| n.data == bname.data)
                                {
                                    (**v).clone()
                                } else {
                                    let proj = Tm::Obj(
                                        Box::new(recv_tm.clone()),
                                        super::tmspan(&bname),
                                    );
                                    self.eval(decl, &cxt.env, &proj)
                                };
                                cty = self.closure_apply(decl, &closure, u);
                            }
                            _ => break,
                        }
                    }
                }
            }
            _ => {}
        }
        out
    }

    pub fn infer_expr(&mut self, cxt: &Cxt, t: Raw) -> Result<(Tm, Val), Error> {
        // 递归 let/match 的 body/臂体不并入当前节点的 span（避免深链二次
        // 扫描）；体内表达式由各自的 check/infer_expr 调用单独取 span。
        let sp = match &t {
            Raw::Let(..) | Raw::Match(..) => empty_span(()),
            _ => surface::raw_span(&t),
        };
        let has = sp.end_offset > sp.start_offset;
        let saved = self.current_span;
        if has {
            self.current_span = Some(sp);
        }
        let res = self.infer_expr_inner(cxt, t);
        self.current_span = saved;
        res.map_err(|e| e.with_span_if_none(if has { Some(sp) } else { saved }))
    }

    fn infer_expr_inner(&mut self, cxt: &Cxt, t: Raw) -> Result<(Tm, Val), Error> {
        let decl = cxt.decl();
        match t {
            // 变量：先局部（名字表），再全局（decl 表）
            Raw::Var(x) => {
                if let Some(e) = cxt.lookup_src(&x.data) {
                    let (lvl, ty) = e.as_ref();
                    // 观察面：局部名使用处 hover（def_span 从 Locals 轨迹取）
                    if self.lsp_collect {
                        let def_span = self.local_binder_span(cxt, *lvl);
                        self.push_hover(cxt, x.to_span(), def_span, ty.clone());
                    }
                    Ok((Tm::Var(lvl2ix(cxt.lvl, *lvl)), ty.clone()))
                } else if let Some(e) = cxt.decl_get(&x.data) {
                    // 观察面：全局名使用处 hover（登记期串 final 时直取）
                    if self.lsp_collect {
                        let ty = e.ty.clone();
                        self.push_hover_decl(cxt, x.to_span(), &x.data, ty);
                    }
                    Ok((Tm::Decl(SmolStr::new(&x.data)), e.ty.clone()))
                } else {
                    Err(Error::new(format!("name not in scope: {}", x.data)))
                }
            }

            Raw::Obj(x, f) => {
                // 限定构造子引用 `Enum.case`——**局部遮蔽优先**：接收者名字
                // 已被局部 binder 占用时必须走正常投影（与 Raw::Var 的
                // 「局部先于全局」同序），否则同名局部会让 `Foo.c2` 静默
                // 解析成全局构造子（类型恰巧对上即是错误的 Ok）。
                // b66f5e4（L08 评审修复）回合：L07 同码潜伏。
                if let Raw::Var(n) = &*x {
                    if !cxt.has_src(&n.data) {
                        // 观察面：限定投影 `E.c` 的补全候选 = 该枚举的构造子名
                        // （receiver span = 枚举名 token）；结构体脱糖的 `Point.mk`
                        // 候选只露出成员名 `mk`。
                        if self.lsp_collect {
                            let enum_val = cxt.decl_get(&n.data).map(|e| e.val.clone());
                            if let Some(v) = enum_val {
                                if let Val::Sum(_, _, cases) = self.force(decl, v) {
                                    for c in cases.iter() {
                                        let name = c
                                            .data
                                            .rsplit('.')
                                            .next()
                                            .unwrap_or(c.data.as_str())
                                            .to_string();
                                        self.completion_table.push((n.to_span(), name));
                                    }
                                }
                            }
                        }
                        let key = format!("{}.{}", n.data, f.data);
                        if let Some(e) = cxt.decl_get(&key) {
                            let ety = e.ty.clone();
                            let eval = e.val.clone();
                            if self.lsp_collect {
                                let hover_val = match &eval {
                                    Val::Lam(..) => ety.clone(),
                                    _ => eval.clone(),
                                };
                                let whole_span = surface::span_union(n.to_span(), f.to_span());
                                self.push_ctor_hover(cxt, f.to_span(), &key, hover_val.clone());
                                self.push_ctor_hover(cxt, whole_span, &key, hover_val);
                            }
                            return Ok((Tm::Decl(SmolStr::new(key)), ety));
                        }
                    }
                }
                let recv_span = surface::raw_span(&x);
                let (tm, ty) = self.infer_expr(cxt, (*x).clone())?;
                let ty_orig = ty.clone();
                let ty_forced = self.force(decl, ty);
                // 观察面：投影的补全候选 = 接收者类型上的字段名（Sum 索引参数 /
                // struct/class 单构造子字段 / 构造子值字段）；键指向接收者 span。
                if self.lsp_collect {
                    let member_cands = self.member_candidates(cxt, &tm, &ty_forced);
                    for (_, name, _) in member_cands.iter() {
                        self.completion_table
                            .push((recv_span, name.to_string()));
                    }
                }
                match ty_forced {
                    // 接收者类型是 Sum：字段=索引参数，类型取参数的**类型槽**
                    Val::Sum(sname, params, cases) => {
                        if let Some((pname, _, fty, _)) = params.iter().find(|(n, ..)| n == &f) {
                            if self.lsp_collect {
                                self.push_hover(cxt, f.to_span(), pname.to_span(), fty.as_ref().clone());
                            }
                            return Ok((
                                Tm::Obj(Box::new(tm), f.clone()),
                                fty.as_ref().clone(),
                            ));
                        }
                        if cases.len() == 1 && cases[0].data.contains(".mk") {
                            if let Some(e) = cxt.decl_get(&cases[0].data) {
                                let impl_vals: Vec<Val> = params
                                    .iter()
                                    .filter(|(_, _, _, i)| *i == Icit::Impl)
                                    .map(|(_, v, _, _)| v.as_ref().clone())
                                    .collect();
                                let mut ty = e.ty.clone();
                                let mut impl_idx = 0;
                                while let Val::Pi(bname, _, bdom, closure) =
                                    self.force(decl, ty)
                                {
                                    if bname.data == f.data {
                                        if self.lsp_collect {
                                            self.push_hover(cxt, f.to_span(), bname.to_span(), (*bdom).clone());
                                        }
                                        return Ok((
                                            Tm::Obj(Box::new(tm), f.clone()),
                                            (*bdom).clone(),
                                        ));
                                    }
                                    let u = if impl_idx < impl_vals.len() {
                                        let v = impl_vals[impl_idx].clone();
                                        impl_idx += 1;
                                        v
                                    } else {
                                        let proj =
                                            Tm::Obj(Box::new(tm.clone()), super::tmspan(&bname));
                                        self.eval(decl, &cxt.env, &proj)
                                    };
                                    ty = self.closure_apply(decl, &closure, u);
                                }
                            }
                        }
                        match self.trait_wrap(cxt, f.clone(), ty_orig, x, tm, recv_span)? {
                            Some(v) => Ok(v),
                            None => Err(Error::new(format!(
                                "{} has no field {}",
                                sname.data, f.data
                            ))),
                        }
                    }
                    // 接收者类型是构造子值：索引参数优先，否则剥构造子类型取字段真实类型
                    Val::SumCase {
                        typ,
                        case_name,
                        datas,
                    } => {
                        let (sname, params) = match self.force(decl, super::rc_take(typ)) {
                            Val::Sum(sname, params, _) => (sname, params),
                            _ => return Err(Error::new("ill-scoped SumCase".to_owned())),
                        };
                        if let Some((pname, _, fty, _)) =
                            params.iter().find(|(n, ..)| n == &f)
                        {
                            if self.lsp_collect {
                                self.push_hover(cxt, f.to_span(), pname.to_span(), fty.as_ref().clone());
                            }
                            return Ok((
                                Tm::Obj(Box::new(tm), f.clone()),
                                fty.as_ref().clone(),
                            ));
                        }
                        let ctor_ty = cxt
                            .decl_get(&format!("{}.{}", sname.data, case_name.data))
                            .ok_or_else(|| Error::new("missing constructor decl".to_owned()))?
                            .ty
                            .clone();
                        let impl_vals: Vec<Val> = params
                            .iter()
                            .filter(|(_, _, _, i)| *i == Icit::Impl)
                            .map(|(_, v, _, _)| v.as_ref().clone())
                            .collect();
                        let mut ty = ctor_ty;
                        let mut impl_idx = 0;
                        loop {
                            match self.force(decl, ty) {
                                Val::Pi(bname, _, bdom, closure) => {
                                    if bname.data == f.data {
                                        if self.lsp_collect {
                                            self.push_hover(cxt, f.to_span(), bname.to_span(), (*bdom).clone());
                                        }
                                        return Ok((
                                            Tm::Obj(Box::new(tm), f.clone()),
                                            (*bdom).clone(),
                                        ));
                                    }
                                    let u = if impl_idx < impl_vals.len() {
                                        let v = impl_vals[impl_idx].clone();
                                        impl_idx += 1;
                                        v
                                    } else {
                                        datas
                                            .iter()
                                            .find(|(n, _, _)| n == &bname)
                                            .map(|(_, v, _)| v.as_ref().clone())
                                            .ok_or_else(|| {
                                                Error::new(format!(
                                                    "no field {} on {}",
                                                    f.data, sname.data
                                                ))
                                            })?
                                    };
                                    ty = self.closure_apply(decl, &closure, u);
                                }
                                _ => {
                                    return match self.trait_wrap(cxt, f.clone(), ty_orig, x, tm, recv_span)? {
                                        Some(v) => Ok(v),
                                        None => Err(Error::new(format!(
                                            "{} has no field {}",
                                            sname.data, f.data
                                        ))),
                                    };
                                }
                            }
                        }
                    }
                    _ => match self.trait_wrap(cxt, f.clone(), ty_orig, x, tm, recv_span)? {
                        Some(v) => Ok(v),
                        None => Err(Error::new(format!("cannot project field {}", f.data))),
                    },
                }
            }

            // λ 推断：域用 fresh meta，值域闭包封口
            Raw::Lam(x, Either::Icit(i), t) => {
                let new_meta = self.fresh_meta(decl, cxt, Val::U(0));
                let a = self.eval(decl, &cxt.env, &new_meta);
                let new_cxt = cxt.bind(x.clone(), Rc::new(self.quote(decl, cxt.lvl, a.clone())), a.clone());
                let infered = self.infer_expr(&new_cxt, *t);
                let (t_inferred, b) = self.insert(&new_cxt, infered)?;
                let b_closure = self.close_val(decl, cxt, b);
                Ok((
                    Tm::Lam(x.clone(), i, Rc::new(t_inferred)),
                    Val::Pi(super::vspan(x), i, Rc::new(a), b_closure),
                ))
            }

            Raw::Lam(x, Either::Name(_), _) => Err(Error::new(format!("infer named lambda {x:?}"))),

            // 应用
            Raw::App(t, u, i) => {
                let (i, t, tty) = match i {
                    Either::Name(name) => {
                        let infered = self.infer_expr(cxt, *t);
                        let (t, tty) = self.insert_until_name(cxt, name, infered)?;
                        (Icit::Impl, t, tty)
                    }
                    Either::Icit(Icit::Impl) => {
                        let (t, tty) = self.infer_expr(cxt, *t)?;
                        (Icit::Impl, t, tty)
                    }
                    Either::Icit(Icit::Expl) => {
                        let infered = self.infer_expr(cxt, *t);
                        let (t, tty) = self.insert_t(cxt, infered)?;
                        (Icit::Expl, t, tty)
                    }
                };
                let (a, b_closure) = match self.force(decl, tty) {
                    Val::Pi(_, i_t, a, b_closure) => {
                        if i == i_t {
                            ((*a).clone(), b_closure)
                        } else {
                            return Err(Error::new(format!("icit mismatch {i:?} {i_t:?}")));
                        }
                    }
                    tty => {
                        let new_meta = self.fresh_meta(decl, cxt, Val::U(0));
                        let a = self.eval(decl, &cxt.env, &new_meta);
                        let b_closure = Closure(
                            cxt.env.clone(),
                            Rc::new(self.fresh_meta(
                                decl,
                                &cxt.bind(
                                    empty_span(SmolStr::new("x")),
                                    Rc::new(self.quote(decl, cxt.lvl, a.clone())),
                                    a.clone(),
                                ),
                                Val::U(0),
                            )),
                        );
                        self.unify_catch(
                            decl,
                            cxt,
                            Val::Pi(
                                super::vspan(empty_span(SmolStr::new("x"))),
                                i,
                                Rc::new(a.clone()),
                                b_closure.clone(),
                            ),
                            tty,
                        )?;
                        (a, b_closure)
                    }
                };
                let u_checked = self.check(cxt, *u, a)?;
                Ok((
                    Tm::App(Box::new(t), Box::new(u_checked.clone()), i),
                    self.closure_apply(decl, &b_closure, self.eval(decl, &cxt.env, &u_checked)),
                ))
            }

            Raw::U(x) => Ok((Tm::U(x), Val::U(x + 1))),

            Raw::Pi(x, i, a, b) => {
                let (a_checked, a_lvl) = self.check_universe(cxt, *a)?;
                let a_eval = self.eval(decl, &cxt.env, &a_checked);
                let (b_checked, b_lvl) = self.check_universe(
                    &cxt.bind(x.clone(), Rc::new(self.quote(decl, cxt.lvl, a_eval.clone())), a_eval),
                    *b,
                )?;
                Ok((
                    Tm::Pi(x, i, Rc::new(a_checked), Rc::new(b_checked)),
                    Val::U(std::cmp::max(a_lvl, b_lvl)),
                ))
            }

            Raw::Let(x, a, t, u) => {
                let a_is_hole = matches!(a.as_ref(), Raw::Hole);
                let a_checked = self.check_ty(cxt, *a)?;
                let va = self.eval(decl, &cxt.env, &a_checked);
                let t_checked = self.check(cxt, *t, va.clone())?;
                let vt = self.eval(decl, &cxt.env, &t_checked);
                if self.lsp_collect {
                    if a_is_hole {
                        self.push_inlay_hint(cxt, x.to_span().end_offset, va.clone());
                    }
                    self.push_hover(cxt, x.to_span(), x.to_span(), va.clone());
                }
                let (u_inferred, b) = self.infer_expr(
                    &cxt.define(
                        x.clone(),
                        Rc::new(t_checked.clone()),
                        vt.clone(),
                        Rc::new(a_checked.clone()),
                        va,
                    ),
                    *u,
                )?;
                Ok((
                    Tm::Let(
                        x,
                        Box::new(a_checked),
                        Box::new(t_checked),
                        Box::new(u_inferred),
                    ),
                    b,
                ))
            }

            Raw::Hole => {
                let new_meta = self.fresh_meta(decl, cxt, Val::U(0));
                let a = self.eval(decl, &cxt.env, &new_meta);
                let t = self.fresh_meta(decl, cxt, a.clone());
                Ok((t, a))
            }

            Raw::LiteralIntro(literal) => {
                // 观察面：字面量自身的类型
                if self.hover_wanted(literal.to_span()) {
                    self.hover_table
                        .push((literal.to_span(), literal.to_span(), "String".to_owned()));
                }
                Ok((Tm::LiteralIntro(literal), Val::LiteralType))
            }

            // match 只能在检查模式下使用（期望类型决定分支体怎么查）
            Raw::Match(..) => Err(Error::new(
                "match cannot be inferred; give it an expected type".to_owned(),
            )),

            Raw::Sum(name, params, cases, universe) => {
                let new_params = params
                    .iter()
                    .map(|(n, i, raw)| {
                        let (value_checked, value_ty) = self.infer_expr(cxt, raw.clone())?;
                        let ty = self.quote(decl, cxt.lvl, value_ty);
                        Ok((n.clone(), value_checked, ty, *i))
                    })
                    .collect::<Result<Vec<_>, Error>>()?;
                Ok((Tm::Sum(name, new_params, cases), Val::U(universe)))
            }

            Raw::SumCase {
                typ,
                case_name,
                datas,
            } => {
                let (typ_checked, _) = self.infer_expr(cxt, *typ)?;
                let typ_val = self.eval(decl, &cxt.env, &typ_checked);
                let datas = datas
                    .into_iter()
                    .map(|(n, raw, i)| {
                        let (tm, _) = self.infer_expr(cxt, raw)?;
                        Ok((n, tm, i))
                    })
                    .collect::<Result<Vec<_>, Error>>()?;
                // 观察面：构造子使用处 hover（键 = 枚举名.构造子名，与 decl 表键一致；
                // 类型从 decl 表取，按限定键记忆化渲染串）。
                if self.lsp_collect {
                    if let Val::Sum(sname, _, _) = &self.force(decl, typ_val.clone()) {
                        let key = format!("{}.{}", sname.data, case_name.data);
                        if let Some(e) = cxt.decl_get(&key) {
                            let ty = e.ty.clone();
                            self.push_ctor_hover(cxt, case_name.to_span(), &key, ty);
                        }
                    }
                }
                Ok((
                    Tm::SumCase {
                        typ: Box::new(typ_checked),
                        case_name,
                        datas,
                    },
                    typ_val,
                ))
            }
        }
    }
}
