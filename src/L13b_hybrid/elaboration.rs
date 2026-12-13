use std::rc::Rc;

use crate::{
    list::List,
    parser_lib::{Span, ToSpan},
};
use smol_str::SmolStr;

use super::{
    Closure, Cxt, DeclTm, Error, Infer, Ix, Lvl, MetaEntry, MetaVar, Tm, Val,
    cxt::DeclEntry,
    empty_span, lvl2ix,
    ast::{Decl, Either, Icit, Raw},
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
        let _prof_g = super::prof::enter(&super::prof::CHECK_NS);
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
                let (a_checked, va, t_checked, vt) = if matches!(a.as_ref(), Raw::Hole) {
                    // 无注解 let **且值是 match**（2026-12-09）：match 只能在 check
                    // 模式编译（分支体要有期望类型），而 let 没有注解可查——造一个
                    // fresh meta 当绑定类型，用 check 模式编译值。hdl-core 的
                    // `let newAcc = match acc { … };` 与 prelude 其它同形 let 靠这条。
                    if matches!(t.as_ref(), Raw::Match(..)) {
                        let a_ty = self.fresh_meta(decl, cxt, Val::U(0));
                        let va = self.eval(decl, &cxt.env, &a_ty);
                        let t_checked = self.check(cxt, *t, va.clone())?;
                        let vt = self.eval(decl, &cxt.env, &t_checked);
                        (a_ty, va, t_checked, vt)
                    } else {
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
                    }
                } else {
                    let a_checked = self.check_ty(cxt, *a)?;
                    let va = self.eval(decl, &cxt.env, &a_checked);
                    let t_checked = self.check(cxt, *t, va.clone())?;
                    let vt = self.eval(decl, &cxt.env, &t_checked);
                    (a_checked, va, t_checked, vt)
                };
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
                let _prof_g = super::prof::guard(&super::prof::MATCH_NS);
                super::prof::bump(&super::prof::MATCH_CALLS);
                let (tm, typ) = self.infer_expr(cxt, *expr)?;
                let mut compiler = Compiler::new();
                compiler.compile(self, typ, tm.clone(), &clauses, cxt, expected)?;
                Ok(Tm::Match(Box::new(tm), compiler.pats))
            }
            // 期望类型定向的投影派发（2026-12-09）：`x.into : UInt[vw]` 这类
            // 「out 参数由期望类型决定」的投影，靠 infer 模式选实例会先命中兜底
            // (`impl[T] Into[T] for T`) ⇒ 结果类型是 Self 本身，与期望判不等。
            // 这里把期望类型作为提示交给 trait_wrap；没有合格实例时退回无提示路径。
            (Raw::Obj(x, f), expected) => {
                let saved = self.out_hint.replace((f.data.clone(), expected.clone()));
                let inferred = self.infer_expr(cxt, Raw::Obj(x, f));
                self.out_hint = saved;
                let (t_inferred, inferred_type) = self.insert(cxt, inferred)?;
                self.unify_catch(decl, cxt, expected, inferred_type)?;
                Ok(t_inferred)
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
                                "meta type {:?} is not a universe",
                                other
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
    pub fn infer_owned(&mut self, mut cxt: Cxt, t: Decl) -> Result<(DeclTm, Val, Cxt), Error> {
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
                    Error::new(
                        self.take_trait_error()
                            .unwrap_or_else(|| "trait solve failed".to_owned()),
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
                // **同名合成 trait 去重**（2026-12-09）：同一个类型可以有多个
                // 'impl T { ... }' 块（bool.typort 有两块、list.typort 有三块），
                // 每块都脱糖成同一个合成 trait 名（'$trait_name$' + 类型拼写），
                // 第二块建 TraitDecl 时报 redefine，且**先写 trait 表再建 enum**，
                // 失败后把第一块的方法表覆盖掉（Boolean has no field not 的来源）。
                // 这里按块序加 '#n' 后缀，让每块得到独立合成 trait；方法分派仍由
                // trait_wrap 按方法名扫表，不依赖唯一名。!need_create 不动。
                let effective_trait_name = if need_create {
                    let base = trait_name.data.to_string();
                    let mut name = base.clone();
                    let mut n = 1u32;
                    while cxt.decl_get(&name).is_some() || self.trait_definition.contains_key(&name) {
                        n += 1;
                        name = format!("{base}#{n}");
                    }
                    trait_name.clone().map(|_| SmolStr::new(&name))
                } else {
                    trait_name.clone()
                };
                // **trait 默认方法填充**（2026-12-09）：impl 只提供部分方法时，
                // 其余由 trait 声明里的默认体补上，顺序按 trait 声明（mk 字段序）。
                // 此前 bridge 把默认体记成「语义损失」丢掉、elab_impl 也不填：
                // hdl-types 的 impl Data for Bool 少一个 <> 字段，mk 应用少一个实参，
                // 报 can't unify Data[Bool] == (<>: …) → Data[Bool]，并让 hdl-ops
                // 整片 trait impl 失败。
                let methods: Vec<Decl> = if need_create {
                    methods
                } else {
                    let tms = self
                        .trait_definition
                        .get(effective_trait_name.data.as_str())
                        .cloned();
                    let mut filled: Vec<Decl> = Vec::with_capacity(methods.len());
                    if let Some((_, _, tms)) = tms.clone() {
                        for (tm_name, tm_params, tm_ret, tm_default) in tms {
                            if let Some(d) = methods.iter().find(|d| {
                                matches!(d, Decl::Def { name, .. } if name.data == tm_name.data)
                            }) {
                                filled.push(d.clone());
                            } else if let Some(body) = tm_default {
                                filled.push(Decl::Def {
                                    name: tm_name,
                                    params: tm_params,
                                    ret_type: tm_ret,
                                    body,
                                });
                            } else {
                                return Err(Error::new(format!(
                                    "method `{}` has no default implementation",
                                    tm_name.data
                                )));
                            }
                        }
                    }
                    for d in methods.iter() {
                        let known = tms
                            .as_ref()
                            .map(|(_, _, tms)| {
                                let name = match d {
                                    Decl::Def { name, .. } => name.data.clone(),
                                    _ => SmolStr::new(""),
                                };
                                tms.iter().any(|(n, ..)| n.data == name)
                            })
                            .unwrap_or(false);
                        if !known {
                            filled.push(d.clone());
                        }
                    }
                    filled
                };
                if need_create {
                    let new_methods = methods
                        .iter()
                        .filter_map(|x| match x {
                            Decl::Def {
                                name,
                                params,
                                ret_type,
                                ..
                            } => Some((name.clone(), params.clone(), ret_type.clone(), None)),
                            _ => None,
                        })
                        .collect::<Vec<_>>();
                    let (_, _, nc) = self.infer_owned(
                        cxt,
                        Decl::TraitDecl {
                            name: effective_trait_name.clone(),
                            params: params.clone(),
                            methods: new_methods,
                        },
                    )?;
                    cxt = nc;
                }
                let base_lvl = cxt.lvl.0;
                for (x, a, _) in params.iter() {
                    let (a_checked, _) = self.check_universe(&cxt, a.clone())?;
                    let a_eval = self.eval(cxt.decl(), &cxt.env, &a_checked);
                    cxt = cxt.bind(
                        x.clone(),
                        Rc::new(self.quote(cxt.decl(), cxt.lvl, a_eval.clone())),
                        a_eval,
                    );
                }
                let self_typ = self.check_universe(&cxt, name.clone())?.0;
                let self_typ = self.force(
                    cxt.decl(),
                    self.eval(cxt.decl(), &cxt.env, &self_typ),
                );
                // 合成 trait（need_create）：TraitDecl 的参数向量是 [Self] ++ impl 参数，
                // 实例断言必须给出同样多的实参；否则 `trait_wrap` 构造的目标
                // （[recv] ++ 通配）与实例实参数不等，`try_resolve` 直接拒绝 ——
                // 泛型 inherent impl（`impl[T] List[T]`）的方法因此静默不可见。
                // （2026-12-09 修复；concrete impl 的 params 为空，行为不变。）
                let impl_param_raws: Vec<Raw> = if need_create {
                    params.iter().map(|(x, ..)| Raw::Var(x.clone())).collect()
                } else {
                    Vec::new()
                };
                let mut trait_param = vec![self_typ];
                trait_param.extend(
                    (0..impl_param_raws.len() as u32).map(|i| Val::vvar(Lvl(base_lvl + i))),
                );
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
                    .get(effective_trait_name.data.as_str())
                    .cloned()
                    .ok_or_else(|| Error::new(format!("trait `{}` not declared", trait_name.data)))?;
                // **实例 def 名保留 out 位**（2026-12-09，L13 同款）：同一个 Self 类型
                // 可以有只差输出参数的多个实例（`impl Into[Bool] for Nat` 与
                // `impl Into[String] for Nat`），过滤后名字会撞车（`redefine
                // "Into"[Sum(Nat)]`，show/hdl-types 各中一枪）。断言匹配仍用过滤后的
                // 实参（求解器按非 out 位匹配）。
                let trait_param_named = trait_param.clone();
                let trait_param = trait_param
                    .into_iter()
                    .zip(out_param.iter())
                    .filter(|x| !*x.1)
                    .map(|x| x.0)
                    .collect::<Vec<_>>();
                let typ_name = format!("{:?}{:?}", effective_trait_name.data, trait_param_named);
                let inst = Instance {
                    assertion: Assertion {
                        name: effective_trait_name.data.to_string(),
                        arguments: trait_param,
                    },
                    full_arguments: trait_param_named,
                    dependencies: List::new(),
                    lvl: effective_trait_name.clone().map(|_| SmolStr::new(&typ_name)),
                };
                self.trait_solver
                    .impl_trait_for(effective_trait_name.data.to_string(), inst);
                // 合成实例值：Trait.mk self traitParams... method-lambdas...
                let mut ret = std::iter::once(name.clone())
                    .chain(impl_param_raws.iter().cloned())
                    .chain(trait_params.iter().cloned())
                    .fold(
                        Raw::Var(effective_trait_name.clone().map(|x| SmolStr::new(format!("{x}.mk")))),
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
                let ret_type = impl_param_raws
                    .iter()
                    .chain(trait_params.iter())
                    .fold(
                        Raw::App(
                            Box::new(Raw::Var(effective_trait_name.clone())),
                            Box::new(name.clone()),
                            Either::Icit(Icit::Impl),
                        ),
                        |a, b| Raw::App(Box::new(a), Box::new(b.clone()), Either::Icit(Icit::Impl)),
                    );
                let (_, _, c) = self.infer_owned(
                    cxt,
                    Decl::Def {
                        name: effective_trait_name.clone().map(|_| SmolStr::new(&typ_name)),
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
    fn trait_wrap(
        &mut self,
        cxt: &Cxt,
        t: Span<SmolStr>,
        a: Val,
        x: Box<Raw>,
        tm: Tm,
    ) -> Result<Option<(Tm, Val)>, Error> {
        let _prof_g = super::prof::guard(&super::prof::WRAP_NS);
        super::prof::bump(&super::prof::WRAP_CALLS);
        let recv_disp = pretty_tm(0, cxt.names(), &tm);
        let decl = cxt.decl();
        // L12 Val 级求解：接收者类型直接作为断言第 1 实参（不再经 Typ 桥）。
        // 门槛与原 to_typ 同口径：只有可作类型的接收者才尝试 trait 候选，
        // 其余保留原投影错误（has no field / cannot project field）。
        let recv_typ = self.force_deep(decl, a);
        // **门槛放宽**（2026-12-04）：原实现只接受 `Sum` / `U` / 空 spine 的 `Rigid`，
        // 于是 `String`（`Val::LiteralType`）上的 `+` 投影直接返回 None ⇒ 报
        // `cannot project field +`。实测 `string.typort` 的 `impl Add[String, String]`
        // 因此完全不生效，prelude 里 64 条投影失败同源。
        //
        // 放宽到「所有**规范类型头**」：字面量类型、Π、和类型头、U 都是合法接收者；
        // 仍排除 `Flex`（未解 meta 不应据此选实例）与 `Prim`/`Decl`（中性计算）。
        // **未解 meta 接收者也放行**（2026-12-10）：`cong(x => x + 5, rfl)` 里 lambda
        // 的域是 fresh meta（`cong` 的 A 还没被 `e`/期望类型钉住），`x + 5` 的接收者
        // 类型就是 `Flex`。L13 用 `can_satisfy` + `unify_catch` 探针让候选留下、由后续
        // 合一钉住实例；L13a 之前直接 `return Ok(None)` ⇒ `cannot project field +`
        // （`examples/theorem_proving` 的 add_cong / add_cong_complex 即此）。
        // 放行后 `val_match` 的 `Flex` 臂让候选通过，实例选择与类型钉住交给后续合一
        // （与 out 位通配同一条既有机制）。
        let typ_ok = matches!(
            &recv_typ,
            Val::Sum(..) | Val::U(_) | Val::LiteralType | Val::Pi(..) | Val::Flex(..)
        ) || matches!(&recv_typ, Val::Rigid(_, sp) if sp.is_empty());
        if !typ_ok {
            return Ok(None);
        }
        // 通配实参（out 位/后续参数）：未解 Flex 在 val_match 里匹配一切。
        let wildcard = Val::Flex(MetaVar(u32::MAX), List::new());
        // clone 方法表（旧实现同款；trait_wrap 每调用一次的已知成本项）
        let table = self.trait_definition.clone();
        // 期望类型提示（2026-12-09）：`check` 在投影位置设置；只在该方法、且 trait 恰有
        // 一个 out 位时生效。用途：把合成项 trait 断言的 out 位与返回类型钉成期望类型。
        let hint: Option<Val> = self
            .out_hint
            .as_ref()
            .filter(|(m, _)| m.as_str() == t.data.as_str())
            .map(|(_, e)| e.clone());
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
            // **具体化 trait 实参**（2026-12-09）：只对**无 out 位**的 trait 做——
            // 有 out 位时过滤后的断言位置与合成 let 的参数位对不齐，保守退回通配。
            // 具体化后方法签名里的参数类型跟着实例化，`x => x.zz_expr` 的 x 不再
            // 是未解 meta（此前 hdl-utils 整片 cannot project field）。
            let mut instantiated: Option<Vec<Val>> = None;
            let _inst_g = super::prof::guard(&super::prof::WRAP_INST_NS);
            if out_param.iter().all(|x| !*x) && !args.is_empty() {
                if let Some(filled) = self
                    .trait_solver
                    .instantiate_for(trait_name, &recv_typ, &wildcard)
                {
                    if filled.len() == args.len() {
                        args = filled.clone();
                        instantiated = Some(filled);
                    }
                }
            }
            self.trait_solver.clean();
            let assertion = Assertion {
                name: trait_name.clone(),
                arguments: args.clone(),
            };
            let _synth_g = super::prof::guard(&super::prof::WRAP_SYNTH_NS);
            let synth_ok = match &hint {
                Some(exp) if out_param.iter().filter(|x| **x).count() == 1 => self
                    .trait_solver
                    .synth_hinted(assertion, out_param, exp)
                    .is_some(),
                _ => self.trait_solver.synth(assertion).is_some(),
            };

            if synth_ok {
                traits.push((
                    trait_name.clone(),
                    trait_params.clone(),
                    method.clone(),
                    instantiated,
                    out_param.clone(),
                ));
            }
        }
        let Some((
            trait_name,
            trait_params,
            (methods_name, methods_params, ret_type, _default_body),
            instantiated,
            out_param,
        )) = traits.into_iter().next()
        else {
            if has_method {
                return Err(Error::new(format!(
                    "`{}`: has no object `{}`",
                    recv_disp, t.data
                )));
            }
            return Ok(None);
        };
        // **out 位钉成期望类型**（2026-12-09）：期望已知且 trait 恰一个 out 位时，把
        // 合成项断言里该位、返回类型以及方法参数里的 out 参数名都换成期望项
        // （`quote` → `tm_to_raw` 引回）。否则派发项的 out 是未解 meta，兜底实例
        // `impl[T] Into[T] for T` 会先把它解成 Self（`p.into : UInt[vw]` 实测）。
        let out_pos = out_param.iter().position(|x| *x);
        let _exp_g = super::prof::guard(&super::prof::WRAP_EXP_NS);
        let exp_raw: Option<Raw> = hint
            .as_ref()
            .filter(|_| out_param.iter().filter(|x| **x).count() == 1)
            .and_then(|exp| {
                let tm = self.quote(cxt.decl(), cxt.lvl, exp.clone());
                self.tm_to_raw(cxt, &tm)
            });
        let (ret_type, methods_params) = match (&exp_raw, out_pos) {
            (Some(exp), Some(oi)) if oi > 0 => {
                let out_name = trait_params[oi].0.data.clone();
                let sub = |t: &Raw| Self::raw_subst_var(t, out_name.as_str(), exp);
                (
                    sub(&ret_type),
                    methods_params
                        .iter()
                        .map(|(n, ty, ic)| (n.clone(), sub(ty), *ic))
                        .collect::<Vec<_>>(),
                )
            }
            _ => (ret_type.clone(), methods_params.clone()),
        };
        // 合成项：let $m : Π(params ++ [$$: Trait self params, $this: Self] ++ methodParams)
        //              -> ret = λ... . $$.$m $this args ; $m x
        //
        // **`$$` 必须排在 `$this` 之前**（2026-12-09）：派发项 `$m x` 只给一个显式实参，
        // 位于它之前的隐式位（Self / T / $$）由 elaborator 的隐式插入补齐，`x` 落到
        // `$this` 上，剩余的才是方法自身参数。若 `$$` 排在 `$this` 之后，`$m x` 之后
        // 类型仍停在 `Π($$: Trait…)`——继续投影（`xs.rev.app`）会把接收者当成函数类型，
        // 派发 no-candidate（`has no object app`），prelude 的 list/vec 合成派发整片失效。
        let params = {
            let mut params = trait_params.clone();
            params.push((
                methods_name.clone().map(|_| SmolStr::new("$$")),
                {
                    let mut ret =
                        Raw::Var(methods_name.clone().map(|_| SmolStr::new(&trait_name)));
                    for (i, x) in trait_params.iter().enumerate() {
                        let arg = match (&exp_raw, out_param.get(i)) {
                            (Some(exp), Some(true)) if i > 0 => exp.clone(),
                            _ => Raw::Var(x.0.clone()),
                        };
                        ret = Raw::App(Box::new(ret), Box::new(arg), Either::Icit(Icit::Impl));
                    }
                    ret
                },
                Icit::Impl,
            ));
            params.push((
                methods_name.clone().map(|_| SmolStr::new("$this")),
                Raw::Var(methods_name.clone().map(|_| SmolStr::new("Self"))),
                Icit::Expl,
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
            Box::new({
                // **具体化实参的应用链**（2026-12-09）：推导出的 trait 实参作为
                // 项喂回 `$m`（icit 取合成 let 的 trait 参数位），方法签名里的
                // 绑定器类型随之实例化。任一实参转不回 Raw ⇒ 退回单实参应用。
                let mut call =
                    Raw::Var(methods_name.clone().map(|x| SmolStr::new(format!("${x}"))));
                if let Some(vals) = &instantiated {
                    let raw_args: Option<Vec<Raw>> = vals
                        .iter()
                        .map(|v| {
                            let tm = self.quote(cxt.decl(), cxt.lvl, v.clone());
                            self.tm_to_raw(cxt, &tm)
                        })
                        .collect();
                    if let Some(raw_args) = raw_args {
                        for (i, a) in raw_args.into_iter().enumerate() {
                            let icit = trait_params.get(i).map(|p| p.2).unwrap_or(Icit::Impl);
                            call = Raw::App(Box::new(call), Box::new(a), Either::Icit(icit));
                        }
                    }
                }
                call
            }),
        );
        // **接收者在项层应用，不再重精化其 Raw**（2026-12-10 性能修复）：
        // 接收者表达式已由调用方精化过（`tm`）。把它的 `Raw` 再塞进合成项，
        // 会让每个投影重新精化整棵接收者子树——`+`/投影长链因此指数爆炸
        // （实测 "a" + "b" + ... 50 项即分钟级）。这里只让合成项产生
        // “派发 shim”，事后 insert 隐式参数并 `Tm::App` 到 `tm` 上。
        let _infer_g = super::prof::guard(&super::prof::WRAP_INFER_NS);
        let (shim_tm, shim_ty) = self.infer_expr(cxt, decl_raw)?;
        // 隐式插入（Self / out 位 / $$）后，显式位就是 `$this`；接收者项直接复用。
        let (ins_tm, ins_ty) = self.insert(cxt, Ok((shim_tm, shim_ty)))?;
        let recv_val = self.eval(cxt.decl(), &cxt.env, &tm);
        match self.force(cxt.decl(), ins_ty) {
            Val::Pi(_, icit, dom, cl) => {
                self.unify_catch(decl, cxt, recv_typ.clone(), (*dom).clone())?;
                let ret_ty = self.closure_apply(cxt.decl(), &cl, recv_val);
                Ok(Some((
                    Tm::App(Box::new(ins_tm), Box::new(tm), icit),
                    ret_ty,
                )))
            }
            _ => Err(Error::new(format!("`{}`: has no object `{}`", recv_disp, t.data))),
        }
    }

    /// `Raw` 里的**变量替换**：`Raw::Var(name)` → `rep`（不在同名绑定器下替换，
    /// 避免遮蔽捕获）。只用于期望类型定向派发：把 trait 的 out 参数名换成期望项。
    fn raw_subst_var(t: &Raw, name: &str, rep: &Raw) -> Raw {
        match t {
            Raw::Var(x) if x.data == name => rep.clone(),
            Raw::Var(_) | Raw::U(_) | Raw::Hole | Raw::LiteralIntro(_) => t.clone(),
            Raw::Obj(h, f) => Raw::Obj(Box::new(Self::raw_subst_var(h, name, rep)), f.clone()),
            Raw::App(f, a, i) => Raw::App(
                Box::new(Self::raw_subst_var(f, name, rep)),
                Box::new(Self::raw_subst_var(a, name, rep)),
                i.clone(),
            ),
            Raw::Lam(x, i, b) => Raw::Lam(
                x.clone(),
                i.clone(),
                Box::new(if x.data == name { (**b).clone() } else { Self::raw_subst_var(b, name, rep) }),
            ),
            Raw::Pi(x, i, a, b) => Raw::Pi(
                x.clone(),
                i.clone(),
                Box::new(Self::raw_subst_var(a, name, rep)),
                Box::new(if x.data == name { (**b).clone() } else { Self::raw_subst_var(b, name, rep) }),
            ),
            Raw::Let(x, ty, val, body) => Raw::Let(
                x.clone(),
                Box::new(Self::raw_subst_var(ty, name, rep)),
                Box::new(Self::raw_subst_var(val, name, rep)),
                Box::new(if x.data == name { (**body).clone() } else { Self::raw_subst_var(body, name, rep) }),
            ),
            Raw::Match(scrut, arms) => Raw::Match(
                Box::new(Self::raw_subst_var(scrut, name, rep)),
                arms.iter()
                    .map(|(p, b)| (p.clone(), Self::raw_subst_var(b, name, rep)))
                    .collect(),
            ),
            Raw::Sum(n, params, cases, u) => Raw::Sum(
                n.clone(),
                params
                    .iter()
                    .map(|(pn, i, pr)| (pn.clone(), i.clone(), Self::raw_subst_var(pr, name, rep)))
                    .collect(),
                cases.clone(),
                *u,
            ),
            Raw::SumCase { typ, case_name, datas } => Raw::SumCase {
                typ: Box::new(Self::raw_subst_var(typ, name, rep)),
                case_name: case_name.clone(),
                datas: datas
                    .iter()
                    .map(|(dn, d, i)| (dn.clone(), Self::raw_subst_var(d, name, rep), i.clone()))
                    .collect(),
            },
        }
    }

    /// `Tm`（`quote` 的产物，de Bruijn 索引）→ `Raw`（parser AST 形态）。
    ///
    /// 只在 `trait_wrap` 里用：把**从接收者类型推导出的 trait 实参**作为项重新
    /// 喂给精化器，使合成派发项 `$m <args> x` 的隐式参数被具体值实例化，方法
    /// 签名里的绑定器类型不再是未解 meta（`x => x.zz_expr` 的 `x : ?T` 投影
    /// 报 cannot project）。值先 **quote 成 Tm** 再转 Raw：作用域/遮蔽由 quote
    /// 的层级换算保证，Raw 侧只剩名字查表。
    ///
    /// 只有类型形态（Var/Decl/App/Sum/SumCase/U/Pi/Lam/Obj/Prim/字面量）可转；
    /// Meta / Let / Match / AppPruning 等返回 None，调用方退回通配派发。
    fn tm_to_raw(&self, cxt: &Cxt, tm: &Tm) -> Option<Raw> {
        Some(match tm {
            Tm::Var(Ix(ix)) => {
                let name = cxt.names().iter().nth(*ix as usize)?.clone();
                Raw::Var(empty_span(name))
            }
            Tm::Decl(n) | Tm::Prim(n) => Raw::Var(empty_span(n.clone())),
            Tm::U(u) => Raw::U(*u),
            Tm::LiteralType => Raw::Var(empty_span(SmolStr::new("String"))),
            Tm::LiteralIntro(s) => Raw::LiteralIntro(s.clone()),
            Tm::App(f, a, i) => Raw::App(
                Box::new(self.tm_to_raw(cxt, f)?),
                Box::new(self.tm_to_raw(cxt, a)?),
                Either::Icit(*i),
            ),
            Tm::Obj(h, n) => Raw::Obj(Box::new(self.tm_to_raw(cxt, h)?), n.clone()),
            Tm::Pi(n, i, a, b) => Raw::Pi(
                n.clone(),
                *i,
                Box::new(self.tm_to_raw(cxt, a)?),
                Box::new(self.tm_to_raw(cxt, b)?),
            ),
            Tm::Lam(n, i, b) => Raw::Lam(
                n.clone(),
                Either::Icit(*i),
                Box::new(self.tm_to_raw(cxt, b)?),
            ),
            // 类型应用：Sum 值转成 `Name arg...`（绕开 Raw::Sum 的 universe/cases）。
            Tm::Sum(n, params, _) => {
                let mut out = Raw::Var(n.clone());
                for (_, v, _, i) in params.iter() {
                    out = Raw::App(
                        Box::new(out),
                        Box::new(self.tm_to_raw(cxt, v)?),
                        Either::Icit(*i),
                    );
                }
                out
            }
            Tm::SumCase { case_name, datas, .. } => {
                let mut out = Raw::Var(case_name.clone());
                for (_, v, i) in datas.iter() {
                    out = Raw::App(
                        Box::new(out),
                        Box::new(self.tm_to_raw(cxt, v)?),
                        Either::Icit(*i),
                    );
                }
                out
            }
            _ => return None,
        })
    }
    pub fn infer_expr(&mut self, cxt: &Cxt, t: Raw) -> Result<(Tm, Val), Error> {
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
                        // （receiver span = 枚举名 token）。
                        if self.lsp_collect {
                            let enum_val = cxt.decl_get(&n.data).map(|e| e.val.clone());
                            if let Some(v) = enum_val {
                                if let Val::Sum(_, _, cases) = self.force(decl, v) {
                                    for c in cases.iter() {
                                        self.completion_table.push((n.to_span(), c.data.to_string()));
                                    }
                                }
                            }
                        }
                        let key = format!("{}.{}", n.data, f.data);
                        if let Some(e) = cxt.decl_get(&key) {
                            return Ok((Tm::Decl(SmolStr::new(key)), e.ty.clone()));
                        }
                    }
                }
                let recv_span = surface::raw_span(&x);
                let (tm, ty) = self.infer_expr(cxt, (*x).clone())?;
                let ty_orig = ty.clone();
                let ty_forced = self.force(decl, ty);
                // 观察面：投影的补全候选 = 接收者类型上的字段名（Sum 的索引参数 /
                // 构造子值的字段）；receiver span 取表达式折叠出的源码区间。
                if self.lsp_collect {
                    match &ty_forced {
                        Val::Sum(_, params, _) => {
                            for (n, ..) in params.iter() {
                                self.completion_table.push((recv_span, n.data.to_string()));
                            }
                        }
                        Val::SumCase { datas, .. } => {
                            for (n, _, _) in datas.iter() {
                                self.completion_table.push((recv_span, n.data.to_string()));
                            }
                        }
                        _ => {}
                    }
                }
                match ty_forced {
                    // 接收者类型是 Sum：字段=索引参数，类型取参数的**类型槽**
                    Val::Sum(sname, params, cases) => {
                        if let Some((_, _, fty, _)) = params.iter().find(|(n, ..)| n == &f) {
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
                        match self.trait_wrap(cxt, f.clone(), ty_orig, x, tm)? {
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
                        if let Some((_, _, fty, _)) =
                            params.iter().find(|(n, ..)| n == &f)
                        {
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
                                    return match self.trait_wrap(cxt, f.clone(), ty_orig, x, tm)? {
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
                    _ => match self.trait_wrap(cxt, f.clone(), ty_orig, x, tm)? {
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
                let a_checked = self.check_ty(cxt, *a)?;
                let va = self.eval(decl, &cxt.env, &a_checked);
                let t_checked = self.check(cxt, *t, va.clone())?;
                let vt = self.eval(decl, &cxt.env, &t_checked);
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
