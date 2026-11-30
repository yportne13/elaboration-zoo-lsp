use colored::Colorize;
use smol_str::SmolStr;

use crate::list::List;
use crate::parser_lib::Span;

use super::{
    Ix, Infer, Lvl, MetaEntry, MetaVar, PatternDetail, Spine, SumCaseDatas, Tm, UnifyError, UnifyKind, VTy, Val, cxt::Cxt,
    is_nat_sum, lvl2ix, parser::syntax::Icit, syntax::Pruning, empty_span, pretty::pretty_tm,
    typeclass::{Assertion, Instance}, Raw, Rc, Decl, decl_prim,
    pattern_match::Compiler,
};

use std::collections::HashMap;
use rustc_hash::FxHashMap;
use std::collections::HashSet;

/// [`Infer::solve_multi_trait`] 的待解条目快照缓冲池：旧实现每次调用
/// `self.trait_metas.clone()` 整表快照（该表整个会话保持 prelude 规模），
/// 改为 retain 单遍 + 待解条目收进带所有权的小缓冲，按 LIFO 复用（嵌套
/// solve 重入链各取各的缓冲，互不踩），暖机后零分配。池上限 = 最大 solve
/// 重入深度。见 twin 侧同点位 `bump_spine_iter/typeclass.rs` 的
/// TRAIT_METAS_SNAP_POOL（12c23b9，含 A/B 数据）。
thread_local! {
    static TRAIT_METAS_SNAP_POOL: std::cell::RefCell<Vec<Vec<MetaVar>>> =
        std::cell::RefCell::new(Vec::new());
}

/// True when `v` is an application of a *prim-backed* declaration.  Such a
/// value only reaches the re-eval branches below after `unify`'s entry
/// `force` already re-ran the prim (force's `Val::Decl` arm retries it) and
/// got `None`; a quote→eval round trip merely re-applies the same prim to
/// semantically identical arguments, so re-evaluating can never make
/// progress.  Checking the decl table directly (instead of comparing the
/// re-evaled value for `Rc` identity, which breaks whenever eval rebuilds an
/// argument — e.g. any concrete `Nat`) lets the arms treat these as opaque
/// leaves without paying the quote+eval or burning fuel.
fn is_prim_application(decl: &Decl, v: &Val) -> bool {
    match v {
        Val::Decl(x, _) => decl.get(&x.data).and_then(decl_prim).is_some(),
        _ => false,
    }
}


/// 特化合一的进行时状态（dpm-nbe `unifyS` 的 Γ-shrinking + ɑ-accumulation 的
/// Rust 形态，布局与 L12 `SpecSolve` 同构）。
///
/// `solvable` = 本子句可解的 rigid 层级（模式槽 + 外层 bind 槽基线）；
/// `acc` = 已解出的替换——模式编译器的 σ 作种子，方程途中叠加，调用方在
/// 方程结束后取走 `acc` 作为新 σ（臂边界回滚 = 恢复快照指针）。
pub(crate) struct SpecSolve<'a> {
    pub(crate) solvable: &'a [Lvl],
    pub(crate) acc: Rc<super::Subst>,
}

#[derive(Debug, Clone)]
pub struct PartialRenaming {
    pub occ: Option<MetaVar>,
    pub dom: Lvl,
    pub cod: Lvl,
    pub ren: Rc<FxHashMap<u32, Lvl>>,
}

/// Whether `v_app` can be called on this value without panicking.
/// Match/Call are included: a stuck match applied to an argument stays stuck
/// (see `Infer::v_app`), so eta-expansion against a lambda can proceed.
fn is_appliable(v: &Val) -> bool {
    matches!(
        v,
        Val::Lam(..)
            | Val::Flex(..)
            | Val::Rigid(..)
            | Val::Decl(..)
            | Val::Obj(..)
            | Val::Call(..)
            | Val::Match(..)
    )
}

/// True if `v` contains no unsolved metavariable anywhere (conservative:
/// Lam/Pi/Match/Call report "contains flex" because their bodies may embed
/// `Tm::Meta`, even though the closure itself is inert until applied).
fn val_has_no_flex(v: &Val) -> bool {
    match v {
        Val::Flex(..) => false,
        Val::Rigid(_, sp) | Val::Decl(_, sp) | Val::Obj(_, _, sp) => {
            sp.iter().all(|(a, _)| val_has_no_flex(a))
        }
        Val::Sum(_, params, _, _) => {
            params.iter().all(|(_, p, ty, _)| val_has_no_flex(p) && val_has_no_flex(ty))
        }
        Val::SumCase { typ, datas, .. } => {
            val_has_no_flex(typ) && datas.iter().all(|(_, d, _)| val_has_no_flex(d))
        }
        Val::U(_) | Val::LiteralType | Val::LiteralIntro(_) | Val::Nat(_) => true,
        Val::Lam(..) | Val::Pi(..) | Val::Match(..) | Val::Call(..) => false,
        Val::VSub(..) => false,
    }
}

/// True if either spine contains a value with an unsolved meta anywhere.
fn spines_contain_flex(sp: &Spine, sp_prime: &Spine) -> bool {
    sp.iter().any(|(v, _)| !val_has_no_flex(v))
        || sp_prime.iter().any(|(v, _)| !val_has_no_flex(v))
}

fn lift(pr: &PartialRenaming) -> PartialRenaming {
    let mut new_ren = pr.ren.clone();
    Rc::make_mut(&mut new_ren).insert(pr.cod.0, pr.dom);
    PartialRenaming {
        occ: pr.occ,
        dom: pr.dom + 1,
        cod: pr.cod + 1,
        ren: new_ren,
    }
}

fn skip(pr: &PartialRenaming) -> PartialRenaming {
    PartialRenaming {
        occ: pr.occ,
        dom: pr.dom,         // decrement dom
        cod: pr.cod + 1,     // decrement cod
        ren: pr.ren.clone(), // no change in ren
    }
}

#[derive(Debug, Clone, Copy)]
enum SpinePruneStatus {
    OKRenaming,
    OKNonRenaming,
    NeedsPruning,
}

/// Unify a native `Nat(k)` with the fields of a `Nat` constructor whose
/// head is `index`/`datas` (a possibly-stuck unary chain).  `succ d` equals
/// `Nat(k)` iff `k > 0` and `d` equals `Nat(k-1)`; `zero` equals `Nat(0)`.
fn unify_nat_chain(
    infer: &mut Infer,
    l: Lvl,
    cxt: &Cxt,
    k: u64,
    index: u32,
    datas: &SumCaseDatas,
    fuel: u32,
) -> Result<(), UnifyError> {
    match index {
        0 if datas.is_empty() => {
            if k == 0 { Ok(()) } else { Err(UnifyError::Basic) }
        }
        1 if datas.len() == 1 => {
            if k > 0 {
                let (_, d, _) = &datas[0];
                let prev = Val::Nat(k - 1).into();
                infer.unify(l, cxt, &prev, d, fuel)
            } else {
                Err(UnifyError::Basic)
            }
        }
        _ => Err(UnifyError::Basic),
    }
}

impl Infer {
    fn invert_go(
        &self,
        decl: &Decl,
        sp: &Spine,
    ) -> Result<(Lvl, FxHashMap<u32, Lvl>, HashSet<u32>, List<(Lvl, Icit)>), UnifyError> {
        match sp {
            List { head: None, .. } => Ok((Lvl(0), FxHashMap::default(), HashSet::new(), List::new())),
            a => {
                let (dom, mut ren, mut nlvars, fsp) = self.invert_go(decl, &a.tail())?;
                match self.force(decl, &a.head().unwrap().0).as_ref() {
                    Val::Rigid(x, List { head: None, .. }) => {
                        let in_nlvars = nlvars.contains(&x.0);
                        if ren.contains_key(&x.0) {
                            ren.remove(&x.0);
                            if !in_nlvars {
                                nlvars.insert(x.0);
                            }
                        } else if !in_nlvars {
                            ren.insert(x.0, dom);
                        }
                        Ok((dom + 1, ren, nlvars, fsp.prepend((*x, a.head().unwrap().1))))
                    }
                    // 不可逆的 spine（实参不是裸 rigid）：解不出来 ≠ 矛盾
                    //（P3 第二刀：rename/invert/solve 族的失败一律 Undecided）。
                    _ => {
                        self.note_unify_kind(UnifyKind::Undecided);
                        Err(UnifyError::Stuck)
                    }
                }
            }
        }
    }
    pub fn invert(
        &self,
        gamma: Lvl,
        decl: &Decl,
        sp: &Spine,
    ) -> Result<(PartialRenaming, Option<Pruning>), UnifyError> {
        //println!("{} {:?} {:?}", "invert".green(), gamma, sp);
        let (dom, ren, nlvars, fsp) = self.invert_go(decl, sp)?;

        Ok((
            PartialRenaming {
                occ: None,
                dom,
                cod: gamma,
                ren: Rc::new(ren),
            },
            if nlvars.is_empty() {
                None
            } else {
                Some(fsp.map(|(x, i)| {
                    if nlvars.contains(&x.0) {
                        None
                    } else {
                        Some(*i)
                    }
                }))
            },
        ))
    }
    fn prune_ty_go(
        &mut self,
        decl: &Decl,
        rev: &[Option<Icit>],
        pren: &PartialRenaming,
        a: &Rc<Val>,
    ) -> Result<Rc<Tm>, UnifyError> {
        // 掩码按"外→内"配对 Π 层：`rev` 头 = 最外层槽位（`prune_ty` 已把
        // Pruning 反转——List 头是最内层）。旧实现直接按链头配对外层 Π，
        // 多层 telescope + 混合掩码时掩码与 Π 层错位（L05–L12 已修的同款；
        // 快版 `prune_ty_bump` 亦 `mask_inner_first.iter().rev()`）。
        let a = self.force(decl, a);
        match (rev.split_first(), a.as_ref()) {
            (None, _) => self.rename(decl, pren, &a),
            (Some((Some(_), rest)), Val::Pi(x, i, a, b)) => {
                let a = self.rename(decl, pren, a)?;
                let b = self.closure_apply(decl, b, Val::vvar(pren.cod).into());
                let b = self.prune_ty_go(decl, rest, &lift(pren), &b)?;
                Ok(Tm::Pi(x.clone(), *i, a, b).into())
            }
            (Some((None, rest)), Val::Pi(_, _, _, b)) => {
                let b = self.closure_apply(decl, b, Val::vvar(pren.cod).into());
                self.prune_ty_go(decl, rest, &skip(pren), &b)
            }
            _ => {
                // 剪枝时类型形状与 Pruning 不符：解不出来，不是矛盾。
                self.note_unify_kind(UnifyKind::Undecided);
                Err(UnifyError::Basic)
            }
        }
    }
    pub fn prune_ty(&mut self, decl: &Decl, pr: &Pruning, a: &Rc<Val>) -> Result<Rc<Tm>, UnifyError> {
        // Pruning 头 = 最内层槽位；meta 类型的 Π 层从最外层剥起——先反转
        // 成"外→内"（RevPruning，L05–L12 的 pruneTy 同款）。旧移植未反转，
        // 多层非线性 pruning 下与快版分叉。
        let mut rev: Vec<Option<Icit>> = pr.iter().copied().collect();
        rev.reverse();
        self.prune_ty_go(
            decl,
            &rev,
            &PartialRenaming {
                occ: None,
                dom: Lvl(0),
                cod: Lvl(0),
                ren: Rc::new(FxHashMap::default()),
            },
            a,
        )
    }
    fn prune_meta(&mut self, decl: &Decl, pruning: Pruning, m: MetaVar) -> Result<MetaVar, UnifyError> {
        let (mty, origin_ty, span) = match self.meta[m.0 as usize] {
            MetaEntry::Unsolved(ref a, _, ref o, s) => (a.clone(), o.clone(), s),
            // force 在 fuel 耗尽时会把已解 meta 当未解返回（拒绝展开），
            // 随后走到的剪枝/求解按合一失败降级，不 panic——与"fuel 耗尽
            // 按未解失败"的既有降级故事一致（L07 修复 3 同款；窗口：恰在
            // 1→0 递减帧内）
            _ => {
                // meta 已解（或 fuel 耗尽窗口把它当未解）：降级失败，非矛盾。
                self.note_unify_kind(UnifyKind::Undecided);
                return Err(UnifyError::Basic);
            }
        };

        let prune_ty = self.prune_ty(decl, &pruning, &mty)?;
        let prunedty = self.eval(decl, &List::new(), &prune_ty);
        let mut empty_cxt = Cxt::empty();
        empty_cxt.decl = Rc::new(decl.clone());
        let m_prime = MetaVar(self.new_meta(prunedty, empty_cxt, origin_ty, span));

        let solution = self.eval(
            decl,
            &List::new(),
            &self.lams(
                Lvl(pruning.len() as u32), // Assuming Lvl is based on length of pruning
                decl,
                &mty,
                Tm::AppPruning(Tm::Meta(m_prime).into(), pruning).into(),
            ),
        );

        self.meta[m.0 as usize] = MetaEntry::Solved(solution, mty);
        Ok(m_prime)
    }
    fn prune_vflex_go(
        &mut self,
        decl: &Decl,
        pren: &PartialRenaming,
        sp: Spine,
    ) -> Result<(List<(Option<Rc<Tm>>, Icit)>, SpinePruneStatus), UnifyError> {
        if sp.head().is_none() {
            Ok((List::new(), SpinePruneStatus::OKRenaming))
        } else {
            let (sp_rest, status) = self.prune_vflex_go(decl, pren, sp.tail())?;
            let t = self.force(decl, &sp.head().unwrap().0);
            match t.as_ref() {
                Val::Rigid(x, List { head: None, .. }) => match (pren.ren.get(&x.0), status) {
                    (Some(x), _) => Ok((
                        sp_rest
                            .prepend((Some(Tm::Var(lvl2ix(pren.dom, *x)).into()), sp.head().unwrap().1)),
                        status,
                    )),
                    (None, SpinePruneStatus::OKNonRenaming) => {
                        // 非线性实参无法剪掉：解不出来。
                        self.note_unify_kind(UnifyKind::Undecided);
                        Err(UnifyError::Basic)
                    }
                    (None, _) => Ok((
                        sp_rest.prepend((None, sp.head().unwrap().1)),
                        SpinePruneStatus::NeedsPruning,
                    )),
                },
                _ => match status {
                    SpinePruneStatus::NeedsPruning => {
                        self.note_unify_kind(UnifyKind::Undecided);
                        Err(UnifyError::Basic)
                    }
                    _ => {
                        let t = self.rename(decl, pren, &t)?;
                        Ok((
                            sp_rest.prepend((Some(t), sp.head().unwrap().1)),
                            SpinePruneStatus::OKNonRenaming,
                        ))
                    }
                },
            }
        }
    }
    fn prune_vflex(
        &mut self,
        decl: &Decl,
        pren: &PartialRenaming,
        m: MetaVar,
        sp: Spine,
    ) -> Result<Rc<Tm>, UnifyError> {
        let (sp, status) = self.prune_vflex_go(decl, pren, sp)?;

        let m_prime = match status {
            SpinePruneStatus::OKRenaming => {
                match self.meta[m.0 as usize] {
                    MetaEntry::Unsolved(_, _, _, _) => m,
                    // fuel 耗尽窗口（同 prune_meta 注）：已解 meta 被 force
                    // 当未解返回后走到这里，按失败降级（L07 修复 3 同款）
                    _ => {
                        self.note_unify_kind(UnifyKind::Undecided);
                        return Err(UnifyError::Basic);
                    }
                }
            }
            SpinePruneStatus::OKNonRenaming => {
                match self.meta[m.0 as usize] {
                    MetaEntry::Unsolved(_, _, _, _) => m,
                    // fuel 耗尽窗口（同 prune_meta 注）
                    _ => {
                        self.note_unify_kind(UnifyKind::Undecided);
                        return Err(UnifyError::Basic);
                    }
                }
            }
            SpinePruneStatus::NeedsPruning => {
                self.prune_meta(decl, sp.map(|(mt, i)| mt.as_ref().map(|_| *i)), m)?
            }
        };

        let t = sp.iter().fold(Tm::Meta(m_prime), |t, (mu, i)| {
            if let Some(u) = mu {
                Tm::App(t.into(), u.clone(), *i)
            } else {
                t
            }
        }); //TODO:need rev()?

        Ok(t.into())
    }
    fn rename_sp(&mut self, decl: &Decl, pren: &PartialRenaming, t: Rc<Tm>, sp: &Spine) -> Result<Rc<Tm>, UnifyError> {
        match sp {
            List { head: None, .. } => Ok(t),
            a => {
                let t = self.rename_sp(decl, pren, t, &a.tail())?;
                let u = self.rename(decl, pren, &a.head().unwrap().0)?;
                Ok(Tm::App(t, u, a.head().unwrap().1).into())
            }
        }
    }
    pub fn rename(&mut self, decl: &Decl, pren: &PartialRenaming, t: &Rc<Val>) -> Result<Rc<Tm>, UnifyError> {
        let t = self.force(decl, t);
        match t.as_ref() {
            // 深链载体（Sum / SumCase / Obj）交给帧式收集器：树高与 native
            // 栈解耦（B1 栈安全化）。语义与逐点递归**逐项等价**——子件顺序、
            // spine 应用序、同一 pren 无 lift 三点都对位；Lam/Pi/Match/spine
            // 头结构嵌套浅，仍走普通递归臂。
            Val::Sum(..) | Val::SumCase { .. } | Val::Obj(..) => {
                self.rename_deep(decl, pren, &t)
            }
            _ => self.rename_arm(decl, pren, &t),
        }
    }

    /// rename 的深链帧式收集器（移植自 L12 rename_deep）。
    ///
    /// 语义不变式（B1 只换执行形态，不改判定）：
    /// - Sum 的 pending = 每个参数的 [实参值, 类型] 交替（L13 的参数是
    ///   (名, Rc<Val>, Rc<Ty>, Icit)，类型本身也是 Val——两者都不 lift）；
    /// - SumCase 的 pending = [typ] ++ datas（datas 都不 lift）；
    /// - Obj 的 pending = [被投影者] ++ spine 实参，实参按 List 头→尾入列，
    ///   组装时逆序折叠 = rename_sp 的应用序（尾的实参最先应用）；
    /// - 子件回落 [Self::rename_arm]（同 pren，无 lift）；帧不持有 renaming。
    fn rename_deep(
        &mut self,
        decl: &Decl,
        pren: &PartialRenaming,
        root: &Rc<Val>,
    ) -> Result<Rc<Tm>, UnifyError> {
        enum FrameKind {
            Sum {
                name: Span<SmolStr>,
                cases: super::TmSumCases,
                is_trait: bool,
                metas: Vec<(Span<SmolStr>, Icit)>,
            },
            SumCase {
                is_trait: bool,
                index: u32,
                datas_metas: Vec<(Span<SmolStr>, Icit)>,
            },
            Obj {
                name: Span<SmolStr>,
            },
        }
        struct Frame {
            pending: Vec<Rc<Val>>,
            icits: Vec<Icit>,
            kind: FrameKind,
            done: Vec<Rc<Tm>>,
            idx: usize,
        }
        fn frame_new(v: &Rc<Val>) -> Frame {
            match v.as_ref() {
                Val::Sum(name, params, cases, is_trait) => {
                    let mut pending = Vec::with_capacity(params.len() * 2);
                    let mut metas = Vec::with_capacity(params.len());
                    for (n, val, ty, i) in params.iter() {
                        pending.push(val.clone());
                        pending.push(ty.clone());
                        metas.push((n.clone(), *i));
                    }
                    let n_all = pending.len();
                    Frame {
                        pending,
                        icits: Vec::new(),
                        kind: FrameKind::Sum {
                            name: name.clone(),
                            cases: cases.clone(),
                            is_trait: *is_trait,
                            metas,
                        },
                        done: Vec::with_capacity(n_all),
                        idx: 0,
                    }
                }
                Val::SumCase {
                    is_trait,
                    typ,
                    index,
                    datas,
                } => {
                    let mut pending = Vec::with_capacity(datas.len() + 1);
                    pending.push(typ.clone());
                    let mut datas_metas = Vec::with_capacity(datas.len());
                    for (n, val, i) in datas.iter() {
                        pending.push(val.clone());
                        datas_metas.push((n.clone(), *i));
                    }
                    let n_all = pending.len();
                    Frame {
                        pending,
                        icits: Vec::new(),
                        kind: FrameKind::SumCase {
                            is_trait: *is_trait,
                            index: *index,
                            datas_metas,
                        },
                        done: Vec::with_capacity(n_all),
                        idx: 0,
                    }
                }
                Val::Obj(x, name, sp) => {
                    let mut pending = vec![x.clone()];
                    let mut icits = Vec::new();
                    for (u, i) in sp.iter() {
                        pending.push(u.clone());
                        icits.push(*i);
                    }
                    let n_all = pending.len();
                    Frame {
                        pending,
                        icits,
                        kind: FrameKind::Obj { name: name.clone() },
                        done: Vec::with_capacity(n_all),
                        idx: 0,
                    }
                }
                _ => unreachable!("rename_deep 只接 Sum/SumCase/Obj"),
            }
        }
        fn frame_assemble(frame: Frame) -> Rc<Tm> {
            match frame.kind {
                FrameKind::Sum {
                    name,
                    cases,
                    is_trait,
                    metas,
                } => {
                    let mut it = frame.done.into_iter();
                    let params = metas
                        .into_iter()
                        .map(|(n, i)| {
                            let v = it.next().unwrap();
                            let t = it.next().unwrap();
                            (n, v, t, i)
                        })
                        .collect::<Vec<_>>();
                    Tm::Sum(name, Rc::new(params), cases, is_trait).into()
                }
                FrameKind::SumCase {
                    is_trait,
                    index,
                    datas_metas,
                } => {
                    let mut it = frame.done.into_iter();
                    let typ = it.next().unwrap();
                    let datas = datas_metas
                        .into_iter()
                        .map(|(n, i)| (n, it.next().unwrap(), i))
                        .collect::<Vec<_>>();
                    Tm::SumCase {
                        is_trait,
                        typ,
                        index,
                        datas: Rc::new(datas),
                    }
                    .into()
                }
                FrameKind::Obj { name } => {
                    let mut it = frame.done.into_iter();
                    let head: Rc<Tm> = Tm::Obj(it.next().unwrap(), name).into();
                    let args: Vec<Rc<Tm>> = it.collect();
                    let mut acc = head;
                    for (u, i) in args.into_iter().zip(frame.icits).rev() {
                        acc = Tm::App(acc, u, i).into();
                    }
                    acc
                }
            }
        }
        let mut frames: Vec<Frame> = vec![frame_new(root)];
        let mut result: Option<Rc<Tm>> = None;
        while let Some(frame) = frames.last_mut() {
            if frame.idx == frame.pending.len() {
                let frame = frames.pop().unwrap();
                let tm = frame_assemble(frame);
                match frames.last_mut() {
                    Some(parent) => {
                        parent.done.push(tm);
                        parent.idx += 1;
                    }
                    None => result = Some(tm),
                }
                continue;
            }
            let w = self.force(decl, &frame.pending[frame.idx].clone());
            match w.as_ref() {
                Val::Sum(..) | Val::SumCase { .. } | Val::Obj(..) => {
                    frames.push(frame_new(&w));
                }
                _ => {
                    let tm = self.rename_arm(decl, pren, &w)?;
                    let frame = frames.last_mut().unwrap();
                    frame.done.push(tm);
                    frame.idx += 1;
                }
            }
        }
        Ok(result.expect("rename_deep 至少产生一个 Tm"))
    }

    fn rename_arm(&mut self, decl: &Decl, pren: &PartialRenaming, t: &Rc<Val>) -> Result<Rc<Tm>, UnifyError> {
        match t.as_ref() {
            Val::Flex(m_prime, sp) => match pren.occ {
                Some(m) if m == *m_prime => {
                    // 要 rename 的值提到正在求解的 meta 本身（rename 视角的
                    // occurs）：解不出来，不是矛盾。
                    self.note_unify_kind(UnifyKind::Undecided);
                    Err(UnifyError::Basic)
                }
                _ => self.prune_vflex(decl, pren, *m_prime, sp.clone()),
            },
            Val::Rigid(x, sp) => match pren.ren.get(&x.0) {
                None => {
                    // 作用域越界：目标上下文无法表达该变量（Agda 同情境报
                    // "cannot generalize"/blocked，而非矛盾）。
                    self.note_unify_kind(UnifyKind::Undecided);
                    Err(UnifyError::Basic)
                }, // scope error
                Some(x_prime) => {
                    let t = Tm::Var(lvl2ix(pren.dom, *x_prime));
                    self.rename_sp(decl, pren, t.into(), sp)
                }
            },
            Val::Decl(x, sp) => {
                let t = Tm::Decl(x.clone());
                self.rename_sp(decl, pren, t.into(), sp)
            }
            Val::Obj(x, name, sp) => {
                let t = self.rename(decl, pren, x)?;
                let t = Tm::Obj(t, name.clone());
                self.rename_sp(decl, pren, t.into(), sp)
            },
            Val::Lam(x, i, closure) => {
                let t = self.rename(
                    decl,
                    &lift(pren),
                    &self.closure_apply(decl, closure, Val::vvar(pren.cod).into()),
                )?;
                Ok(Tm::Lam(x.clone(), *i, t).into())
            }
            Val::Pi(x, i, a, closure) => {
                let a = self.rename(decl, pren, a)?;
                let b = self.rename(
                    decl,
                    &lift(pren),
                    &self.closure_apply(decl, closure, Val::vvar(pren.cod).into()),
                )?;
                Ok(Tm::Pi(x.clone(), *i, a, b).into())
            }
            Val::U(x) => Ok(Tm::U(*x).into()),
            Val::LiteralType => Ok(Tm::LiteralType.into()),
            Val::LiteralIntro(x) => Ok(Tm::LiteralIntro(x.clone()).into()),
            Val::Nat(k) => {
                // Native Nat: no variables to rename; expand to the equivalent
                // chain (renaming is a no-op on closed nats).
                Ok(self.quote_nat(decl, pren.dom, *k))
            }
            Val::Sum(x, params, cases, is_trait) => {
                let new_params = Rc::new(params
                    .iter()
                    .map(|x| {
                        match (self.rename(decl, pren, &x.1), self.rename(decl, pren, &x.2)) {
                            (Ok(a), Ok(b)) => Ok((x.0.clone(), a, b, x.3)),
                            (Err(x), _) | (_, Err(x)) => Err(x),
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?);
                Ok(Tm::Sum(x.clone(), new_params, cases.clone(), *is_trait).into())
            }
            Val::SumCase {
                is_trait,
                typ,
                index,
                datas: params,
            } => {
                let typ = self.rename(decl, pren, typ)?;
                let params = Rc::new(params
                    .iter()
                    .map(|p| {
                        let z = self.rename(decl, pren, &p.1)?;
                        Ok((p.0.clone(), z, p.2))
                    })
                    .collect::<Result<Vec<_>, _>>()?);
                Ok(Tm::SumCase {
                    is_trait: *is_trait,
                    typ,
                    index: *index,
                    datas: params,
                }.into())
            }
            Val::Match(val, env, cases, pending) => {
                let val = self.rename(decl, pren, val)?;
                let declb = super::simpl_decl(decl);
                let cases = cases
                    .iter()
                    .map(|(pat, tm)| {
                        let (env, pren) = (0..pat.bind_count())
                            .fold((env.clone(), pren.clone()), |(env, pren), _| (
                                env.prepend(Val::vvar(pren.cod).into()),
                                lift(&pren),
                            ));
                        let body = self.rename(
                            decl,
                            &pren,
                            &self.eval(&declb, &env, tm),
                        )?;
                        Ok((pat.clone(), body))
                    })
                    .collect::<Result<_, _>>()?;
                Ok(Tm::Match(val, cases).into())
            }
            Val::Call(name, args, body) => {
                let args = args
                    .result_map(|(x, i)| Ok((self.rename(decl, pren, x)?, *i)))?;
                let renamed_body = self.rename(decl, pren, body)?;
                Ok(Tm::Call(name.clone(), args, renamed_body).into())
            },
            Val::VSub(val, _) => self.rename(decl, pren, val),
        }
    }
    fn lams_go(&self, l: Lvl, decl: &Decl, t: Rc<Tm>, a: &Rc<VTy>, l_prime: Lvl) -> Rc<Tm> {
        if l == l_prime {
            t
        } else {
            match self.force(decl, a).as_ref() {
                Val::Pi(span, icit, _, closure) if span.data == "_" => {
                    let var_name = SmolStr::new(format!("x{}", l_prime.0));
                    Tm::Lam(
                        empty_span(var_name),
                        *icit,
                        self.lams_go(
                            l,
                            decl,
                            t,
                            &self.closure_apply(decl, closure, Val::Rigid(l_prime, List::new()).into()),
                            l_prime + 1,
                        ),
                    ).into()
                }
                Val::Pi(span, icit, _, closure) => Tm::Lam(
                    span.clone(),
                    *icit,
                    self.lams_go(
                        l,
                        decl,
                        t,
                        &self.closure_apply(decl, closure, Val::Rigid(l_prime, List::new()).into()),
                        l_prime + 1,
                    ),
                ).into(),
                _ => unreachable!(),
            }
        }
    }
    pub fn lams(&self, l: Lvl, decl: &Decl, a: &Rc<VTy>, t: Rc<Tm>) -> Rc<Tm> {
        self.lams_go(l, decl, t, a, Lvl(0))
    }
    pub fn solve(&mut self, gamma: Lvl, decl: &Decl, m: MetaVar, sp: Spine, rhs: &Rc<Val>) -> Result<(), UnifyError> {
        /*println!(
            "{} {:?} {:?} {:?}\n  rhs: {:?}",
            "solve".red(),
            gamma,
            m,
            sp,
            rhs
        );*/
        let (pren, prune_non_linear) = match self.invert(gamma, decl, &sp) {
            Ok(x) => x,
            Err(UnifyError::Stuck) => {
                // Non-invertible spine: it contains unsolved metas (e.g. a
                // constructor's fresh implicit-argument metas instantiating a
                // field type of a parameterized struct). If the rhs is closed
                // w.r.t. the spine variables we can still solve: the solution
                // is a constant function over the meta's context.
                // (rename with an empty renaming succeeds iff the rhs does not
                // depend on any context variable or spine-scoped meta.)
                //
                // `occ: Some(m)`：与下方可逆路径（solve_with_pren）同款 occurs
                // check——旧实现 `occ: None` 不拒绝 rhs 里的**裸** `Flex(m)`，
                // 解出 `m := λ…m` 自环（此后每次 force 烧 fuel 降级并持续消耗
                // 共享 fuel 池，可能把后续无关 unify 打成假 can't unify）。
                // 带 occ 后 rename 命中 m 即 Err(Basic)，下方照旧降级 Stuck。
                let empty = PartialRenaming {
                    occ: Some(m),
                    dom: Lvl(0),
                    cod: gamma,
                    ren: Rc::new(FxHashMap::default()),
                };
                let renamed = match self.rename(decl, &empty, rhs) {
                    Ok(t) => t,
                    Err(_) => return Err(UnifyError::Stuck),
                };
                let mty = match self.meta[m.0 as usize] {
                    MetaEntry::Unsolved(ref a, _, _, _) => a.clone(),
                    // fuel 耗尽窗口（同 prune_meta 注）：按失败降级而不是
                    // panic（L07 修复 3 同款）
                    _ => {
                        self.note_unify_kind(UnifyKind::Undecided);
                        return Err(UnifyError::Basic);
                    }
                };
                // Clamp the number of lambdas to the meta type's leading Pi
                // chain (the meta's context length); the spine may carry extra
                // application args in ill-typed programs, and lams panics on
                // overshoot.
                let mut pi_len = 0u32;
                let mut cur = self.force(decl, &mty);
                while let Val::Pi(_, _, _, cod) = cur.as_ref() {
                    pi_len += 1;
                    cur = self.closure_apply(decl, cod, Val::Rigid(Lvl(pi_len), List::new()).into());
                }
                let dom = Lvl(sp.len().min(pi_len as usize) as u32);
                let solution = self.eval(decl, &List::new(), &self.lams(dom, decl, &mty, renamed));
                self.meta[m.0 as usize] = MetaEntry::Solved(solution, mty);
                return Ok(());
            }
            Err(e) => return Err(e),
        };
        self.solve_with_pren(decl, m, pren, prune_non_linear, rhs)
    }

    fn solve_with_pren(
        &mut self,
        decl: &Decl,
        m: MetaVar,
        pren: PartialRenaming,
        prune_non_linear: Option<Pruning>,
        rhs: &Rc<Val>,
    ) -> Result<(), UnifyError> {
        let mty = match self.meta[m.0 as usize] {
            MetaEntry::Unsolved(ref a, _, _, _) => a.clone(),
            // fuel 耗尽窗口（同 prune_meta 注）：已解 meta 被 force 当未解
            // 返回后走到求解臂，按合一失败降级而不是 panic（L07 修复 3 同款）
            _ => {
                // meta 已解（或 fuel 窗口）：求解降级失败，非矛盾。
                self.note_unify_kind(UnifyKind::Undecided);
                return Err(UnifyError::Basic);
            }
        };

        // if the spine was non-linear, we check that the non-linear arguments
        // can be pruned from the meta type (i.e. that the pruned solution will
        // be well-typed)
        if let Some(pr) = prune_non_linear {
            self.prune_ty(decl, &pr, &mty)?;
        }

        let rhs = self.rename(
            decl,
            &PartialRenaming {
                occ: Some(m),
                ..pren
            },
            rhs,
        )?;
        let mut solution = self.eval(decl, &List::new(), &self.lams(pren.dom, decl, &mty, rhs));
        self.meta[m.0 as usize] = MetaEntry::Solved(solution, mty);

        Ok(())
    }
    pub fn solve_multi_trait(&mut self, cxt: &Cxt, m: MetaVar, allow_flex_defaulting: bool) -> Result<(), UnifyError> {
        let _g = super::prof_enter(&super::FUNC_PROF.solve_trait.0, &super::FUNC_PROF.solve_trait.1);
        // 旧实现每次 `self.trait_metas.clone()` 整表快照——该表整个会话保持
        // prelude 规模（均值 3234 条、峰值 6585 条），而 solve 是 unify 的通用
        // 求解臂，每次 trait 求解都触发（twin 侧同点位 12c23b9 实测 5 万次/轮
        // ≈ 每轮数百 MB 分配+memcpy；本参考版系同型移植）。改 retain 单遍 +
        // 待解条目（`mv >= m` 是常量谓词，从逐条 visit 提前到收集期——逐条
        // 等价）收进 LIFO 池化所有权小缓冲：嵌套 solve 重入链各取各的缓冲，
        // 暖机后零分配。无语义状态、跨轮安全。
        // 幸存条目的 `mv < meta.len()` 由 retain 在入口保证，此后 meta 只增、
        // 或经嵌套求解截断——后者旧代码也是 visit 期 bounds 检查跳过，下面的
        // 循环原样保留该现读检查。
        let mut snap = TRAIT_METAS_SNAP_POOL.with(|p| p.borrow_mut().pop().unwrap_or_default());
        let r = (|| {
            snap.clear();
            let ml = self.meta.len();
            self.trait_metas.retain(|mv| {
                let keep = (mv.0 as usize) < ml;
                if keep && mv.0 >= m.0 {
                    snap.push(*mv);
                }
                keep
            });
            for mv in snap.iter() {
                let idx = mv.0 as usize;
                if idx >= self.meta.len() { continue; }
                let (x, meta_cxt) = match &self.meta[idx] {
                    MetaEntry::Unsolved(v, arc_cxt, _, _) => (v.clone(), arc_cxt.as_ref().clone()),
                    _ => continue,
                };
                let typ = self.solve_trait(&meta_cxt, &x, allow_flex_defaulting)
                    .map_err(UnifyError::Trait)?;
                if let Some((_, val)) = typ {
                    self.meta[idx] = MetaEntry::Solved(val, x);
                }
            }
            Ok(())
        })();
        TRAIT_METAS_SNAP_POOL.with(|p| p.borrow_mut().push(snap));
        r
    }
    pub fn solve_trait(&mut self, cxt: &Cxt, x: &Rc<Val>, allow_flex_defaulting: bool) -> Result<Option<(Rc<Tm>, Rc<Val>)>, String> {
        if let Val::Sum(name, params, _, true) = x.as_ref() {
            let out_param = if let Some(o) = self.trait_out_param.get(&name.data) {
                o.clone()
            } else {
                return Ok(None)
            };
            // Helper to re-collect forced non-out param values (used only by flex_defaulting)
            let collect_non_out = |this: &mut Self| -> Vec<Rc<Val>> {
                params
                    .iter()
                    .zip(&out_param)
                    .filter(|(_, x)| !**x)
                    .map(|x| x.0)
                    .map(|(_, val, _, _)| this.force(&cxt.decl, val))
                    .collect()
            };
            let mut non_out_params = collect_non_out(self);
            if allow_flex_defaulting && non_out_params.iter().any(|v| matches!(v.as_ref(), Val::Flex(..))) {
                let known: Vec<&Rc<Val>> = non_out_params.iter()
                    .filter(|v| !matches!(v.as_ref(), Val::Flex(..)))
                    .collect();
                if known.len() == 1 && non_out_params.len() > 1 {
                    let known_type = known[0].clone();
                    let mut ok = true;
                    for v in &non_out_params {
                        if matches!(v.as_ref(), Val::Flex(..)) {
                            if self.unify(cxt.lvl, cxt, v, &known_type, 100).is_err() {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok {
                        non_out_params = collect_non_out(self);
                        if non_out_params.iter().any(|v| matches!(v.as_ref(), Val::Flex(..))) {
                            return Ok(None);
                        }
                    } else {
                        return Ok(None);
                    }
                } else {
                    return Ok(None);
                }
            }
            // All params (including outParam) for instance matching
            let all_params: Vec<Rc<Val>> = params
                .iter()
                .map(|(_, val, _, _)| self.force(&cxt.decl, val))
                .collect();
            // --- Phase 1: find all matching instances (lightweight, no elaboration) ---
            // Uses head_index for O(1) filtering when the Self-type head is known.
            let matching_lvls: Vec<Span<SmolStr>> = {
                let instances = match self.trait_solver.class_instances.get(&name.data) {
                    Some(insts) => insts,
                    None => return Ok(None),
                };
                let filter = |inst: &Instance| -> Option<Span<SmolStr>> {
                    if inst.assertion.name != name.data { return None; }
                    if inst.assertion.arguments.len() != all_params.len() { return None; }
                    let mut subst = std::collections::HashMap::new();
                    let mut ok = true;
                    for (i, (g_arg, i_arg)) in all_params.iter().zip(&inst.assertion.arguments).enumerate() {
                        let is_out = out_param.get(i).copied().unwrap_or(false);
                        if is_out && matches!(g_arg.as_ref(), Val::Flex(..)) {
                            continue;
                        }
                        if !super::typeclass::Synth::val_match(g_arg, i_arg, &mut subst) {
                            ok = false;
                            break;
                        }
                    }
                    if ok { Some(inst.lvl.clone()) } else { None }
                };
                // If the first non-out param has a known head, narrow via index
                let self_head: Option<SmolStr> = (|| {
                    for (i, arg) in all_params.iter().enumerate() {
                        if !out_param.get(i).copied().unwrap_or(false) {
                            return super::typeclass::head_key(arg);
                        }
                    }
                    None
                })();
                match self_head {
                    Some(head) => {
                        // Consult both the concrete-head bucket and the wildcard
                        // bucket (instances with a generic Rigid Self). The latter
                        // match any concrete Self, e.g. `Into[Wrapper[A]] for A`
                        // should be tried for `Into[Wrapper[Nat]] for Nat`.
                        let mut idxs: Vec<usize> = Vec::new();
                        if let Some(indices) = self.trait_solver.head_index.get(&(name.data.clone(), head)) {
                            idxs.extend(indices.iter().copied());
                        }
                        if let Some(indices) = self.trait_solver.head_index.get(&(name.data.clone(), SmolStr::new(super::typeclass::GENERIC_SELF_HEAD))) {
                            idxs.extend(indices.iter().copied());
                        }
                        if idxs.is_empty() {
                            instances.iter().filter_map(filter).collect()
                        } else if idxs.iter().any(|&i| i >= instances.len()) {
                            // Stale head_index: re-declaring a trait name resets
                            // `class_instances[name]` (Synth::new_trait) but the
                            // `(trait, head)` buckets in `head_index` still hold
                            // indices from the previous incarnation.  Trusting
                            // them would index out of bounds (P0 finding:
                            // `tests/trait_system_tests.typort` panicked here).
                            // Fall back to the full scan — same candidate set as
                            // the no-index path, no panic, no behaviour change
                            // for non-stale trees.
                            instances.iter().filter_map(filter).collect()
                        } else {
                            idxs.iter().filter_map(|&i| filter(&instances[i])).collect()
                        }
                    },
                    None => instances.iter().filter_map(filter).collect(),
                }
            };
            let candidate_count = matching_lvls.len();
            if candidate_count == 0 {
                // Already deferring — let solve_multi_trait handle it later
                return Ok(None);
            }
            // If any non-out param is still Flex, defer resolution.
            // The Self type (or other non-out param) must be concrete to pick
            // the correct instance; otherwise val_match(Flex, pattern) always
            // succeeds and may pick the wrong instance.
            //
            // 例外（cong 死锁修复）：候选唯一且存在**具体非 out 参数作证据**
            //（唯一性由具体参数筛出，而非"实例池只剩一个"）时不推迟——
            // 唯一实例没有"选错"余地，Phase 2 的 unify 反而把 flex 非 out
            // 参数钉到实例参数上（Add[Self=?A, T=Nat, O=Nat] → ?A := Nat
            // 落地，卡死投影链随之重归约）。全 flex goal（唯一只因实例池
            // 稀缺，如 test9 的 Not/Xor）维持推迟——具证唯一与稀缺唯一
            // 不同质，稀缺唯一下未来解可能换掉整个形状。未来解若与具证
            // 唯一实例矛盾，说明 goal 本就无实例可配，两种时序同样报错。
            let mut has_flex_non_out = false;
            let mut has_concrete_non_out = false;
            for ((_, val, _, _), is_out) in params.iter().zip(&out_param) {
                if !*is_out {
                    if matches!(self.force(&cxt.decl, val).as_ref(), Val::Flex(..)) {
                        has_flex_non_out = true;
                    } else {
                        has_concrete_non_out = true;
                    }
                }
            }
            if has_flex_non_out && (candidate_count > 1 || !has_concrete_non_out) {
                return Ok(None);
            }
            // If there are multiple matches and output params are still Flex, defer.
            // When the output param is unresolved, eagerly resolving picks an arbitrary instance.
            // Defer to let context constrain the output param first.
            let has_flex_out = params.iter().zip(&out_param).any(|((_, val, _, _), is_out)| {
                *is_out && matches!(self.force(&cxt.decl, val).as_ref(), Val::Flex(..))
            });
            if has_flex_out && candidate_count > 1 {
                return Ok(None);
            }
            // --- Phase 2: elaborate the matching instance(s) ---
            let mut last_err = String::new();
            for lvl in &matching_lvls {
                let meta_before = self.meta.len();
                let result = (|| -> Result<(Rc<Tm>, Rc<Val>), String> {
                    let raw_var = Raw::Var(lvl.clone());
                    let inferred = self.infer_expr(cxt, raw_var);
                    let (tm, _) = self.insert(cxt, inferred, empty_span(()))
                        .map_err(|e| e.0.data)?;
                    let val = self.eval(&cxt.decl, &cxt.env, &tm);
                    if let Val::SumCase { typ, .. } = val.as_ref() {
                        self.unify_catch(cxt, typ, x, empty_span(()))
                            .map_err(|e| e.0.data)?;
                        // RE-EVAL after the unify: the first eval ran BEFORE the
                        // instance's implicit parameters (fresh metas) were
                        // solved, so the method closures captured the frozen
                        // unsolved-meta environment — a width parameter would
                        // stay a dangling Flex forever (typeclass instance Nat
                        // param bug, docs/l13-typeclass-instance-nat-param-bug.md).
                        // Re-evaluating with the now-solved metas makes the
                        // closures capture the unified values.
                        let val = self.eval(&cxt.decl, &cxt.env, &tm);
                        Ok((tm, val))
                    } else {
                        Ok((tm, val))
                    }
                })();
                match result {
                    Ok((tm, val)) => return Ok(Some((tm, val))),
                    Err(e) => {
                        self.meta.truncate(meta_before);
                        last_err = e;
                    }
                }
            }
            // All matching instances failed elaboration
            Err(format!(
                "solve trait failed: {}[{:?}]\n  last error: {}\n  instances:\n{}",
                name.data,
                all_params.iter().map(|v| format!("{:?}", v)).collect::<Vec<_>>().join(", "),
                last_err,
                matching_lvls.iter()
                    .map(|x| format!("{:?}", x.data))
                    .reduce(|a, b| a + "\n" + &b)
                    .unwrap_or_default(),
            ))?
        } else {
            Ok(None)
        }
    }
    fn unify_sp(
        &mut self,
        l: Lvl,
        cxt: &Cxt,
        sp: &Spine,
        sp_prime: &Spine,
        fuel: u32,
    ) -> Result<(), UnifyError> {
        match (sp, sp_prime) {
            (List { head: None, .. }, List { head: None, .. }) => Ok(()), // Both spines are empty
            (a, b) if a.head().is_some() && b.head().is_some() => {
                self.unify_sp(l, cxt, &a.tail(), &b.tail(), fuel)?; // Recursively unify the rest of the spines
                self.unify(
                    l,
                    cxt,
                    &a.head().unwrap().0,
                    &b.head().unwrap().0,
                    fuel,
                ) // Unify the current values
            }
            _ => {
                // spine 长度不齐：判不出相等，但不是结构矛盾。
                self.note_unify_kind(UnifyKind::Undecided);
                Err(UnifyError::Basic)
            } // Rigid mismatch error
        }
    }

    fn flex_flex(
        &mut self,
        gamma: Lvl,
        cxt: &Cxt,
        m: MetaVar,
        sp: Spine,
        m_prime: MetaVar,
        sp_prime: Spine,
    ) -> Result<(), UnifyError> {
        let mut go = |this: &mut Self,
                      m: MetaVar,
                      sp: Spine,
                      m_prime: MetaVar,
                      sp_prime: Spine|
         -> Result<(), UnifyError> {
            match this.invert(gamma, &cxt.decl, &sp) {
                Err(_) => {
                    this.solve(gamma, &cxt.decl, m_prime, sp_prime, &Val::Flex(m, sp).into())?;
                    this.solve_multi_trait(cxt, m_prime, false)
                },
                Ok((pren, p1)) => this.solve_with_pren(
                    &cxt.decl,
                    m,
                    pren,
                    p1,
                    &Val::Flex(m_prime, sp_prime).into(),
                ),
            }
        };

        // 先试一方，失败再试另一方：只按 spine 长度选一个方向，会在“长 spine
        // 含非 rigid 项（变量槽被精化成构造子值）”时漏掉可行方向（L12 review
        // R9 同款；test5 的内层 match 场景）。第一次尝试可能已 solve 部分 meta
        // 才失败，反向尝试前恢复 meta 快照；`unify_kind` 是 Infer 上的 Cell、
        // **不在**快照内，首次尝试的失败分档（Undecided/Fuel）会单调残留，把
        // 真 Absurd 报成“无法判定”，故一并恢复到尝试前水位。
        let snap = self.meta.clone();
        let kind_before = self.unify_kind();
        let (m1, sp1, m2, sp2) = if sp.len() < sp_prime.len() {
            (m_prime, sp_prime, m, sp)
        } else {
            (m, sp, m_prime, sp_prime)
        };
        match go(self, m1, sp1.clone(), m2, sp2.clone()) {
            Ok(()) => Ok(()),
            Err(_) => {
                self.meta = snap;
                self.unify_kind.set(kind_before);
                go(self, m2, sp2, m1, sp1)
            }
        }
    }

    fn intersect_go(&mut self, decl: &Decl, sp: Spine, sp_prime: Spine) -> Option<List<Option<Icit>>> {
        match (sp, sp_prime) {
            (List { head: None, .. }, List { head: None, .. }) => Some(List::new()),
            (a, b) if a.head().is_some() && b.head().is_some() => {
                match (
                    self.force(decl, &a.head().unwrap().0).as_ref(),
                    self.force(decl, &b.head().unwrap().0).as_ref(),
                ) {
                    (
                        Val::Rigid(x, List { head: None, .. }),
                        Val::Rigid(x_prime, List { head: None, .. }),
                    ) => self.intersect_go(decl, a.tail(), b.tail()).map(|l| {
                        l.prepend(if x == x_prime {
                            Some(a.head().unwrap().1)
                        } else {
                            None
                        })
                    }),
                    _ => None,
                }
            }
            // 长度失配（一侧空、另一侧非空）：与 L05–L12 及快版
            // `intersect_bump`（`n1 != n2` 返回 false）一致，回落 `unify_sp`
            // 判失败，不再 `unreachable!()` panic。
            _ => None,
        }
    }
    fn intersect(
        &mut self,
        l: Lvl,
        cxt: &Cxt,
        m: MetaVar,
        sp: Spine,
        sp_prime: Spine,
    ) -> Result<(), UnifyError> {
        match self.intersect_go(&cxt.decl, sp.clone(), sp_prime.clone()) {
            None => self.unify_sp(l, cxt, &sp, &sp_prime, 100),
            Some(pr) if pr.iter().any(|x| x.is_none()) => {
                self.prune_meta(&cxt.decl, pr, m)?;
                Ok(())
            }
            Some(_) => Ok(()),
        }
    }
    /// Solve the (unsolved) meta `m` with spine `sp` against `other`, the
    /// non-Flex side of the unification `t = u`.  Shared by the generic Flex
    /// arms and the stuck-prim `Val::Decl` arms below — the latter must
    /// intercept before their re-eval path because a None-returning prim
    /// never unfolds, so the Flex arms would otherwise only be reached after
    /// burning all the fuel.
    /// 宽松臂的实现体（2026-11-28 R36，从 L12 `unification.rs:968` 移植）：
    /// 未登记名放行，已登记名按登记类型把关。
    ///
    /// P8 收窄口径原样保留：`string_to_global_type` 对未知名返回的是以其名字的**裸**卡住
    /// `Decl(name, [])`（动态类型的逃逸舱口）；带实参的未知名卡住头只是「某个未知函数被
    /// 应用」，不是动态类型，与 String 判不出来（Undecided），不得静默放行。
    fn loose_string(&mut self, cxt: &Cxt, n: &SmolStr, sp_is_empty: bool) -> Result<(), UnifyError> {
        match cxt.decl.get(n.as_str()) {
            Some(e) => {
                let ty = e.4.clone(); // DeclEntry 是元组：vty 在第 5 槽
                self.unify(Lvl(0), cxt, &Val::LiteralType.into(), &ty, u32::MAX)
            }
            None if sp_is_empty => Ok(()),
            None => {
                self.note_unify_kind(UnifyKind::Undecided);
                Err(UnifyError::Basic)
            }
        }
    }

    fn solve_flex_side(
        &mut self,
        l: Lvl,
        cxt: &Cxt,
        t: &Rc<Val>,
        u: &Rc<Val>,
        m: MetaVar,
        sp: Spine,
        other: &Rc<Val>,
    ) -> Result<(), UnifyError> {
        match self.solve(l, &cxt.decl, m, sp, other) {
            Ok(()) => Ok(()),
            Err(UnifyError::Stuck) => {
                self.meta_contrains.push((t.clone(), u.clone()));
                Ok(())
            },
            Err(e) => Err(e),
        }?;
        self.solve_multi_trait(cxt, m, false)
    }

    pub fn unify(&mut self, l: Lvl, cxt: &Cxt, t: &Rc<Val>, u: &Rc<Val>, fuel: u32) -> Result<(), UnifyError> {
        let _g = super::prof_enter(&super::FUNC_PROF.unify.0, &super::FUNC_PROF.unify.1);
        // 递归深度防护（L08 前向传播，与 `fuel` 参数互补）：fuel 耗尽按
        // 不可合一失败
        if !self.burn_fuel() {
            // 共享 fuel 池耗尽：判定不可信（最保守档）。
            self.note_unify_kind(UnifyKind::Fuel);
            return Err(UnifyError::Basic);
        }
        //println!("unify: {t:?} {u:?}");
        let t = self.force(&cxt.decl, t);
        let u = self.force(&cxt.decl, u);
        /*println!(
            "uni {}\n == {}",
            pretty_tm(0, cxt.names(), &self.quote(&cxt.decl, l, &t)),
            pretty_tm(0, cxt.names(), &self.quote(&cxt.decl, l, &u)),
        );*/

        // Fast path: two calls of the same function whose argument spines unify
        // are equal (the inlined body is a pure function of name + args).
        // If the spine unification fails midway it may have SOLVED some metas;
        // roll those back so the body comparison below starts from a clean state.
        match (t.as_ref(), u.as_ref()) {
            (Val::Call(a, al, _), Val::Call(b, bl, _)) if a == b => {
                if !spines_contain_flex(al, bl) {
                    // Neither spine contains an unsolved meta anywhere: unify_sp
                    // can only compare ground values, so it cannot mutate the
                    // solver state (no Flex solving, no Stuck constraints).
                    // Skip the O(meta_len) snapshot entirely — this is the
                    // common case for theorem-proving workloads, where the
                    // same inlined helper call is compared with concrete args.
                    if self.unify_sp(l, cxt, al, bl, fuel).is_ok() {
                        return Ok(());
                    }
                    // Failure without side effects: fall through to the body
                    // comparison below (no restore needed).
                } else {
                    let meta_snapshot = self.meta.clone();
                    let trait_metas_snapshot = self.trait_metas.clone();
                    let mc_snapshot = self.meta_contrains.clone();
                    if self.unify_sp(l, cxt, al, bl, fuel).is_ok() {
                        return Ok(())
                    }
                    self.meta = meta_snapshot;
                    self.trait_metas = trait_metas_snapshot;
                    self.meta_contrains = mc_snapshot;
                }
            }
            _ => {}
        }

        match (t.as_ref(), u.as_ref()) {
            (Val::Call(_, _, t_body), Val::Call(_, _, u_body)) => self.unify(l, cxt, &t_body, &u_body, fuel),
            (Val::Call(_, _, t_body), _) => self.unify(l, cxt, t_body, &u, fuel),
            (_, Val::Call(_, _, u_body)) => self.unify(l, cxt, &t, u_body, fuel),
            (Val::U(x), Val::U(y)) if x == y => Ok(()),
            (Val::Pi(x, i, a, b), Val::Pi(_, i_prime, a_prime, b_prime)) if i == i_prime => {
                self.unify(l, cxt, a, a_prime, fuel)?;
                self.unify(
                    l + 1,
                    // quote 用**当前层级 l**而不是 cxt.lvl：Lam 的 η 递归臂
                    // `l+1` 不推进 cxt（binder 类型在值层不可得），`l == cxt.lvl`
                    // 的不变式在那里就会破——用 cxt.lvl quote 会把 `Rigid(l)`
                    // 打越界（lvl2ix assert）。cxt 只服务显示名字表，名字对不上
                    // 时 go_ix 有 `@i` 兜底。（L07-L09 评审修复同族回移。）
                    &cxt.bind(x.clone(), self.quote(&cxt.decl, l, a), a.clone()),
                    &self.closure_apply(&cxt.decl, b, Val::vvar(l).into()),
                    &self.closure_apply(&cxt.decl, b_prime, Val::vvar(l).into()),
                    fuel,
                )
            }
            (Val::Rigid(x, sp), Val::Rigid(x_prime, sp_prime)) if x == x_prime => {
                self.unify_sp(l, cxt, sp, sp_prime, fuel)
            }
            (Val::Decl(x, sp), Val::Decl(x_prime, sp_prime)) if x == x_prime => {
                self.unify_sp(l, cxt, sp, sp_prime, fuel)
            }
            // **宽松臂必须排在 `(Val::Decl(..), _)` 的通配之前**（2026-11-28 R37 修）：
            // 那条通配把任何 Decl 当「卡住 prim 叶子」，走到它就没有机会再判
            // 「String ↔ 卡住 Decl」。R36 的移植当初放在 LiteralType 臂旁边 ⇒ **永远不可达**
            // （探针实测零命中）。
            //
            // L12 的 P8 收窄纪律原样：
            //   - 名字**未登记** + spine 为空 ⇒ 放行（动态类型的逃逸舱口）；
            //   - 名字**已登记** ⇒ 按登记类型递归合一（U 型返回的 builtin 不能冒充 String）；
            //   - 名字未登记但**带实参** ⇒ 判不出（Undecided），不得静默放行。
            (Val::LiteralType, Val::Decl(x, sp)) | (Val::Decl(x, sp), Val::LiteralType) => {
                self.loose_string(cxt, &x.data, sp.is_empty())
            }
            (Val::Decl(..), _) => {
                // A stuck prim application is a leaf: if the other side is a
                // Flex, solve it against this value directly (re-evaluating a
                // None-returning prim only rebuilds the same stuck Decl and
                // would spin to fuel exhaustion).
                if let Val::Flex(m, sp) = u.as_ref() {
                    return self.solve_flex_side(l, cxt, &t, &u, *m, sp.clone(), &t);
                }
                // Prim-backed applications never unfold on re-eval (see
                // `is_prim_application`): treat as an opaque leaf instead of
                // quote→eval-ing down to fuel 0.
                if is_prim_application(&cxt.decl, t.as_ref()) {
                    // 卡住 prim 应用是叶子：异名（非同一函数）不是构造子矛盾，
                    // 但也证不了相等（对齐 L12 Prim/Prim 异名 ⇒ Undecided）。
                    self.note_unify_kind(UnifyKind::Undecided);
                    return Err(UnifyError::Basic);
                }
                if fuel == 0 {
                    // 单次合一的展开燃料耗尽：判定不可信（预算问题）。
                    self.note_unify_kind(UnifyKind::Fuel);
                    Err(UnifyError::Basic)
                } else {
                    let t2 = self.eval(&cxt.decl, &cxt.env, &self.quote(&cxt.decl, l, &t));
                    self.unify(l, cxt, &t2, &u, fuel - 1)
                }
            }
            (_, Val::Decl(..)) => {
                // Symmetric to the arm above: stuck prim application as a
                // leaf, solve a Flex on the other side directly.
                if let Val::Flex(m, sp) = t.as_ref() {
                    return self.solve_flex_side(l, cxt, &u, &t, *m, sp.clone(), &u);
                }
                if is_prim_application(&cxt.decl, u.as_ref()) {
                    self.note_unify_kind(UnifyKind::Undecided);
                    return Err(UnifyError::Basic);
                }
                if fuel == 0 {
                    // 单次合一的展开燃料耗尽：判定不可信（预算问题）。
                    self.note_unify_kind(UnifyKind::Fuel);
                    Err(UnifyError::Basic)
                } else {
                    let u2 = self.eval(&cxt.decl, &cxt.env, &self.quote(&cxt.decl, l, &u));
                    self.unify(l, cxt, &t, &u2, fuel - 1)
                }
            }
            (Val::Flex(m, sp), Val::Flex(m_prime, sp_prime)) if m == m_prime => {
                self.intersect(l, cxt, *m, sp.clone(), sp_prime.clone())
            }
            (Val::Flex(m, sp), Val::Flex(m_prime, sp_prime)) => {
                self.flex_flex(l, cxt, *m, sp.clone(), *m_prime, sp_prime.clone())
            }
            (Val::Lam(_, _, t), Val::Lam(_, _, t_prime)) => self.unify(
                l + 1,
                cxt,
                &self.closure_apply(&cxt.decl, t, Val::vvar(l).into()),
                &self.closure_apply(&cxt.decl, t_prime, Val::vvar(l).into()),
                fuel,
            ),
            // Eta-expansion of the non-lambda side requires it to be a
            // function-like value; otherwise `v_app` would panic on e.g. a Sum.
            (_, Val::Lam(_, i, t_prime)) if is_appliable(t.as_ref()) => self.unify(
                l + 1,
                cxt,
                &self.v_app(&cxt.decl, &t, Val::vvar(l).into(), *i),
                &self.closure_apply(&cxt.decl, t_prime, Val::vvar(l).into()),
                fuel,
            ),
            (Val::Lam(_, i, t), _) if is_appliable(u.as_ref()) => self.unify(
                l + 1,
                cxt,
                &self.closure_apply(&cxt.decl, t, Val::vvar(l).into()),
                &self.v_app(&cxt.decl, &u, Val::vvar(l).into(), *i),
                fuel,
            ),
            (Val::Flex(m, sp), _) => {
                self.solve_flex_side(l, cxt, &t, &u, *m, sp.clone(), &u)
            },
            (_, Val::Flex(m, sp)) => {
                self.solve_flex_side(l, cxt, &t, &u, *m, sp.clone(), &t)
            },
            (Val::LiteralType, Val::LiteralType) => Ok(()),
            // **宽松臂（2026-11-28 R36，从 L12 `unification.rs:1170-1173` 移植）**：
            // `String` 与**卡住内建 / 卡住 Decl** 的合一。
            //
            // 为什么需要它：`get_global "k"` 的类型是 `string_to_global_type "k"`——当 `k`
            // 未登记时它归约成**卡住的 Decl(name)**，L13 原先不与 `String` 合一，于是
            // `def v : String = get_global "k"` 一律报 `can't unify`（known-diff #17，
            // 真实语料实证见 `tests/l13_inherited_from_l12_e.rs::test_demo`）。
            //
            // L12 的纪律原样保留（P8 收窄）：
            //   - 名字**未登记** + spine 为空 ⇒ 放行（动态类型的逃逸舱口）；
            //   - 名字**已登记** ⇒ 按登记类型递归合一（U 型返回的 builtin 不能冒充 String）；
            //   - 名字未登记但**带实参** ⇒ 判不出（Undecided），不得静默放行。

            (Val::LiteralIntro(a), Val::LiteralIntro(b)) if a.data == b.data => Ok(()),
            (Val::Sum(a, params_a, _, _), Val::Sum(b, params_b, _, _)) if a.data == b.data => {
                // params_a.len() always equal to params_b.len()?
                for (a, b) in params_a.iter().zip(params_b.iter()) {
                    self.unify(l, cxt, &a.1, &b.1, fuel)?;
                }
                Ok(())
            }
            (
                Val::SumCase { is_trait: _, typ: a, index: ca, datas: params_a },
                Val::SumCase { is_trait: _, typ: b, index: cb, datas: params_b },
            ) if ca == cb => {
                // params_a.len() always equal to params_b.len()?
                self.unify(l, cxt, a, b, 100)?;
                for (a, b) in params_a.iter().zip(params_b.iter()) {
                    self.unify(l, cxt, &a.1, &b.1, 100)?;
                }
                Ok(())
            }
            (Val::Nat(k), Val::Nat(j)) if k == j => Ok(()),
            // Native Nat vs a (possibly stuck) unary chain: definitionally
            // equal exactly when `k` equals the chain's length.  Only the
            // `Nat` sum type matches; other succ-like types fail.
            (Val::Nat(k), Val::SumCase { typ, index, datas, .. }) => {
                if is_nat_sum(&self.force(&cxt.decl, typ)) {
                    unify_nat_chain(self, l, cxt, *k, *index, datas, fuel)
                } else {
                    Err(UnifyError::Basic)
                }
            }
            (Val::SumCase { typ, index, datas, .. }, Val::Nat(k)) => {
                if is_nat_sum(&self.force(&cxt.decl, typ)) {
                    unify_nat_chain(self, l, cxt, *k, *index, datas, fuel)
                } else {
                    Err(UnifyError::Basic)
                }
            }
            (Val::Match(s1, env1, cases1, p1), Val::Match(s2, env2, cases2, p2)) => {
                // **结构快路径**（2026-11-24 回灌，L07/L12 同款）：scrutinee、捕获
                // env、模式与分支体全部结构相同 ⇒ 两个 match 值在所有实例化下行为
                // 一致，直接判等。
                //
                // 为什么必须有它：下面逐分支重求值会把递归函数的分支体再展开一层
                // 卡住 match，fresh rigid 层级随深度递增**永不收敛**——同一 decl 值
                // 在合一两侧各展开一份时正是这种自比较。缺这条快路径时，唯一兜底
                // 是下面 64 次的 `MATCH_CMP_BUDGET`：L07 能证的等式，L13 只能报
                // "判不出"（docs/compare-l07-l13-shared/FINAL.md §4 #2）。
                //
                // 判据与 L07 一致：先试结构相等，只有在**快路径失效、真要走逐分支
                // 重求值**时才计入次数预算（见下方 `burn_match_cmp_budget`）。
                // **pending 也必须比**（R28 补回 L12 口径）：两个卡住 match 的
                // scrutinee 可能**本身**是另一个卡住 match，其待应用实参不同 ⇒
                // 闭实例化结果不同。只比 s/env/cases 会让 `refl` 证明
                // `f 1 = zero` 与 `g 1 = succ zero` 相等
                // （L12 的守门测试 `test_struct_eq_compares_match_pending_values`）。
                if super::struct_eq::val_eq(s1, s2)
                    && super::struct_eq::env_eq(env1, env2)
                    && cases1.len() == cases2.len()
                    && cases1
                        .iter()
                        .zip(cases2.iter())
                        .all(|((p1, b1), (p2, b2))| p1 == p2 && super::struct_eq::tm_eq(b1, b2))
                    && p1.len() == p2.len()
                    && p1.iter().zip(p2.iter()).all(|((u1, i1), (u2, i2))| {
                        i1 == i2 && super::struct_eq::val_eq(u1, u2)
                    })
                {
                    return Ok(());
                }
                // 卡住 match 自比较的次数预算（对齐 L12 `MATCH_CMP_BUDGET`）：
                // 递归 def 的分支体每层展开新的卡住 match，层级递增、永不结构
                // 收敛；原实现只能靠共享 fuel 池兜底（深/宽负载下是长尾）。
                // 快路径**先试**，只有它失效的慢路径才计数（L07 2026-11-08 口径）。
                if !self.burn_match_cmp_budget() {
                    // L13 偏差（相对 L12 记 Undecided）：预算耗尽必须与"语义上
                    // 判不出"分档——覆盖探测只对预算档做"按可达处理"的保守
                    // 兜底，语义档保持产品既有判定（见 pattern_match.rs）。
                    self.note_unify_kind(UnifyKind::Fuel);
                    return Err(UnifyError::Basic);
                }
                self.unify(l, cxt, s1, s2, fuel)?;

                // **pending 也必须比**（R28）：长度、icit 与逐项值。
                if p1.len() != p2.len() {
                    return Err(UnifyError::Basic);
                }
                for ((u1, i1), (u2, i2)) in p1.iter().zip(p2.iter()) {
                    if i1 != i2 {
                        return Err(UnifyError::Basic);
                    }
                    self.unify(l, cxt, u1, u2, fuel)?;
                }

                if cases1.len() != cases2.len() {
                    return Err(UnifyError::Basic);
                }

                let declb = super::simpl_decl(&cxt.decl);

                for ((p1, clos1), (p2, clos2)) in cases1.iter().zip(cases2.iter()) {
                    if p1 != p2 {
                        return Err(UnifyError::Basic);
                    }

                    let count = p1.bind_count();

                    let env1 = (0..count).fold(env1.clone(), |env, idx| {
                        env.prepend(Val::vvar(l + idx).into())
                    });

                    let env2 = (0..count).fold(env2.clone(), |env, idx| {
                        env.prepend(Val::vvar(l + idx).into())
                    });

                    let body1_val = self.eval(&declb, &env1, clos1);
                    let body2_val = self.eval(&declb, &env2, clos2);

                    self.unify(l + count, &p1.bind_cxt(cxt), &body1_val, &body2_val, fuel)?;
                }

                Ok(())
            }
            (Val::Match(s, env_m, cases, _p), _) | (_, Val::Match(s, env_m, cases, _p)) => {
                let other_val = if matches!(t.as_ref(), Val::Match(..)) {
                    &u
                } else {
                    &t
                };
                let s_forced = self.force(&cxt.decl, s);
                if matches!(s_forced.as_ref(), Val::SumCase { .. } | Val::Nat(_)) {
                    if let Some((tm, eval_env)) = Compiler::eval_aux(self, &s_forced, &cxt.decl, env_m, cases) {
                        let reduced = self.eval(&cxt.decl, &eval_env, &tm);
                        if fuel > 0 {
                            return self.unify(l, cxt, &reduced, other_val, fuel - 1);
                        }
                    }
                }
                match (s_forced.as_ref(), other_val.as_ref()) {
                    (Val::Rigid(x, sp), Val::Rigid(y, sp2))
                        if x == y && sp.is_empty() && sp2.is_empty() =>
                    {
                        // A stuck match on a rigid variable is only equal to that
                        // variable when it is a genuine eta-expansion: every branch
                        // is a bare-variable pattern (Any/Bind) whose body is the
                        // bound scrutinee itself (`Var(Ix(0))`).  Accepting it
                        // unconditionally is unsound — it would let one prove
                        // `Eq (f x) x` for an arbitrary non-identity `f`.
                        let is_eta = !cases.is_empty()
                            && cases.iter().all(|(pat, body)| {
                                let binds_scrutinee = matches!(
                                    pat,
                                    PatternDetail::Any(..) | PatternDetail::Bind(_)
                                );
                                binds_scrutinee && matches!(body.as_ref(), Tm::Var(Ix(0)))
                            });
                        if is_eta {
                            Ok(())
                        } else {
                            // 非 eta 形态：判不出相等，但不是矛盾。
                            self.note_unify_kind(UnifyKind::Undecided);
                            Err(UnifyError::Basic)
                        }
                    }
                    _ => {
                        self.note_unify_kind(UnifyKind::Undecided);
                        Err(UnifyError::Basic)
                    }
                }
            }
            (Val::Obj(a1, b1, sp1), Val::Obj(a2, b2, sp2)) if b1.data == b2.data => {
                self.unify(l, cxt, a1, a2, fuel)?;
                self.unify_sp(l, cxt, sp1, sp2, fuel)
            }
            _ => self.unify_no_arm(&t, &u),
        }
    }

    /// 合一**到底**（没有任何臂命中）时的原因分档。
    ///
    /// 两侧都是**规范值/规范类型头**（构造子值 / 字面量 / 和类型头 / Π / λ / U /
    /// 原生 Nat）且形态不同 ⇒ 确定不等（Absurd，分支确不可达）；同形态组合早已
    /// 被前面的臂处理，走到这里只剩不同构造子 / 异名 / 不同字面量等**确定**冲突。
    /// 其余（中性头 vs 别的东西、卡住 match vs 非 eta、混合形态）⇒ 判不出来
    /// （Undecided，对齐 dpm `conv` false ⇒ `UIDK`）。
    fn unify_no_arm(&self, t: &Rc<Val>, u: &Rc<Val>) -> Result<(), UnifyError> {
        let definite = Self::is_canonical_head(t) && Self::is_canonical_head(u);
        if !definite {
            self.note_unify_kind(UnifyKind::Undecided);
        }
        Err(UnifyError::Basic)
    }

    /// 规范值 / 规范类型头：两个这样的值形态不同即确定不等（不是"判不出来"）。
    fn is_canonical_head(v: &Val) -> bool {
        matches!(
            v,
            Val::Sum(..)
                | Val::SumCase { .. }
                | Val::LiteralType
                | Val::LiteralIntro(_)
                | Val::U(_)
                | Val::Pi(..)
                | Val::Lam(..)
                | Val::Nat(_)
        )
    }
}
