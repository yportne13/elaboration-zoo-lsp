//! Unification。骨架 = elaboration-zoo 07 的 meta 求解器（invert / prune /
//! rename / solve / intersect），在此基础上：
//! - 全局引用 `Val::Decl` 作为中性头参与（与 Rigid 同型处理）；
//! - **模式特化与常规转换共用本合一器**：可解性经 `SpecSolve` 参数显式
//!   穿参——`spec` 非空（模式走查 / 覆盖探测）时 bare rigid 可解，解记入
//!   `spec.acc`（显式替换，dpm-nbe 的 `insertSub`/`subst s2 s1`），由
//!   force 在读点惰性展开；`spec = None`（分支体检查等常规转换）时不得
//!   解假设。每次递归入口把方程两侧置于**当前 acc 之下**再解释——
//!   dpm-nbe `subst ɑ vs`（剩余方程置于解之下）的惰性等价物；
//! - Sum / SumCase 按参数逐槽合一（索引等式在此生效）；
//! - 卡住的 `Val::Match`：`Match vs Match` 先比 scrutinee、再逐分支在 fresh
//!   变量槽下比体；`Match vs 其它` 只接受严格 eta（每个分支都是通配且
//!   分支体就是 scrutinee 本身）——能归约的 match 在入口 `force` 时已
//!   消掉，防止把任意 `f x` 证成 `x`；
//! - `rename` 对 Match 的分支体做"fresh rigid 槽 + 简化 decl 表求值再
//!   rename"。槽位布局在新架构下永不漂移（精化不改写槽、不剪枝已解
//!   变量），rename 产物的 λ 深度与使用现场天然一致。

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use smol_str::SmolStr;

use crate::{list::List, parser_lib::Span};

use super::{
    pretty::pretty_tm,
    v_applicable, wrap_sub, val_mentions_lvl, Infer, Lvl, MetaEntry, MetaVar, OccursOutcome,
    PatternDetail, Spine, Subst, Tm, UnifyError, Val, VTy,
    cxt::{Cxt, CxtScope, Decls},
    lvl2ix,
    parser::syntax::{Icit, Raw},
    syntax::Pruning,
    typeclass::{Assertion, SynthFailure, SynthOutcome},
    Ix,
};

/// 特化合一的进行时状态（dpm-nbe `unifyS` 的 Γ-shrinking + ɑ-accumulation
/// 的 Rust 形态）。`solvable` = 本子句可解的 rigid 层级（模式槽 + 外层
/// bind 槽基线）；`acc` = 已解出的替换——编译器的 σ 作种子，方程途中
/// 叠加，调用方在方程结束后取走 `acc` 作为新 σ（臂边界回滚 = 恢复快照
/// 指针）。
pub(crate) struct SpecSolve<'a> {
    pub(crate) solvable: &'a [Lvl],
    pub(crate) acc: Rc<Subst>,
}

/// η 展开的可应用性守卫的实现体已上移到 mod.rs（`super::v_applicable`，
/// frcs 的 Rigid 读点共用同一守卫）。

#[derive(Debug, Clone)]
pub(crate) struct PartialRenaming {
    pub(crate) occ: Option<MetaVar>,
    pub(crate) dom: Lvl,               // Γ 的大小
    pub(crate) cod: Lvl,               // Δ 的大小
    pub(crate) ren: HashMap<u32, Lvl>, // Δ 变量 → Γ 变量
}

/// lift / skip 的性能口径（性能评审 P1-1）：旧版每 binder 克隆整张
/// `ren` HashMap（O(n·k) 哈希 + n 次分配，rename 单分支 O(bind²)）。现为
/// **原位插入 + 按值转移**：
/// - `lift_in_place` 在独占表上追加一个绑定器槽，O(1)；
/// - `lift` / `skip` 按值消费——调用方持有独占表（线性递归 / 每臂私有
///   副本）时零克隆；
/// - `rename_arm` 的 Lam/Pi 臂只有**借用**（兄弟子树复用同一 renaming），
///   用"原位插入 + 递归后回滚"（[`Self::unlift`]）达成同款零克隆——回滚
///   保证兄弟子树看到的表与克隆版 lift 的临时副本逐位一致。
fn lift_in_place(pr: &mut PartialRenaming) {
    pr.ren.insert(pr.cod.0, pr.dom);
    pr.dom = pr.dom + 1;
    pr.cod = pr.cod + 1;
}

fn lift(mut pr: PartialRenaming) -> PartialRenaming {
    lift_in_place(&mut pr);
    pr
}

fn skip(mut pr: PartialRenaming) -> PartialRenaming {
    pr.cod = pr.cod + 1;
    pr
}

/// lift 原位插入的回滚：恢复槽位旧值（无旧值则移除）——调用点保证插入/
/// 回滚配对，兄弟子树看到的表与克隆版 lift 语义逐位一致。
fn unlift(pr: &mut PartialRenaming, key: u32, prev: Option<Lvl>) {
    match prev {
        Some(v) => {
            pr.ren.insert(key, v);
        }
        None => {
            pr.ren.remove(&key);
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum SpinePruneStatus {
    OKRenaming,
    OKNonRenaming,
    NeedsPruning,
}

impl Infer {
    fn invert_go(
        &self,
        decl: &Decls,
        sp: Spine,
    ) -> Result<(Lvl, HashMap<u32, Lvl>, HashSet<u32>, List<(Lvl, Icit)>), UnifyError> {
        match sp {
            List { head: None, .. } => Ok((Lvl(0), HashMap::new(), HashSet::new(), List::new())),
            a => {
                let (dom, mut ren, mut nlvars, fsp) = self.invert_go(decl, a.tail())?;
                match self.force_arg(decl, a.head().unwrap().0.clone()) {
                    Val::Rigid(x, List { head: None, .. }) => {
                        if ren.contains_key(&x.0) || nlvars.contains(&x.0) {
                            ren.remove(&x.0);
                            nlvars.insert(x.0);
                            Ok((dom + 1, ren, nlvars, fsp.prepend((x, a.head().unwrap().1))))
                        } else {
                            ren.insert(x.0, dom);
                            Ok((dom + 1, ren, nlvars, fsp.prepend((x, a.head().unwrap().1))))
                        }
                    }
                    _ => {
                        // 不可逆的 spine 项（不是裸 rigid）：**按剪枝处理**而不是直接失败
                        // （2026-12-09，旧 L13a 修法回移植）。模式分支里创建的 meta 脊柱
                        // 常含构造子值（`Val::SumCase`：`Opt::some(m)` 之类）——该 meta 仍可能
                        // 被解成**不依赖**该槽的值（例如类型 `Nat`）。这里把它当 sentinel 记入
                        // `nlvars`：`invert` 生成的 Pruning 在该位取 None，语义与「非线性（重复）
                        // rigid」同路；解若真的依赖该槽，`rename` 仍会失败 ⇒ 不会把判不出来的
                        // 当成相等。
                        //
                        // hdl-check 的 `ruleConnDir` 正是撞在这里：`let pe = match mnm { … };`
                        // 的 fresh meta 脊柱里带构造子值，旧实现直接 Undecided ⇒
                        // `can not unify Option[?…] == Option[PortEntry]`。
                        const SENTINEL: u32 = u32::MAX;
                        nlvars.insert(SENTINEL);
                        Ok((
                            dom + 1,
                            ren,
                            nlvars,
                            fsp.prepend((Lvl(SENTINEL), a.head().unwrap().1)),
                        ))
                    }
                }
            }
        }
    }

    pub(crate) fn invert(
        &self,
        decl: &Decls,
        gamma: Lvl,
        sp: Spine,
    ) -> Result<(PartialRenaming, Option<Pruning>), UnifyError> {
        let (dom, ren, nlvars, fsp) = self.invert_go(decl, sp)?;
        Ok((
            PartialRenaming {
                occ: None,
                dom,
                cod: gamma,
                ren,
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
        decl: &Decls,
        rev: &[Option<Icit>],
        // 按值持有：本递归是线性的（每层 lift/skip 后旧表不再使用），
        // lift/skip 原位插入零克隆（P1-1）。
        mut pren: PartialRenaming,
        a: Val,
    ) -> Result<Tm, UnifyError> {
        // 掩码按"外→内"配对 Π 层：`rev` 头 = 最外层槽位（`prune_ty` 已把
        // Pruning 反转——List 头是最内层）。旧实现直接按链头配对外层 Π，
        // 多层 telescope + 混合掩码时掩码与 Π 层错位（L05 已修的同款）。
        match (rev.split_first(), self.force(decl, a)) {
            (None, a) => self.rename(decl, &mut pren, a),
            (Some((Some(_), rest)), Val::Pi(x, i, a, b)) => {
                let a = self.rename(decl, &mut pren, (*a).clone())?;
                let b = self.closure_apply(decl, &b, Val::vvar(pren.cod));
                let b = self.prune_ty_go(decl, rest, lift(pren), b)?;
                Ok(Tm::Pi(super::tmspan(&x), i, Rc::new(a), Rc::new(b)))
            }
            (Some((None, rest)), Val::Pi(_, _, _, b)) => {
                let b = self.closure_apply(decl, &b, Val::vvar(pren.cod));
                self.prune_ty_go(decl, rest, skip(pren), b)
            }
            _ => {
                // 剪枝时类型形状与 Pruning 不符：解不出来，不是矛盾。
                self.note_unify_kind(super::UnifyKind::Undecided);
                Err(UnifyError)
            }
        }
    }

    pub(crate) fn prune_ty(&mut self, decl: &Decls, pr: &Pruning, a: Val) -> Result<Tm, UnifyError> {
        // Pruning 头 = 最内层槽位；meta 类型的 Π 层从最外层剥起——先反转
        // 成"外→内"（RevPruning，上游 05 的 pruneTy 同款）。
        let mut rev: Vec<Option<Icit>> = pr.iter().copied().collect();
        rev.reverse();
        self.prune_ty_go(
            decl,
            &rev,
            PartialRenaming {
                occ: None,
                dom: Lvl(0),
                cod: Lvl(0),
                ren: HashMap::new(),
            },
            a,
        )
    }

    fn prune_meta(&mut self, decl: &Decls, pruning: Pruning, m: MetaVar) -> Result<MetaVar, UnifyError> {
        let mty = match self.meta[m.0 as usize] {
            MetaEntry::Unsolved(ref a) => a.clone(),
            // force 在 fuel 耗尽时会把已解 meta 当未解返回（拒绝展开），
            // 随后走到的剪枝/求解按合一失败降级，不 panic——与"fuel 耗尽
            // 按未解失败"的既有降级故事一致（窗口：恰在 1→0 递减帧内）
            _ => {
                // meta 已解（或 fuel 耗尽窗口把它当未解）：降级失败，非矛盾。
                self.note_unify_kind(super::UnifyKind::Undecided);
                return Err(UnifyError);
            }
        };

        let prune_ty = self.prune_ty(decl, &pruning, mty.clone())?;
        let prunedty = self.eval(decl, &List::new(), &prune_ty);
        let m_prime = self.new_meta(prunedty);

        let sol_tm = self.lams(
            decl,
            Lvl(pruning.len() as u32),
            mty.clone(),
            Tm::AppPruning(Box::new(Tm::Meta(m_prime)), pruning),
        );
        let solution = self.eval(decl, &List::new(), &sol_tm);

        self.overwrite_meta(m, MetaEntry::Solved(solution, mty));
        Ok(m_prime)
    }

    fn prune_vflex_go(
        &mut self,
        decl: &Decls,
        pren: &mut PartialRenaming,
        sp: Spine,
    ) -> Result<(List<(Option<Tm>, Icit)>, SpinePruneStatus), UnifyError> {
        if sp.head().is_none() {
            Ok((List::new(), SpinePruneStatus::OKRenaming))
        } else {
            let (sp_rest, status) = self.prune_vflex_go(decl, pren, sp.tail())?;
            match self.force_arg(decl, sp.head().unwrap().0.clone()) {
                Val::Rigid(x, List { head: None, .. }) => match (pren.ren.get(&x.0), status) {
                    (Some(x), _) => Ok((
                        sp_rest.prepend((Some(Tm::Var(lvl2ix(pren.dom, *x))), sp.head().unwrap().1)),
                        status,
                    )),
                    (None, SpinePruneStatus::OKNonRenaming) => {
                    // 非线性实参无法剪掉：解不出来。
                    self.note_unify_kind(super::UnifyKind::Undecided);
                    Err(UnifyError)
                }
                    (None, _) => Ok((
                        sp_rest.prepend((None, sp.head().unwrap().1)),
                        SpinePruneStatus::NeedsPruning,
                    )),
                },
                t => match status {
                    SpinePruneStatus::NeedsPruning => {
                        self.note_unify_kind(super::UnifyKind::Undecided);
                        Err(UnifyError)
                    }
                    _ => {
                        let t = self.rename(decl, pren, t)?;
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
        decl: &Decls,
        pren: &mut PartialRenaming,
        m: MetaVar,
        sp: Spine,
    ) -> Result<Tm, UnifyError> {
        let (sp, status) = self.prune_vflex_go(decl, pren, sp)?;

        let m_prime = match status {
            SpinePruneStatus::OKRenaming | SpinePruneStatus::OKNonRenaming => {
                match self.meta[m.0 as usize] {
                    MetaEntry::Unsolved(_) => m,
                    // fuel 耗尽窗口（同 prune_meta 注）：已解 meta 被 force
                    // 当未解返回后走到这里，按失败降级
                    _ => {
                        self.note_unify_kind(super::UnifyKind::Undecided);
                        return Err(UnifyError);
                    }
                }
            }
            SpinePruneStatus::NeedsPruning => {
                self.prune_meta(decl, sp.map(|(mt, i)| mt.as_ref().map(|_| *i)), m)?
            }
        };

        // 应用序重建：spine 头 = 最后应用的实参，先反转成"最先应用在前"
        // 再折叠——旧实现直接从头折叠把最后应用的实参包到最内层，多实参
        // 剪枝的解应用序倒置（L05 已修的同款）。
        let mut slots: Vec<(Option<Tm>, Icit)> = sp.iter().cloned().collect();
        slots.reverse();
        let t = slots.into_iter().fold(Tm::Meta(m_prime), |t, (mu, i)| {
            if let Some(u) = mu {
                Tm::App(Box::new(t), Box::new(u), i)
            } else {
                t
            }
        });

        Ok(t)
    }

    fn rename_sp(
        &mut self,
        decl: &Decls,
        pren: &mut PartialRenaming,
        t: Tm,
        sp: &Spine,
    ) -> Result<Tm, UnifyError> {
        match sp {
            List { head: None, .. } => Ok(t),
            a => {
                let t = self.rename_sp(decl, pren, t, &a.tail())?;
                let u = self.rename(decl, pren, a.head().unwrap().0.clone())?;
                Ok(Tm::App(Box::new(t), Box::new(u), a.head().unwrap().1))
            }
        }
    }

    pub(crate) fn rename(&mut self, decl: &Decls, pren: &mut PartialRenaming, t: Val) -> Result<Tm, UnifyError> {
        static REN_DEPTH: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
        if super::LOOP_DEBUG.load(std::sync::atomic::Ordering::Relaxed) {
            let d = REN_DEPTH.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
            if d > 2000 && d % 500 == 0 {
                eprintln!("  REN depth {d}");
            }
            struct G;
            impl Drop for G {
                fn drop(&mut self) {
                    REN_DEPTH.fetch_sub(1, std::sync::atomic::Ordering::Relaxed);
                }
            }
            let _g = G;
        }
        let v = self.force(decl, t);
        // 深链分派（README §7.6，2026-09-18）：Sum / SumCase / Obj 是唯一能
        // 按值深度自嵌的形态（succ^N 链经 datas[0]），交给帧式收集器
        // [`Self::rename_deep`]；其余形态（Lam/Pi/Match/spine 头——结构嵌套
        // 浅）回落 [`Self::rename_arm`]，其子值调用点回到本入口——深链在
        // 任意深度进入收集器后整链消化，native 栈深 = 结构嵌套而非值深。
        match v {
            Val::Sum(..) | Val::SumCase { .. } | Val::Obj(..) => {
                self.rename_deep(decl, pren, v)
            }
            _ => self.rename_arm(decl, pren, v),
        }
    }

    /// rename 的深链收集器：Sum / SumCase / Obj 帧式下降/组装（子件顺序、
    /// App 折叠序与旧递归臂逐点一致——rename_sp 的应用序 = spine List
    /// 尾先头后）。子件回落 [`Self::rename_arm`]（同 pren，无 lift——
    /// 对齐旧臂：Sum 参数/SumCase 字段/Obj 内层与实参都在同一 renaming 下）。
    fn rename_deep(
        &mut self,
        decl: &Decls,
        pren: &mut PartialRenaming,
        root: Val,
    ) -> Result<Tm, UnifyError> {
        enum FrameKind {
            Sum {
                name: super::VSpan,
                cases: super::Rc<Vec<super::Span<SmolStr>>>,
                metas: Vec<(super::VSpan, Icit)>,
            },
            SumCase {
                case_name: super::VSpan,
                datas_metas: Vec<(super::VSpan, Icit)>,
            },
            Obj {
                name: super::VSpan,
            },
        }
        // 帧**不**持有 renaming：深链所有帧共用调用方的同一 pren（子件
        // 无 lift），rename_arm 的 Lam/Pi 原位 lift 自带回滚，帧间无痕
        // （P1-1： pren 由 &mut 穿线，不再克隆进帧）。
        struct Frame {
            pending: Vec<Val>,
            icits: Vec<Icit>,
            kind: FrameKind,
            done: Vec<Tm>,
            idx: usize,
        }
        fn frame_new(v: Val) -> Frame {
            match v {
                Val::Sum(name, params, cases) => {
                    let mut pending = Vec::with_capacity(params.len() * 2);
                    let mut metas = Vec::with_capacity(params.len());
                    for (n, v, t, i) in params.iter() {
                        pending.push(super::rc_take(v.clone()));
                        pending.push(super::rc_take(t.clone()));
                        metas.push((n.clone(), *i));
                    }
                    let n_all = pending.len();
                    Frame {
                        pending,
                        icits: Vec::new(),
                        kind: FrameKind::Sum { name, cases, metas },
                        done: Vec::with_capacity(n_all),
                        idx: 0,
                    }
                }
                Val::SumCase {
                    typ,
                    case_name,
                    datas,
                } => {
                    let mut pending = Vec::with_capacity(datas.len() + 1);
                    pending.push(super::rc_take(typ));
                    let mut datas_metas = Vec::with_capacity(datas.len());
                    for (n, v, i) in datas.iter() {
                        pending.push(super::rc_take(v.clone()));
                        datas_metas.push((n.clone(), *i));
                    }
                    let n_all = pending.len();
                    Frame {
                        pending,
                        icits: Vec::new(),
                        kind: FrameKind::SumCase {
                            case_name,
                            datas_metas,
                        },
                        done: Vec::with_capacity(n_all),
                        idx: 0,
                    }
                }
                Val::Obj(x, name, sp) => {
                    // pending = [被投影者, spine 实参…]；实参按 List 头→尾序
                    // 入列（头 = 最外层 App），组装时逆序折叠 = rename_sp 的
                    // 应用序（List 尾的实参最先应用）
                    let mut pending = vec![(*x).clone()];
                    let mut icits = Vec::new();
                    for (u, i) in sp.iter() {
                        pending.push(u.clone());
                        icits.push(*i);
                    }
                    let n_all = pending.len();
                    Frame {
                        pending,
                        icits,
                        kind: FrameKind::Obj { name },
                        done: Vec::with_capacity(n_all),
                        idx: 0,
                    }
                }
                _ => unreachable!("rename_deep 只接受 Sum/SumCase/Obj"),
            }
        }
        fn frame_assemble(frame: Frame) -> Tm {
            match frame.kind {
                FrameKind::Sum { name, cases, metas } => {
                    let mut it = frame.done.into_iter();
                    let params = metas
                        .into_iter()
                        .map(|(n, i)| {
                            let v = it.next().unwrap();
                            let t = it.next().unwrap();
                            (super::tmspan(&n), v, t, i)
                        })
                        .collect();
                    Tm::Sum(
                        super::tmspan(&name),
                        params,
                        cases.iter().cloned().collect(),
                    )
                }
                FrameKind::SumCase {
                    case_name,
                    datas_metas,
                } => {
                    let mut it = frame.done.into_iter();
                    let typ = it.next().unwrap();
                    let datas = datas_metas
                        .into_iter()
                        .map(|(n, i)| (super::tmspan(&n), it.next().unwrap(), i))
                        .collect();
                    Tm::SumCase {
                        typ: Box::new(typ),
                        case_name: super::tmspan(&case_name),
                        datas,
                    }
                }
                FrameKind::Obj { name } => {
                    let mut it = frame.done.into_iter();
                    let head = Tm::Obj(Box::new(it.next().unwrap()), super::tmspan(&name));
                    let args: Vec<Tm> = it.collect();
                    let mut acc = head;
                    for (u, i) in args.into_iter().zip(frame.icits).rev() {
                        acc = Tm::App(Box::new(acc), Box::new(u), i);
                    }
                    acc
                }
            }
        }
        let mut frames: Vec<Frame> = vec![frame_new(root)];
        let mut result: Option<Tm> = None;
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
            let w = frame.pending[frame.idx].clone();
            let w = self.force(decl, w);
            match w {
                Val::Sum(..) | Val::SumCase { .. } | Val::Obj(..) => {
                    // 子帧组装回填时推进本帧 idx
                    frames.push(frame_new(w));
                }
                _ => {
                    let tm = self.rename_arm(decl, pren, w)?;
                    let frame = frames.last_mut().unwrap();
                    frame.done.push(tm);
                    frame.idx += 1;
                }
            }
        }
        Ok(result.expect("rename_deep 至少产出一个 Tm"))
    }

    /// rename 的浅结构臂（入口已 force、已分派掉深链形态）。
    fn rename_arm(&mut self, decl: &Decls, pren: &mut PartialRenaming, t: Val) -> Result<Tm, UnifyError> {
        match t {
            // 不变式：force 的返回值顶层不会是 VSub（入口已推开）
            Val::VSub(..) => {
                // 不变式被破（force 后顶层仍是 VSub）：判不出来，不是矛盾。
                self.note_unify_kind(super::UnifyKind::Undecided);
                Err(UnifyError)
            }
            // 深链形态在入口已分派给 rename_deep，这里不可达；与 VSub 臂
            // 同样的防御性回落（不改写值，直接失败交上层诊断）
            Val::Sum(..) | Val::SumCase { .. } | Val::Obj(..) => {
                self.note_unify_kind(super::UnifyKind::Undecided);
                Err(UnifyError)
            }
            Val::Flex(m_prime, sp) => match pren.occ {
                Some(m) if m == m_prime => {
                    // 要 rename 的值提到正在求解的 meta 本身（rename 视角的
                    // occurs）：解不出来，不是矛盾。
                    self.note_unify_kind(super::UnifyKind::Undecided);
                    Err(UnifyError)
                }
                _ => self.prune_vflex(decl, pren, m_prime, sp),
            },
            Val::Rigid(x, sp) => match pren.ren.get(&x.0) {
                None => {
                    // 作用域越界：目标上下文无法表达该变量（Agda 同情境报
                    // "cannot generalize"/blocked，而非矛盾）。
                    self.note_unify_kind(super::UnifyKind::Undecided);
                    Err(UnifyError)
                } // scope error
                Some(x_prime) => {
                    let t = Tm::Var(lvl2ix(pren.dom, *x_prime));
                    self.rename_sp(decl, pren, t, &sp)
                }
            },
            Val::Decl(name, sp) => self.rename_sp(decl, pren, Tm::Decl(name), &sp),
            Val::Lam(x, i, closure) => {
                let body_v = self.closure_apply(decl, &closure, Val::vvar(pren.cod));
                // lift 原位 + 递归后回滚（P1-1）：兄弟子树复用同一张表，
                // 回滚后与"克隆版 lift 的临时副本"逐位一致；Err 路径同样
                // 回滚（错误沿栈传播，pren 不再复用，回滚只为不变式干净）。
                let key = pren.cod.0;
                let prev = pren.ren.insert(key, pren.dom);
                pren.dom = pren.dom + 1;
                pren.cod = pren.cod + 1;
                let t = match self.rename(decl, pren, body_v) {
                    Ok(t) => t,
                    Err(e) => {
                        unlift(pren, key, prev);
                        pren.dom = pren.dom - 1;
                        pren.cod = pren.cod - 1;
                        return Err(e);
                    }
                };
                unlift(pren, key, prev);
                pren.dom = pren.dom - 1;
                pren.cod = pren.cod - 1;
                Ok(Tm::Lam(super::tmspan(&x), i, Rc::new(t)))
            }
            Val::Pi(x, i, a, closure) => {
                let a = self.rename(decl, pren, (*a).clone())?;
                let body_v = self.closure_apply(decl, &closure, Val::vvar(pren.cod));
                // lift 原位 + 回滚（同 Lam 臂）
                let key = pren.cod.0;
                let prev = pren.ren.insert(key, pren.dom);
                pren.dom = pren.dom + 1;
                pren.cod = pren.cod + 1;
                let b = match self.rename(decl, pren, body_v) {
                    Ok(b) => b,
                    Err(e) => {
                        unlift(pren, key, prev);
                        pren.dom = pren.dom - 1;
                        pren.cod = pren.cod - 1;
                        return Err(e);
                    }
                };
                unlift(pren, key, prev);
                pren.dom = pren.dom - 1;
                pren.cod = pren.cod - 1;
                Ok(Tm::Pi(super::tmspan(&x), i, Rc::new(a), Rc::new(b)))
            }
            Val::U(x) => Ok(Tm::U(x)),
            Val::LiteralType => Ok(Tm::LiteralType),
            Val::LiteralIntro(x) => Ok(Tm::LiteralIntro(x.clone())),
            Val::Prim(name, sp) => self.rename_sp(decl, pren, Tm::Prim(name), &sp),
            Val::Match(val, env, cases, pending) => {
                // 分支体是裸 Tm：先在"捕获 env + fresh rigid 槽"下重新求值
                // （简化 decl 表防重展开），再在 lift 过的 renaming 下 rename
                let val = self.rename(decl, pren, (*val).clone())?;
                // P1-2：简化表旁路缓存（同实例只构建一次）
                let declb = self.simpl_decl_cached(decl);
                let cases = cases
                    .iter()
                    .map(|(pat, tm)| {
                        let count = pat.bind_count();
                        // 每分支一张私有表（原 pren 保持不动，供 pending 实参
                        // 复用）：整表克隆一次后 k 次 lift 全部原位插入
                        // （P1-1：旧版每 lift 克隆整表，单分支 O(bind²)）
                        let mut env = env.clone();
                        let mut pren_c = pren.clone();
                        for _ in 0..count {
                            env = env.prepend(Val::vvar(pren_c.cod));
                            lift_in_place(&mut pren_c);
                        }
                        // 同 quote(Match)：rename 用简化表，防止中性递归引用
                        // 被入口 force 再展开（解里带卡住 match 时发散）
                        let body = self.rename(&declb, &mut pren_c, self.eval(&declb, &env, tm))?;
                        Ok((pat.clone(), body))
                    })
                    .collect::<Result<_, UnifyError>>()?;
                // 卡住期累积的实参：同 quote，包在 Match 外的 App 链里
                let m = Tm::Match(Box::new(val), cases);
                pending.into_iter().fold(Ok(m), |acc: Result<Tm, UnifyError>, (u, i)| {
                    let u = self.rename(decl, pren, u)?;
                    Ok(Tm::App(Box::new(acc?), Box::new(u), i))
                })
            }
        }
    }

    fn lams_go(&self, decl: &Decls, l: Lvl, t: Tm, a: VTy, l_prime: Lvl) -> Tm {
        if l == l_prime {
            t
        } else {
            match self.force(decl, a) {
                Val::Pi(span, icit, _, closure) => Tm::Lam(
                    super::tmspan(&span),
                    icit,
                    Rc::new(self.lams_go(
                        decl,
                        l,
                        t,
                        self.closure_apply(decl, &closure, Val::vvar(l_prime)),
                        l_prime + 1,
                    )),
                ),
                _ => unreachable!(),
            }
        }
    }

    pub(crate) fn lams(&self, decl: &Decls, l: Lvl, a: VTy, t: Tm) -> Tm {
        self.lams_go(decl, l, t, a, Lvl(0))
    }

    fn solve(&mut self, decl: &Decls, gamma: Lvl, m: MetaVar, sp: Spine, rhs: Val) -> Result<(), UnifyError> {
        static UNIFY_DBG_ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("L13A_UNIFY_DBG").is_some());
        let dbg = *UNIFY_DBG_ON;
        if dbg {
            eprintln!(
                "[solve] meta=?{} spine_len={} rhs_kind={}",
                m.0,
                sp.len(),
                match &rhs { Val::SumCase { case_name, .. } => format!("SumCase({})", case_name.data), Val::Flex(m2, _) => format!("Flex(?{})", m2.0), Val::Sum(n, ..) => format!("Sum({})", n.data), Val::Rigid(l, _) => format!("Rigid({})", l.0), Val::U(_) => "U".into(), _ => "other".into() },
            );
        }
        let (pren, prune_non_linear) = self.invert(decl, gamma, sp)?;
        self.solve_with_pren(decl, m, pren, prune_non_linear, rhs)
    }

    fn solve_with_pren(
        &mut self,
        decl: &Decls,
        m: MetaVar,
        pren: PartialRenaming,
        prune_non_linear: Option<Pruning>,
        rhs: Val,
    ) -> Result<(), UnifyError> {
        let mty = match self.meta[m.0 as usize] {
            MetaEntry::Unsolved(ref a) => a.clone(),
            // fuel 耗尽窗口（同 prune_meta 注）：已解 meta 被 force 当未解
            // 返回后走到求解臂，按合一失败降级而不是 panic
            _ => {
                // meta 已解（或 fuel 窗口）：求解降级失败，非矛盾。
                self.note_unify_kind(super::UnifyKind::Undecided);
                return Err(UnifyError);
            }
        };

        self.solve_abs(decl, m, pren, prune_non_linear, mty, rhs)
    }

    /// Nat 参数冻结修复（方案 A）的共用后半：把解 `rhs` 按 `mty` 的闭 Π
    /// 望远镜抽象成闭 λ 链，再写入 `Solved(solution, mty)`。
    ///
    /// 普通合一（`solve_with_pren`）走这里；trait 实例合成只有 prune_non_linear
    /// 的回退分支走这里（正常 trait 路径用 open val + template，见 solve_trait_meta）。
    /// 局部 Rigid 只经 `invert` → `rename`（de Bruijn）→ `lams` 进入解，这条路径写入的
    /// `Solved` 是闭 λ。`pren` 是出现处 spine 的逆映射；spine 非线性时
    /// 先把 `mty` 对应槽剪掉（`prune_ty`，保证解良型）。
    fn solve_abs(
        &mut self,
        decl: &Decls,
        m: MetaVar,
        pren: PartialRenaming,
        prune_non_linear: Option<Pruning>,
        mty: VTy,
        rhs: Val,
    ) -> Result<(), UnifyError> {
        // spine 非线性时，检查这些参数能从 meta 类型里剪掉（保证解是良型的）
        if let Some(pr) = prune_non_linear {
            self.prune_ty(decl, &pr, mty.clone())?;
        }

        // occ 换成本 meta（occurs 守卫）；dom/cod/ren 原样转移
        let mut pren = PartialRenaming {
            occ: Some(m),
            ..pren
        };
        let rhs = self.rename(decl, &mut pren, rhs)?;
        let sol_tm = self.lams(decl, pren.dom, mty.clone(), rhs);
        let solution = self.eval(decl, &List::new(), &sol_tm);
        self.overwrite_meta(m, MetaEntry::Solved(solution, mty));

        Ok(())
    }

    /// L10：对「下标 ≥ start」的所有未解 meta 逐个尝试 trait 实例合成
    /// （参考版旧实现逐个扫 metas；新基线里 meta 类型可能是期望类型 trait Sum，
    /// 由 fresh_meta 挂成未解 meta 等这里求解）。
    ///
    /// Nat 参数冻结修复（方案 A）：trait meta 的 `MetaEntry::Unsolved` 类型
    /// 是创建处局部望远镜的闭 Π（不再是裸 Sum）；原 Sum goal 与创建处作用域
    /// 在 `trait_meta` 旁表里。求解用侧表 goal、在创建处 env 里求值实例，再
    /// 按该 meta 出现处 `AppPruning` 产生的 spine 做 invert，把解记成
    /// 「创建处 open val + (Lvl→spine 下标) 模板」（不 rename 值本体，避免提前
    /// force 字典方法体）；只有 nonlinear spine 才回退 rename→lams 的闭 λ。
    pub(crate) fn solve_multi_trait(
        &mut self,
        decl: &Decls,
        cxt: &Cxt,
        start: MetaVar,
        allow_flex_defaulting: bool,
    ) -> Result<(), UnifyError> {
        let pending: Vec<usize> = (start.0 as usize..self.meta.len())
            .filter(|i| matches!(self.meta[*i], MetaEntry::Unsolved(_)))
            .collect();
        for idx in pending {
            let m = MetaVar(idx as u32);
            // 前序求解可能经由 unify 把后面的 pending meta 也解了：已解就跳过，
            // 不得拿旧 pending 再覆盖一次已生效的解。
            let ty = match self.meta[idx] {
                MetaEntry::Unsolved(ref t) => t.clone(),
                MetaEntry::Solved(..) => continue,
            };
            let trait_info = self.trait_meta[idx].clone();
            let outcome = if let Some(info) = trait_info {
                // trait meta：用创建处的原 Sum goal 与作用域快照求解（不是当前 cxt）。
                let solve_cxt = cxt.with_saved_scope(&info.scope);
                match self.solve_trait(decl, &solve_cxt, info.goal, allow_flex_defaulting) {
                    Ok(Some((_, val))) => {
                        // solve_trait 内部的 unify 可能已经（经递归 solve_multi_trait）
                        // 把本 meta 解出；已解就不再覆盖，避免二次求解。
                        if matches!(self.meta[idx], MetaEntry::Unsolved(_)) {
                            self.solve_trait_meta(decl, m, &info.scope, ty, val)
                                .map(|()| true)
                        } else {
                            Ok(false)
                        }
                    }
                    Ok(None) => Ok(false),
                    Err(e) => Err(e),
                }
            } else {
                // 非 trait meta 的历史路径：类型 force 后若仍是 trait Sum 就照旧
                // 直接写 Solved。方案 A 之后 fresh_meta 不再造裸 Sum 的 Unsolved
                // 类型，所以这里通常 solve_trait 立刻返回 Ok(None)。
                match self.solve_trait(decl, cxt, ty.clone(), allow_flex_defaulting) {
                    Ok(Some((_, val))) => {
                        self.overwrite_meta(m, MetaEntry::Solved(val, ty));
                        Ok(true)
                    }
                    Ok(None) => Ok(false),
                    Err(e) => Err(e),
                }
            };
            if let Err(e) = outcome {
                // 失败定位到「创建这个 trait 约束的那段源码」（例如宽
                // 度不匹配的 `sum := adder_tree(...)` 赋值表达式），
                // 而不是让 LSP 退回到整个模块声明开头。
                *self.trait_error_span.borrow_mut() =
                    self.meta_spans.get(idx).copied().flatten();
                return Err(e);
            }
        }
        Ok(())
    }

    /// `solve_multi_trait` 的成功臂：在创建处 env 里 `eval` 出 trait 字典 `val`，
    /// 用出现处 spine 的 `invert` 信息把它存成 `Solved(open val, mty)` + 模板
    /// （见 `TraitMetaInfo::template` / `Infer::trait_template_apply`）；
    /// spine 非线性时回退 `solve_abs`（rename→lams→eval 的闭 λ）。
    ///
    /// spine 不另构造：该 meta 的出现处就是 fresh_meta 返回的
    /// `AppPruning(Meta(m), scope.pruning)`，在创建处 env 下 eval 得到
    /// `Val::Flex(m, sp)`，`sp` 即出现点 eval 的同一个 spine（`v_app_pruning`
    /// 的唯一口径）。
    ///
    /// **不能 rename/quote val**：`rename` 的 `Val::Lam` 臂会 `closure_apply`
    /// 强制字典方法体（mkReg 的 createSignalExpr 等副作用会在求解时提前跑掉，
    /// 之后实际调用就因 δ 内联不再发生）。
    fn solve_trait_meta(
        &mut self,
        decl: &Decls,
        m: MetaVar,
        scope: &CxtScope,
        mty: VTy,
        val: Val,
    ) -> Result<(), UnifyError> {
        let probe = self.eval(
            decl,
            &scope.env,
            &Tm::AppPruning(Box::new(Tm::Meta(m)), scope.pruning.clone()),
        );
        let spine = match probe {
            Val::Flex(m2, sp) if m2 == m => sp,
            other => {
                // 调用方刚确认该槽是 Unsolved；到这里只能是内部不变式被破。
                debug_assert!(false, "trait meta probe was not an unsolved Flex: {other:?}");
                return Err(UnifyError);
            }
        };
        let (pren, prune_non_linear) = self.invert(decl, scope.lvl, spine)?;
        if prune_non_linear.is_some() {
            // spine 非线性 / 含非 rigid 槽（invert 的 sentinel）：模板映射不完整，
            // 回退旧的 rename→lams 抽象（它会 force 字典方法体——此路极少见，记风险）。
            return self.solve_abs(decl, m, pren, prune_non_linear, mty, val);
        }
        // 方案 A-模板：**不 rename / quote 字典值本体**。rename 的 Lam 臂会
        // closure_apply 强制 mkReg 等方法体 → createSignalExpr 的副作用在求解时
        // 提前跑掉、之后实际调用又因 δ 内联而不再发生（2026-12-21 定位）。
        // 改存：创建处 open val + (创建处 Lvl → spine 下标) 模板；force 的 Flex
        // 已解支路 / 出现点 eval 用 `subst_lvls_once` 做一次性 level 替换
        // （见 trait_template_apply；不能用 Subst/frcs —— 递归重写给环）。
        let mut tpl: Vec<(Lvl, usize)> = pren
            .ren
            .iter()
            .map(|(lv, idx)| (Lvl(*lv), idx.0 as usize))
            .collect();
        tpl.sort_by_key(|(l, _)| l.0);
        // 先 overwrite（undo 轨迹记录的是改前的 template），再装新的 template。
        self.overwrite_meta(m, MetaEntry::Solved(val, mty));
        if let Some(info) = self.trait_meta[m.0 as usize].as_mut() {
            info.template = Some(tpl);
        }
        Ok(())
    }

    /// L10：trait 期望类型的实例合成（Val 世界 ↔ Typ 世界桥）。
    /// 头是 trait Sum（名字在 `trait_out_param`）时滤掉 out 位实参、转成
    /// `Assertion` 交 `Synth`；命中后把实例名 infer 回 Val 世界并与期望
    /// trait Sum 合一。非 trait 头返回 Ok(None)。失败原因旁存到
    /// `Infer::trait_error`，由 Def 臂转成 Error。
    pub(crate) fn solve_trait(
        &mut self,
        decl: &Decls,
        cxt: &Cxt,
        x: VTy,
        allow_flex_defaulting: bool,
    ) -> Result<Option<(Tm, VTy)>, UnifyError> {
        let x = self.force(decl, x);
        if let Val::Sum(name, params, _) = &x {
            let Some(out_param) = self.trait_out_param.get(name.data.as_str()).cloned() else {
                return Ok(None);
            };
            // 收集全部实参（含 out 位）与断言用的非 out 实参；非 out 有 Flex
            // 先推迟（实例选择不完整）。out 位具体值交给 goal_filter 一阶匹配，
            // 从而正确区分同 Self 多实例（Add[Nat,UInt] vs Add[UInt,UInt]）。
            let mut full_args: Vec<Val> = params
                .iter()
                .map(|(_, tm, _, _)| self.force_deep(decl, (**tm).clone()))
                .collect();
            let mut args: Vec<Val> = full_args
                .iter()
                .zip(out_param.iter())
                .filter(|(_, is_out)| !**is_out)
                .map(|(v, _)| v.clone())
                .collect();
            if args.iter().any(|v| matches!(v, Val::Flex(..))) {
                if !allow_flex_defaulting {
                    return Ok(None);
                }
                // 唯一的具体非 out 实参作证据时，把其余未解非 out 参数
                // 默认成它（参考版 Def 臂 solve_multi_trait(..., true) 同款：
                // Add[Self=UInt[8], T=?, O=UInt[8]] 先把 T 钉成 UInt[8]，
                // 否则 this + that.into 的 T 与 .into 的 out 互相卡死）。
                let known: Vec<Val> = args
                    .iter()
                    .filter(|v| !matches!(v, Val::Flex(..)))
                    .cloned()
                    .collect();
                if known.len() != 1 || args.len() <= 1 {
                    return Ok(None);
                }
                let known = known[0].clone();
                let flex_snap = self.meta_snapshot();
                for v in args.iter() {
                    if matches!(v, Val::Flex(..))
                        && self
                            .unify(decl, cxt.lvl, cxt, v.clone(), known.clone(), None)
                            .is_err()
                    {
                        self.meta_restore(flex_snap);
                        return Ok(None);
                    }
                }
                full_args = params
                    .iter()
                    .map(|(_, tm, _, _)| self.force_deep(decl, (**tm).clone()))
                    .collect();
                args = full_args
                    .iter()
                    .zip(out_param.iter())
                    .filter(|(_, is_out)| !**is_out)
                    .map(|(v, _)| v.clone())
                    .collect();
                if args.iter().any(|v| matches!(v, Val::Flex(..))) {
                    self.meta_restore(flex_snap);
                    return Ok(None);
                }
            }
            // out 位仍 Flex 且候选不唯一 ⇒ 推迟（与 L13 Phase1 同口径，避免
            // 在 out 未定时盲选第一个匹配实例）。
            let has_flex_out = full_args
                .iter()
                .zip(out_param.iter())
                .any(|(v, is_out)| *is_out && matches!(v, Val::Flex(..)));
            if has_flex_out
                && self
                    .trait_solver
                    .goal_candidate_count(name.data.as_str(), &full_args, &out_param)
                    > 1
            {
                return Ok(None);
            }
            self.trait_solver.clean();
            let outcome = self.trait_solver.synth_goal_outcome(
                Assertion {
                    name: name.data.to_string(),
                    arguments: args.clone(),
                },
                full_args.clone(),
                &out_param,
            );
            match outcome {
                SynthOutcome::Solved(instance_name) => {
                    let ret = self.infer_expr(cxt, Raw::Var(instance_name));
                    let (tm, _) = match self.insert(cxt, ret) {
                        Ok(x) => x,
                        Err(e) => {
                            self.trait_error.replace(Some(e.0.clone()));
                            return Err(UnifyError);
                        }
                    };
                    let val = self.eval(decl, &cxt.env, &tm);
                    let mut val = val;
                    if let Val::SumCase { typ, .. } = &val {
                        // 实例的隐式参数（width 等）在本轮 unify 中才被目标钉住：
                        // 成功后**重新求值**实例项，让方法闭包捕获刚解出的宽度
                        // 等实参（否则闭包环境里留下旧的未解 meta/错误形状，
                        // 打印时出现游离 Rigid level）。对齐 L13 reference solve_trait
                        // 的二次求值。
                        //
                        // **这个 unify 的结果有意按 best-effort 忽略**（2026-12-17
                        // 复核）：它返回的 `UnifyError` 并不只表示"实例类型与目标
                        // 不符"——`unify` 还因共享的 `unify_fuel` 耗尽 / 判不出来
                        // 而 Err（此处未重置 fuel，也可能残留上一次尝试的
                        // `unify_kind`）。尝试照 L13b 改成失败即 `?Err` 后，prelude
                        // hdl-ops 装载即挂：`selected instance does not match the goal
                        // type Into[Nat; UInt[width]]`（合法形状，out 位由期望类型
                        // 定向派发钉住，实例的 width meta 此刻未必可解）。因此这里
                        // 只把 unify 当作"用目标钉住实例隐式参数"的尽力而为：真正的
                        // 目标一致性由调用方的期望类型检查（check 的 (Raw::Obj,
                        // expected) 分支的 unify_catch）与 out 位定向派发承担。
                        // 残余风险：实例确实不匹配、且外层的最终检查也放过时，
                        // 可能返回类型不对的字典——见 docs/l13a-correctness-2026-12-17.md
                        // §2.5 / §5。
                        let typ = (**typ).clone();
                        // best-effort 钉隐参：这里整体 Err 时的部分解也是 `val = self.eval(...)`
                        // 重求值字典闭包的输入（见上方注释），保持原有非回滚行为。
                        let _ = self.unify(decl, cxt.lvl, cxt, typ, x.clone(), None);
                        val = self.eval(decl, &cxt.env, &tm);
                    }
                    Ok(Some((tm, val)))
                }
                SynthOutcome::Failed(failure) => {
                    // 诊断不要打 Val 的 Debug（会把 UInt[10] 展开成整棵
                    // SumCase/Record 树，连带 Nat.succ 长链）；用 quote+pretty
                    // 打源码形态的类型，Nat 链由 pretty 压成十进制。
                    let goal = pretty_tm(
                        0,
                        cxt.names(),
                        &self.quote(decl, cxt.lvl, x.clone()),
                    );
                    let (msg, kind) = match failure {
                        SynthFailure::NoSolution => {
                            let msg = if name.data == "Into" && params.len() >= 2 {
                                let src = self.force_deep(decl, (*params[0].1).clone());
                                let dst = self.force_deep(decl, (*params[1].1).clone());
                                let src = pretty_tm(0, cxt.names(), &self.quote(decl, cxt.lvl, src));
                                let dst = pretty_tm(0, cxt.names(), &self.quote(decl, cxt.lvl, dst));
                                format!("cannot convert `{src}` to `{dst}` (no `Into` instance)")
                            } else {
                                format!("no matching instance of typeclass `{goal}`")
                            };
                            (msg, None)
                        }
                        // 预算触顶 = 判不出来，不是"没有实例"：文案如实说
                        // 搜索被截断；分档记 Fuel，让模式编译走 Undecided
                        // （不把仍可能可达的分支判成"分支不可达"）。
                        SynthFailure::BudgetExhausted => (
                            format!(
                                "typeclass solving exceeded the effort budget (1000 steps) for `{goal}` (the instance search may be cyclic or too large)"
                            ),
                            Some(super::UnifyKind::Fuel),
                        ),
                        SynthFailure::InvariantBroken => (
                            format!(
                                "typeclass solver aborted while solving `{goal}`: internal invariant violated (resume with empty subgoals)"
                            ),
                            Some(super::UnifyKind::Undecided),
                        ),
                    };
                    if let Some(k) = kind {
                        self.note_unify_kind(k);
                    }
                    self.trait_error.replace(Some(msg));
                    Err(UnifyError)
                }
            }
        } else {
            Ok(None)
        }
    }

    fn unify_sp(
        &mut self,
        decl: &Decls,
        l: Lvl,
        cxt: &Cxt,
        sp: &Spine,
        sp_prime: &Spine,
        mut spec: Option<&mut SpecSolve<'_>>,
    ) -> Result<(), UnifyError> {
        crate::L13a_hybrid::prof::bump(&crate::L13a_hybrid::prof::UNIFY_SP);
        match (sp, sp_prime) {
            (List { head: None, .. }, List { head: None, .. }) => Ok(()),
            (a, b) if a.head().is_some() && b.head().is_some() => {
                self.unify_sp(decl, l, cxt, &a.tail(), &b.tail(), spec.as_deref_mut())?;
                self.unify(
                    decl,
                    l,
                    cxt,
                    a.head().unwrap().0.clone(),
                    b.head().unwrap().0.clone(),
                    spec,
                )
            }
            _ => {
                // spine 长度不齐：判不出相等，但不是结构矛盾。
                self.note_unify_kind(super::UnifyKind::Undecided);
                Err(UnifyError)
            }
        }
    }

    fn flex_flex(
        &mut self,
        decl: &Decls,
        cxt: &Cxt,
        gamma: Lvl,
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
            match this.invert(decl, gamma, sp.clone()) {
                Err(UnifyError) => {
                    this.solve(decl, gamma, m_prime, sp_prime.clone(), Val::Flex(m, sp))?;
                    // L10：解出 flex 后其类型若已变成 trait Sum，立即补求解
                    this.solve_multi_trait(decl, cxt, m_prime, false)
                }
                Ok((pren, p1)) => this.solve_with_pren(decl, m, pren, p1, Val::Flex(m_prime, sp_prime)),
            }
        };

        // 先试一方，失败再试另一方。只按 spine 长度选一个方向，会在
        // "长 spine 含非 rigid 项（变量槽被精化成构造子值）"时漏掉
        // 可行方向（test5 的内层 match 场景）。
        // 第一次尝试可能已 solve 部分 meta 才失败，反向尝试前回滚。
        // （P0-2：回滚为 undo-log 水位，不再全量深拷贝 metacontext）
        let snap = self.meta_snapshot();
        // review R9：`unify_kind` 是 Infer 上的 Cell，**不在** meta 快照内；
        // 第一次尝试的失败分档（Undecided/Fuel）会单调残留，污染反向重试
        // 的终判（真 Absurd 被报成"无法判定"）。重试前恢复分档水位。
        let kind_before = self.unify_kind();
        let (m1, sp1, m2, sp2) = if sp.len() <= sp_prime.len() {
            (m, sp, m_prime, sp_prime)
        } else {
            (m_prime, sp_prime, m, sp)
        };
        match go(self, m1, sp1.clone(), m2, sp2.clone()) {
            Ok(()) => Ok(()),
            Err(_) => {
                self.meta_restore(snap);
                self.unify_kind.set(kind_before);
                match go(self, m2, sp2, m1, sp1) {
                    Ok(()) => Ok(()),
                    Err(e) => Err(e),
                }
            }
        }
    }

    fn intersect_go(&mut self, decl: &Decls, sp: Spine, sp_prime: Spine) -> Option<List<Option<Icit>>> {
        match (sp, sp_prime) {
            (List { head: None, .. }, List { head: None, .. }) => Some(List::new()),
            (a, b) if a.head().is_some() && b.head().is_some() => {
                match (
                    self.force(decl, a.head().unwrap().0.clone()),
                    self.force(decl, b.head().unwrap().0.clone()),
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
            // 长度失配：不 panic，回落 unify_sp 的长度失配失败（L05 同款）
            _ => None,
        }
    }

    fn intersect(
        &mut self,
        decl: &Decls,
        l: Lvl,
        cxt: &Cxt,
        m: MetaVar,
        sp: Spine,
        sp_prime: Spine,
        spec: Option<&mut SpecSolve<'_>>,
    ) -> Result<(), UnifyError> {
        match self.intersect_go(decl, sp.clone(), sp_prime.clone()) {
            None => self.unify_sp(decl, l, cxt, &sp, &sp_prime, spec),
            Some(pr) if pr.iter().any(|x| x.is_none()) => {
                self.prune_meta(decl, pr, m)?;
                Ok(())
            }
            Some(_) => Ok(()),
        }
    }

    /// 宽松臂的实现体：未登记名放行，已登记名按登记类型把关。
    ///
    /// P8 收窄：未登记名的放行**仅限空 spine**——`string_to_global_type` 对未
    /// 知名返回的是以其名字的**裸**卡住 `Decl(name, [])`（动态类型的逃逸舱
    /// 口）；带实参的未知名卡住头只是"某个未知函数被应用"，不是动态类型，
    /// 与 String 相等判不出来（Undecided，dpm 的 conv false ⇒ UIDK），不得
    /// 静默放行。
    fn loose_string(
        &mut self,
        decl: &Decls,
        l: Lvl,
        cxt: &Cxt,
        n: &SmolStr,
        sp_is_empty: bool,
        spec: Option<&mut SpecSolve<'_>>,
    ) -> Result<(), UnifyError> {
        match decl.get(n) {
            Some(e) => {
                let ty = e.ty.clone();
                self.unify(decl, l, cxt, Val::LiteralType, ty, spec)
            }
            None if sp_is_empty => Ok(()),
            None => {
                self.note_unify_kind(super::UnifyKind::Undecided);
                Err(UnifyError)
            }
        }
    }

    /// 解 x := v 前的传递 occurs 守卫（见 `Subst::occurs_transitive`）。
    ///
    /// `NotFound` 放行；`Found` 是环（Err，默认 Absurd 档）；`Exhausted`
    /// 是预算耗尽的"判不出来"——记 `UnifyKind::Fuel` 后 Err，模式编译据此
    /// 走 `Walk::Undecided`：既不把循环解当无环接受，也不把仍可能可达的
    /// 分支误判成"分支不可达"。
    /// 只要 `acc` 非空或 v 自带 VSub（mentions_any_solved 对 VSub 保守 true）
    /// 就扫——不再把 `!acc.is_empty()` 当作前置：自带 VSub 的值也可能在
    /// 空 acc 下出现，其内部 σ 的解同样必须参与 occurs。
    fn check_transitive_occurs(
        &mut self,
        acc: &Rc<Subst>,
        v: &Val,
        x: Lvl,
    ) -> Result<(), UnifyError> {
        // 目标 x 尚未进 acc 时，`mentions_any_solved` 只看「是否引用已解变量」，对
        // env/结构里直接含裸 `Rigid(x)` 的值返回 false；须同时检查目标本身是否出现。
        if !acc.mentions_any_solved(v) && !val_mentions_lvl(v, x) {
            return Ok(());
        }
        match acc.occurs_transitive(v, x) {
            OccursOutcome::NotFound => Ok(()),
            OccursOutcome::Found => Err(UnifyError),
            OccursOutcome::Exhausted => {
                self.note_unify_kind(super::UnifyKind::Fuel);
                Err(UnifyError)
            }
        }
    }

    pub fn unify(
        &mut self,
        decl: &Decls,
        l: Lvl,
        cxt: &Cxt,
        t: Val,
        u: Val,
        spec: Option<&mut SpecSolve<'_>>,
    ) -> Result<(), UnifyError> {
        self.unify_body(decl, l, cxt, t, u, spec)
    }

    fn unify_body(
        &mut self,
        decl: &Decls,
        l: Lvl,
        cxt: &Cxt,
        t: Val,
        u: Val,
        mut spec: Option<&mut SpecSolve<'_>>,
    ) -> Result<(), UnifyError> {
        crate::L13a_hybrid::prof::bump(&crate::L13a_hybrid::prof::UNIFY);
        // 递归深度防护：索引槽互相嵌入的构造子值比较会无限递归
        let fuel = self.unify_fuel.get();
        if fuel == 0 {
            if super::LOOP_DEBUG.load(std::sync::atomic::Ordering::Relaxed) {
                eprintln!(
                    "  LOOP @ unify: {} vs {}",
                    pretty_tm(0, cxt.names(), &self.quote(decl, l, t.clone())),
                    pretty_tm(0, cxt.names(), &self.quote(decl, l, u.clone()))
                );
            }
            // P3：预算耗尽 ≠ 结构矛盾——调用方据此报"无法判定"而不是"不相容"。
            self.note_unify_kind(super::UnifyKind::Fuel);
            return Err(UnifyError);
        }
        self.unify_fuel.set(fuel - 1);
        if super::LOOP_DEBUG.load(std::sync::atomic::Ordering::Relaxed) && fuel < 4090 && fuel % 100 == 0 {
            eprintln!(
                "  deep{fuel}: {} vs {}",
                pretty_tm(0, cxt.names(), &self.quote(decl, l, t.clone())),
                pretty_tm(0, cxt.names(), &self.quote(decl, l, u.clone()))
            );
        }
        // ── 同名全局调用的结构判等（2026-12-08，与 L07 同源，见 docs §6.1h）─────
        // **充分条件**：诸位实参逐对相等 ⇒ `f a₁…aₙ ≐ f b₁…bₙ`（同余律）。
        // 这是单向的：反向（调用相等 ⇒ 实参相等）**不成立**（`fst`、常量函数都忽略
        // 实参）。下面的失败分支正是不使用反向的保证：实参对不上就走原路径。
        //
        // 在 force **之前**做，是因为 `force` 会把 `Decl` 展开成**匿名**的 `Match`：
        // 调用身份（名字 + 实参）随之丢失，于是两个语义相同的调用只能被当成两棵
        // 卡住 case 树逐层重展开，直到预算耗尽（L07 实测：第 30 层起同一对值原样
        // 重现 19 次）。保留身份后，递归调用面对自身实参只是一次**结构下递**，终止。
        //
        // **只在 spec 为 None 时启用**：模式特化（spec = Some）的方程是**求解**场合，
        // 其失败要按三档诊断（Absurd/Undecided/Fuel）分流。在那种场合走这条捷径 =
        // 绕过求解器直接接受，会把「判不出」当成「相等」（泄漏用例 D1，见 §6.1e）。
        if spec.is_none() {
            if let (Val::Decl(a, spa), Val::Decl(b, spb)) = (&t, &u) {
                if a == b {
                    // 试探的**全部**可变状态先记账，失败时原样恢复——
                    // 目标：失败的尝试对后续 fallback **零影响**。
                    let snap = self.meta_snapshot();
                    let fuel0 = self.unify_fuel.get();
                    let budget0 = self.match_cmp_budget.get();
                    let sp1 = spa.clone();
                    let sp2 = spb.clone();
                    let ok = self.unify_sp(decl, l, cxt, &sp1, &sp2, None).is_ok();
                    if ok {
                        return Ok(());
                    }
                    self.meta_restore(snap);
                    self.unify_fuel.set(fuel0);
                    self.match_cmp_budget.set(budget0);
                    // 唯一**不**恢复的是 `unify_kind`：失败尝试记下的 `Undecided`
                    // 必须留下，否则默认值 `Absurd` 会把「判不出」降格成
                    // 「分支不可达」，整个 match 被空真接受。
                }
            }
        }
        let mut t = self.force(decl, t);
        let mut u = self.force(decl, u);
        // 特化模式：方程两侧置于**当前已积累的解**之下再解释（dpm-nbe
        // `subst ɑ vs` 的惰性等价物）。每次递归入口按当时的 acc 重新包裹
        // ——先解出的方程对后到的子方程自动可见，解两次的情形按构造
        // 排除（已解变量不再以 bare rigid 出现）。acc 为空时零开销。
        if let Some(s) = spec.as_deref() {
            if !s.acc.is_empty() {
                t = self.force(decl, wrap_sub(&s.acc, t));
                u = self.force(decl, wrap_sub(&s.acc, u));
            }
        }

        // 转换层的按需 δ：递归 def 在中性参数上由 force 保留为 `Decl`（规范化
        // 中性调用，见 mod.rs force），但当另一侧已经是它的展开形态（卡住
        // match）时，比较必须能看到定义体。这里**仅**对 Decl×Match 做一步真实
        // 展开再重试；有进展（结果确实成为 Match）才重试，燃料/匹配预算仍然
        // 有界，不引入第二条转换语义。
        let delta = if spec.is_none() {
            match (&t, &u) {
                (Val::Decl(n, sp), Val::Match(..)) => Some((n.clone(), sp.clone(), false)),
                (Val::Match(..), Val::Decl(n, sp)) => Some((n.clone(), sp.clone(), true)),
                _ => None,
            }
        } else {
            // 特化合一（模式匹配方程）不能用递归函数的 δ  congruence 去解
            // 参数：`f x = f y` 不蕴含 `x = y`；这里只做普通转换的按需展开。
            None
        };
        if let Some((n, sp, decl_is_rhs)) = delta {
            if let Some(e) = decl.get(n.as_str()) {
                if e.prim.is_none() && !matches!(&e.val, Val::Decl(n2, s2) if *n2 == n && s2.is_empty()) {
                    let app = self.v_app_sp(decl, e.val.clone(), sp);
                    let unfolded = self.force(decl, app);
                    if matches!(unfolded, Val::Match(..)) {
                        return if decl_is_rhs {
                            self.unify(decl, l, cxt, t.clone(), unfolded, spec.as_deref_mut())
                        } else {
                            self.unify(decl, l, cxt, unfolded, u.clone(), spec.as_deref_mut())
                        };
                    }
                }
            }
        }
        match (&t, &u) {
            (Val::U(x), Val::U(y)) if x == y => Ok(()),
            (Val::Pi(x, i, a, b), Val::Pi(x_prime, i_prime, a_prime, b_prime)) if i == i_prime => {
                self.unify(decl, l, cxt, (**a).clone(), (**a_prime).clone(), spec.as_deref_mut())?;
                self.unify(
                    decl,
                    l + 1,
                    // quote 用**当前层级 l**而不是 cxt.lvl：Lam 的 η 递归臂
                    // `l+1` 不推进 cxt（binder 类型在值层不可得），`l == cxt.lvl`
                    // 的不变式在那里就会破——用 cxt.lvl quote 会把 `Rigid(l)`

                    // 打越界（lvl2ix assert；L08 Exists 的 `P witness` 域踩中，
                    // L07 同码潜伏，自 L08 回合）。cxt 只服务显示名字表，名字
                    // 对不上时 go_ix 有 `@i` 兜底。
                    &cxt.bind(
                        super::tmspan(x),
                        Rc::new(self.quote(decl, l, (**a).clone())),
                        (**a).clone(),
                    ),

                    self.closure_apply(decl, b, Val::vvar(l)),
                    self.closure_apply(decl, b_prime, Val::vvar(l)),
                    spec.as_deref_mut(),
                )
            }
            (Val::Rigid(x, sp), Val::Rigid(x_prime, sp_prime)) if x == x_prime => {
                self.unify_sp(decl, l, cxt, sp, sp_prime, spec.as_deref_mut())
            }
            // 模式特化（dpm-nbe unify1 的 VVar 臂）：可解 rigid（spec 携带的
            // 模式槽集）与非 Flex 值相遇 ⇒ 解入 `spec.acc`（显式替换，force
            // 读点惰性展开）。Flex 除外——交给 Flex 规则（meta := var）。
            // occurs 环守卫失败 = Err（对齐旧 pm_solve false ⇒ Err：调用侧
            // 判为分支不可达）。spec = None（常规转换）时守卫不成立，落空
            // 到后续臂——不得解假设，否则 `Eq x y` 会被"证成" `Eq y y`。
            (Val::Rigid(x, sp), v)
                if sp.is_empty()
                    && matches!(
                        spec.as_deref(),
                        Some(s) if s.solvable.contains(x) && !matches!(v, Val::Flex(..))
                    ) =>
            {
                if val_mentions_lvl(v, *x) {
                    return Err(UnifyError);
                }
                // 传递 occurs（P1，见 L07-RISKS）：浅扫描只看单步环，挡不住
                // 「x := a、a := succ x」这种经模式槽中转的两跳环——两步各自
                // 无环，组合出的 σ 却是循环的。解值若挂在既有解链上，先置于
                // acc 之下 force 一次再查；干净解不付这次 force。
                if let Some(acc) = spec.as_deref().map(|s| s.acc.clone()) {
                    self.check_transitive_occurs(&acc, v, *x)?;
                }

                let s = spec.as_deref_mut().unwrap();
                s.acc = Subst::extend(&s.acc, *x, v.clone());
                Ok(())
            }
            (v, Val::Rigid(x, sp))
                if sp.is_empty()
                    && matches!(
                        spec.as_deref(),
                        Some(s) if s.solvable.contains(x) && !matches!(v, Val::Flex(..))
                    ) =>
            {
                if val_mentions_lvl(v, *x) {
                    return Err(UnifyError);
                }
                if let Some(acc) = spec.as_deref().map(|s| s.acc.clone()) {
                    self.check_transitive_occurs(&acc, v, *x)?;
                }

                let s = spec.as_deref_mut().unwrap();
                s.acc = Subst::extend(&s.acc, *x, v.clone());
                Ok(())
            }
            // 全局引用：同名比 spine，不同名失败（force 已展开可展开的）
            (Val::Decl(a, sp), Val::Decl(b, sp_prime)) if a == b => {
                // 递归定义在中性参数上保持 `Decl` 形状；**不能**把它的同名
                // 调用当成可逆构造子来解参数（`f x = f y` 不蕴含 `x = y`）。
                // 特化模式（模式匹配方程求解）下只接受实参已经定义性相等；
                // 有可解变量时宁可 Undecided，也不伪造精化。
                // `spec` 为 None 时 `is_recursive` 不影响分支（下方两个分支在 spec=None 下完全一致），
                // 避免普通转换检查白付自引用扫描。
                let is_recursive = spec.is_some()
                    && decl.get(a.as_str()).map(|e| e.is_self_ref(a.as_str())).unwrap_or(false);
                if spec.is_some() && is_recursive {
                    self.unify_sp(decl, l, cxt, sp, sp_prime, None)
                } else {
                    self.unify_sp(decl, l, cxt, sp, sp_prime, spec.as_deref_mut())
                }
            }
            (Val::Flex(m, sp), Val::Flex(m_prime, sp_prime)) if m == m_prime => {
                self.intersect(decl, l, cxt, *m, sp.clone(), sp_prime.clone(), spec.as_deref_mut())
            }
            (Val::Flex(m, sp), Val::Flex(m_prime, sp_prime)) => {
                self.flex_flex(decl, cxt, l, *m, sp.clone(), *m_prime, sp_prime.clone())
            }
            (Val::Lam(_, _, b), Val::Lam(_, _, b_prime)) => self.unify(
                decl,
                l + 1,
                cxt,
                self.closure_apply(decl, b, Val::vvar(l)),
                self.closure_apply(decl, b_prime, Val::vvar(l)),
                spec.as_deref_mut(),
            ),
            (t, Val::Lam(_, i, b_prime)) if v_applicable(t) => self.unify(
                decl,
                l + 1,
                cxt,
                self.v_app(decl, t.clone(), Val::vvar(l), *i),
                self.closure_apply(decl, b_prime, Val::vvar(l)),
                spec.as_deref_mut(),
            ),
            (Val::Lam(_, i, b), t_prime) if v_applicable(t_prime) => self.unify(
                decl,
                l + 1,
                cxt,
                self.closure_apply(decl, b, Val::vvar(l)),
                self.v_app(decl, t_prime.clone(), Val::vvar(l), *i),
                spec.as_deref_mut(),
            ),
            (Val::Flex(m, sp), _) => {
                // **陈旧的已解元变量**：`Val::Flex` 可能出现在 meta 已被解出**之后**
                // （值槽里留着的引用）。此时 `solve` 对已解槽会自旋烧光 fuel
                // （07-registers：`Vec[ModuleDef] 0` 的 T 槽一侧是 Sum、一侧是已解 Flex）。
                // 先 force：解出就按解值重试。
                let f = self.force(decl, Val::Flex(*m, sp.clone()));
                if !matches!(f, Val::Flex(..)) {
                    return self.unify(decl, l, cxt, f, u.clone(), spec.as_deref_mut());
                }
                self.solve(decl, l, *m, sp.clone(), u.clone())?;
                // L10：flex 解开后类型可能成为 trait Sum——立刻补求解
                self.solve_multi_trait(decl, cxt, *m, false)
            }
            (_, Val::Flex(m_prime, sp_prime)) => {
                let f = self.force(decl, Val::Flex(*m_prime, sp_prime.clone()));
                if !matches!(f, Val::Flex(..)) {
                    return self.unify(decl, l, cxt, t.clone(), f, spec.as_deref_mut());
                }
                self.solve(decl, l, *m_prime, sp_prime.clone(), t.clone())?;
                self.solve_multi_trait(decl, cxt, *m_prime, false)
            }
            // **窄 δ 臂**：一侧是同名的**中性全局引用** `Decl(n, [])`、另一侧是它的
            // **构造子形**（`Sum`/`SumCase`，头名相同）。中性引用是 quote/rename/meta
            // 解往返留下的；直接当值比较会报「同形判不等」（pretty 都是 `ModuleDef`）。
            // 展开一次（`decl.get(n).val`）后重试；展开不出新值（自引用占位）则不重试，
            // 保证有进展、不会自旋。
            (Val::Decl(n, sp), other)
                if sp.is_empty()
                    && match other {
                        Val::Sum(on, ..) => on.data.as_str() == n.as_str(),
                        Val::SumCase { typ, .. } => match typ.as_ref() {
                            Val::Sum(on, ..) => on.data.as_str() == n.as_str(),
                            _ => false,
                        },
                        _ => false,
                    } =>
            {
                match decl.get(n).map(|e| e.val.clone()) {
                    Some(Val::Decl(n2, s2)) if n2.as_str() == n.as_str() && s2.is_empty() => Err(UnifyError),
                    Some(v) => self.unify(decl, l, cxt, v, other.clone(), spec.as_deref_mut()),
                    None => Err(UnifyError),
                }
            }
            (other, Val::Decl(n, sp))
                if sp.is_empty()
                    && match other {
                        Val::Sum(on, ..) => on.data.as_str() == n.as_str(),
                        Val::SumCase { typ, .. } => match typ.as_ref() {
                            Val::Sum(on, ..) => on.data.as_str() == n.as_str(),
                            _ => false,
                        },
                        _ => false,
                    } =>
            {
                match decl.get(n).map(|e| e.val.clone()) {
                    Some(Val::Decl(n2, s2)) if n2.as_str() == n.as_str() && s2.is_empty() => Err(UnifyError),
                    Some(v) => self.unify(decl, l, cxt, other.clone(), v, spec.as_deref_mut()),
                    None => Err(UnifyError),
                }
            }
            (Val::LiteralType, Val::LiteralType) => Ok(()),
            // 字面量相等：同值才可合一（L13 `unification.rs:1135` 同款）。
            // 缺此臂时 `Eq[String] "ab" "ab"` 与“含字面量实参的卡住 prim
            // 自等式”都会落到 `unify_no_arm` 被误拒——2026-11 跨层复查的
            // prim_identity_ctrl 假阴即由此而来（L09–L12 仍未补，见报告）。
            (Val::LiteralIntro(a), Val::LiteralIntro(b)) if a.data == b.data => Ok(()),
            // 宽松臂（L06 同款把关）：String 与卡住内建 / 卡住 Decl 的宽松
            // 合一只对 decl 表**未登记名**放行——string_to_global_type 对
            // 未知名返回以其名字的卡住 Decl（动态类型的逃逸舱口）；已登记
            // 名按登记类型把关（U 型返回的 builtin 卡住值不再冒充 String）
            (Val::LiteralType, Val::Prim(n, sp)) | (Val::Prim(n, sp), Val::LiteralType) => {
                self.loose_string(decl, l, cxt, n, sp.is_empty(), spec)
            }
            (Val::LiteralType, Val::Decl(n, sp)) | (Val::Decl(n, sp), Val::LiteralType) => {
                self.loose_string(decl, l, cxt, n, sp.is_empty(), spec)
            }
            // 卡住的内建：同名比实参 spine（异名失败）——不带实参的单元
            // Prim 会把 `x ++ y ≡ x ++ z` 判成相等
            (Val::Prim(a, sp), Val::Prim(b, sp_prime)) if a == b => {
                self.unify_sp(decl, l, cxt, sp, sp_prime, spec.as_deref_mut())
            }
            (Val::Prim(..), Val::Prim(..)) => {
                // 异名卡住内建：不是同一个函数，但也不是构造子矛盾——判不出
                // 相等（dpm 的 conv false ⇒ UIDK）。
                self.note_unify_kind(super::UnifyKind::Undecided);
                Err(UnifyError)
            }
            // 卡住的投影：字段名相同即比接收者与卡住期实参 spine（合同规则）。
            // 两侧同为 `Val::Obj` 的合一在 L07 从未发生（投影类型走剥链直接出
            // 结果）；L08 剥链以接收者卡住投影精确实例化后，`e.witness ≡
            // e.witness` 成为可达形态，落到兜底臂会误报 can't unify。
            // `Obj` vs 其它仍按失配处理（兜底臂）。
            (Val::Obj(o1, f1, sp1), Val::Obj(o2, f2, sp2)) if f1.data == f2.data => {
                self.unify(decl, l, cxt, (**o1).clone(), (**o2).clone(), spec.as_deref_mut())?;
                self.unify_sp(decl, l, cxt, sp1, sp2, spec.as_deref_mut())
            }
            // Sum：同名即逐参数（含索引）合一
            (Val::Sum(san, params_a, _), Val::Sum(sbn, params_b, _)) if san.data == sbn.data => {
                for (idx, (a, b)) in params_a.iter().zip(params_b.iter()).enumerate() {
                    let r = self.unify(
                        decl,
                        l,
                        cxt,
                        a.1.as_ref().clone(),
                        b.1.as_ref().clone(),
                        spec.as_deref_mut(),
                    );
                    if let Err(e) = r {
                        if std::env::var_os("L13A_SUM_DBG").is_some() {
                            eprintln!("[sum-dbg] outer={} idx={} name={} L={:?} R={:?}", san.data.as_str(), idx, a.0.data,
                                a.1.as_ref(), b.1.as_ref());
                        }
                        return Err(e);
                    }
                }
                Ok(())
            }
            // SumCase：同构造子才比；只比 datas（L07a 同款）。**不比 typ 的
            // 值**：typ 的索引槽就是这些值自身的构造子形态（succ ?l 的 typ
            // 里 len 槽是 succ ?l），比值必然在互相引用上深递归；索引等式
            // 的比较发生在**外层 Sum-Sum 的参数 zip**里。但**比 Sum 头名
            // 字**：跨 enum 重名构造子（E1.c / E2.c）是两个不同值，同
            // case_name 不足以判定身份——头名不同直接失败，构造子身份判
            // 据局部化，不押"喂进方程的两侧必齐型"这条未检查的不变式。
            (
                Val::SumCase {
                    typ: ta,
                    case_name: ca,
                    datas: params_a,
                },
                Val::SumCase {
                    typ: tb,
                    case_name: cb,
                    datas: params_b,
                },
            ) if ca.data == cb.data => {
                // 家族头与字段数必须严格核验：frcs 会把非空 σ 包进 typ（typ 常为 VSub 而
                // 非裸 Sum），此时 `if let (Val::Sum, Val::Sum)` 不命中会静默跳过家族检查；
                // 而 zip 不查长度会把尾部多余字段丢掉。家族不同或字段数不同即真矛盾（Absurd）。
                let ta_w = self.force(decl, (**ta).clone());
                let tb_w = self.force(decl, (**tb).clone());
                match (&ta_w, &tb_w) {
                    (Val::Sum(na, _, _), Val::Sum(nb, _, _)) => {
                        if na.data != nb.data || params_a.len() != params_b.len() {
                            return Err(UnifyError);
                        }
                    }
                    _ => {
                        // 类型头尚未归成 Sum：保守判无法判定，不默认 Absurd。
                        self.note_unify_kind(super::UnifyKind::Undecided);
                        return Err(UnifyError);
                    }
                }
                for (a, b) in params_a.iter().zip(params_b.iter()) {
                    self.unify(
                        decl,
                        l,
                        cxt,
                        a.1.as_ref().clone(),
                        b.1.as_ref().clone(),
                        spec.as_deref_mut(),
                    )?;
                }
                Ok(())
            }
            // 卡住的 match vs 卡住的 match：scrutinee 合一 + 分支一一对应
            // + 卡住期累积的实参逐一比较
            (Val::Match(s1, env1, cases1, pending1), Val::Match(s2, env2, cases2, pending2)) => {
                // 快路径：scrutinee、捕获 env、模式与分支体全部结构相同 ⇒ 两个
                // match 值在所有实例化下行为一致，直接判等。逐分支重求值会把
                // 递归函数的分支体再展开一层卡住 match（fresh rigid 层级随深度
                // 递增，永不收敛）——同一 decl 值在合一两侧各展开一份时正是
                // 这种自比较，必须短路。新架构下层级永不漂移，"同一组变量"
                // 的两份捕获 env 字面相等，这条快路径即覆盖绝大多数情形。
                if super::struct_eq::val_eq(s1, s2)
                    && super::struct_eq::env_eq(env1, env2)
                    && cases1.len() == cases2.len()
                    && cases1
                        .iter()
                        .zip(cases2.iter())
                        .all(|((p1, b1), (p2, b2))| p1 == p2 && super::struct_eq::tm_eq(b1, b2))
                    && pending1.len() == pending2.len()
                    && pending1
                        .iter()
                        .zip(pending2.iter())
                        .all(|((a, i), (b, j))| i == j && super::struct_eq::val_eq(a, b))
                {
                    return Ok(());
                }

                // ── 规范形判等（2026-12-03，理论推导给出的修复）──────────────────
                // 结构快路径失效后，先按**当前层级的规范形**判等，再进慢路径。
                //
                // 依据：卡住 match 的捕获 `env` 是表示的实现细节，不是值的身份。
                // 同一个中性项可以带不同深度的 env（meta 解的 λ 抽象 vs decl 的
                // 直接 β 归约），长度不同（如 2 vs 3）——`env_eq` 必然失败，而这
                // 并不说明两个值不同。标准 NbE 的 `conv` 从不比较 env（dpm-nbe
                // `eval.rs:347-372`：中性按结构、闭包按开体比较）。本仓已有的
                // `quote` 正是这个规范化器，两侧读回相同 ⇒ 两侧值同义（sound）。
                //
                // **有界性**（P2 的硬要求）：该方法在「两个真不同的递归 def 卡住
                // 值互比」时同样会展开、同样可能发散（只是发散点从慢路径挪到了
                // quote 里）。故必须：
                //   1) 只在**两侧 env 长度不同**时尝试（目标缺陷的判别特征；
                //      env 相同的自比较早已被快路径拦住）；
                //   2) 尝试前**先烧一次** `MATCH_CMP_BUDGET`——它与慢路径共用
                //      总预算，所以 P2 场景仍然有界，且在最坏情况下与原来一样
                //      落到「无法判定」；
                //   3) 读回不同则**原样回落慢路径**，行为不变。
                //
                // 因此本修复只增加「读回相同 ⇒ 判等」这一条 sound 的捷径，
                // 不改变任何原本判不出来的情形的分档（P2/P3 的回归钉保持）。
                if env1.len() != env2.len() && self.burn_match_cmp_budget() {
                    let m1 = Val::Match(s1.clone(), env1.clone(), cases1.clone(), pending1.clone());
                    let m2 = Val::Match(s2.clone(), env2.clone(), cases2.clone(), pending2.clone());
                    let q1 = self.quote(decl, l, m1);
                    let q2 = self.quote(decl, l, m2);
                    if super::struct_eq::tm_eq(&q1, &q2) {
                        return Ok(());
                    }
                }
                // 总次数预算（review R3/R8）：快路径**先试**，只有快路径失效、
                // 真正逐分支重求值的比较才计入并消耗；每个顶层合一入口一份。
                // 超出按"无法判定为相等"保守失败（P3：Undecided；不放过真
                // 矛盾——任何 Err 在所有消费点都是失败/不可达）。
                if !self.burn_match_cmp_budget() {
                    self.note_unify_kind(super::UnifyKind::Undecided);
                    return Err(UnifyError);
                }
                // 模式特化禁止把卡住 match 的比较当成可逆方程去解 rigid：
                // `match x {…} = match y {…}` 的输出相等不蕴含 x=y。Match 的
                // 比较一律按普通转换（spec=None）进行——仍需解元变量，但不得
                // 解模式刚性变量。这样「判不出来」保持 Undecided，不会伪造精化。
                let rs = self.unify(decl, l, cxt, (**s1).clone(), (**s2).clone(), None);
                if rs.is_err() {
                    // **常量 case 树判等**（sound 充分条件）：scrutinee 不同的
                    // 两张 case 树仍可能处处返回同一个值（例如忽略参数的常量
                    // 函数）。逐分支在**两套互不相交的 fresh rigid** 下求值再
                    // 比较：只有左右都不依赖自己的 scrutinee/模式变量时才可能
                    // 成功。若两侧都用同一套 fresh 变量，`match x {…x…}` 与
                    // `match y {…y…}` 会被错误判等（x 与 y 未必相等），所以
                    // 独立变量是这条捷径健全性的关键。
                    let snap = self.meta_snapshot();
                    let kind_before = self.unify_kind();
                    let max_count = cases1
                        .iter()
                        .map(|(p, _)| p.bind_count())
                        .max()
                        .unwrap_or(0);
                    let right_base = l + max_count;
                    let cmp_lvl = l + 2 * max_count;
                    let declb = self.simpl_decl_cached(decl);
                    let mut ok = cases1.len() == cases2.len();
                    if ok {
                        for ((p1, b1), (p2, b2)) in cases1.iter().zip(cases2.iter()) {
                            if !p1.alpha_eq(p2) {
                                ok = false;
                                break;
                            }
                            let count = p1.bind_count();
                            let env1 = (0..count)
                                .fold(env1.clone(), |env, i| env.prepend(Val::vvar(l + i)));
                            let env2 = (0..count)
                                .fold(env2.clone(), |env, i| env.prepend(Val::vvar(right_base + i)));
                            let v1 = self.eval(&declb, &env1, b1);
                            let v2 = self.eval(&declb, &env2, b2);
                            if self.unify(decl, cmp_lvl, cxt, v1, v2, None).is_err() {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok && pending1.len() != pending2.len() {
                        ok = false;
                    }
                    if ok {
                        for ((u1, i1), (u2, i2)) in pending1.iter().zip(pending2.iter()) {
                            if i1 != i2
                                || self
                                    .unify(decl, l, cxt, u1.clone(), u2.clone(), None)
                                    .is_err()
                            {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok {
                        return Ok(());
                    }
                    self.meta_restore(snap);
                    self.unify_kind.set(kind_before);
                    self.note_unify_kind(super::UnifyKind::Undecided);
                    return Err(UnifyError);
                }
                if cases1.len() != cases2.len() {
                    // 分支数不同 = 两张**不同的** case 树，不是结构矛盾：同一个
                    // 函数可以有「多一个通配臂」与「穷举构造子臂」两种等价写法。
                    // 不 note 就落回默认档 Absurd（UnifyKind 默认值），而覆盖检查
                    // 把 Absurd 读成「该构造子不可达」⇒ 静默丢掉覆盖义务。
                    self.note_unify_kind(super::UnifyKind::Undecided);
                    return Err(UnifyError);
                }
                // 分支体在 `simpl_decl`（递归 def 冻结成中性 Decl）下求值，与
                // quote/rename 的分支体语义一致；两侧共用同一组 fresh rigid，
                // 对应 scrutinee 相等时逐分支比较 case 树。
                let declb = self.simpl_decl_cached(decl);
                for ((p1, b1), (p2, b2)) in cases1.iter().zip(cases2.iter()) {
                    if !p1.alpha_eq(p2) {
                        // α-等价仍不等 ⇒ 两张**不同的** case 树（典型是臂顺序不同），
                        // 不是矛盾：臂序互换的 case 树语义上定义同一个函数。不 note 就
                        // 落回默认 Absurd ⇒ 覆盖检查把该构造子判不可达 ⇒ 缺失的覆盖
                        // 义务被静默放过（L07 实测：缺臂的 match 被接受）。
                        self.note_unify_kind(super::UnifyKind::Undecided);
                        return Err(UnifyError);
                    }
                    let count = p1.bind_count();
                    let env1 = (0..count)
                        .fold(env1.clone(), |env, i| env.prepend(Val::vvar(l + i)));
                    let env2 = (0..count)
                        .fold(env2.clone(), |env, i| env.prepend(Val::vvar(l + i)));
                    let v1 = self.eval(&declb, &env1, b1);
                    let v2 = self.eval(&declb, &env2, b2);
                    self.unify(decl, l + count, cxt, v1, v2, None)?;
                }
                if pending1.len() != pending2.len() {
                    // 累积实参数不同：判不出相等，不是矛盾。不得落回默认 Absurd 档。
                    self.note_unify_kind(super::UnifyKind::Undecided);
                    return Err(UnifyError);
                }
                for ((u1, i1), (u2, i2)) in pending1.iter().zip(pending2.iter()) {
                    if i1 != i2 {
                        // 实参显隐不齐：同上。
                        self.note_unify_kind(super::UnifyKind::Undecided);
                        return Err(UnifyError);
                    }
                    self.unify(decl, l, cxt, u1.clone(), u2.clone(), None)?;
                }
                Ok(())
            }
            // 卡住的 match vs 其它：能归约的已在入口 force 消掉（force 会在
            // scrutinee 上重试选分支），这里只接受严格 eta——每个分支都是
            // 通配且分支体就是 scrutinee 本身。无条件接受会把 `f x` 证成 `x`。
            (Val::Match(s, _, cases, pending), other) | (other, Val::Match(s, _, cases, pending)) => {
                // 带 pending 实参的卡住 match 不是 eta 形态（分支体经实参
                // 应用后不再等于 scrutinee）。P3：这是"不是 eta"而非"矛盾"。
                if !pending.is_empty() {
                    self.note_unify_kind(super::UnifyKind::Undecided);
                    return Err(UnifyError);
                }
                match (self.force(decl, (**s).clone()), other) {
                    (Val::Rigid(x, sp), Val::Rigid(y, sp2))
                        if x == *y && sp.is_empty() && sp2.is_empty() =>
                    {
                        let is_eta = !cases.is_empty()
                            && cases.iter().all(|(pat, body)| {
                                matches!(pat, PatternDetail::Any(..) | PatternDetail::Bind(_))
                                    && matches!(body, Tm::Var(Ix(0)))
                            });
                        if is_eta {
                            Ok(())
                        } else {
                            // 非 eta 形态：判不出相等，但不是矛盾。
                            self.note_unify_kind(super::UnifyKind::Undecided);
                            Err(UnifyError)
                        }
                    }
                    _ => {
                        self.note_unify_kind(super::UnifyKind::Undecided);
                        Err(UnifyError)
                    }
                }
            }
            _ => self.unify_no_arm(&t, &u),
        }
    }

    /// 合一**到底**（没有任何臂命中）时的原因分档。
    ///
    /// 两侧都是**规范值/规范类型头**（构造子值 / 字面量 / 和类型头 / Π / λ /
    /// U）且形态不同 ⇒ 确定不等（Absurd，分支确不可达）。同形态组合早已被
    /// 前面的臂处理，走到这里只剩不同构造子 / 异名 / 不同字面量 / icit 不匹配
    /// 等**确定**冲突；缺了 `Sum×LiteralType`、`U×Sum`、`Sum×Pi` 等组合会让
    /// "空类型的零臂 match"被误判为不可判定而拒绝（review R1）。
    ///
    /// 其余（中性头 vs 别的东西、卡住 match vs 非 eta、混合形态）⇒ 判不出来
    /// （Undecided，对齐 dpm `conv` false ⇒ `UIDK`）。
    fn unify_no_arm(&self, t: &Val, u: &Val) -> Result<(), UnifyError> {

        let definite = Self::is_canonical_head(t) && Self::is_canonical_head(u);
        if !definite {
            self.note_unify_kind(super::UnifyKind::Undecided);
        }
        Err(UnifyError)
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
        )
    }
}

#[cfg(test)]
mod deep_rename_tests {
    use super::*;

    /// README §7.6 回归钉：rename 的深链收集器（SumCase 链）在默认测试栈
    /// （约 2 MB）下迭代消化——旧递归版 1 万层会爆栈（收集器消化后 1 万层
    /// 通行）。两处测试基建之坑（非被测代码）：①输入链的 Rc 级联释放
    /// 是深递归——每层句柄保留在 keep 里（释放只递减不归零），末尾
    /// forget 泄漏；②产物 Tm 树逐层剥开（循环，每层 Box<Tm> 浅释放）。
    #[test]
    fn deep_rename_collector_under_default_stack() {
        const N: usize = 10_000;
        fn nat_sum() -> Val {
            Val::Sum(
                super::super::vspan(super::super::empty_span(SmolStr::new("Nat"))),
                std::rc::Rc::new(vec![]),
                std::rc::Rc::new(vec![
                    super::super::empty_span(SmolStr::new("zero")),
                    super::super::empty_span(SmolStr::new("succ")),
                ]),
            )
        }
        let nat = std::rc::Rc::new(nat_sum());
        let mut keep: Vec<std::rc::Rc<Val>> = Vec::with_capacity(N);
        let mut v = Val::SumCase {
            typ: std::rc::Rc::clone(&nat),
            case_name: super::super::vspan(super::super::empty_span(SmolStr::new("zero"))),
            datas: std::rc::Rc::new(vec![]),
        };
        for _ in 0..N {
            let inner = std::rc::Rc::new(v);
            keep.push(std::rc::Rc::clone(&inner));
            v = Val::SumCase {
                typ: std::rc::Rc::clone(&nat),
                case_name: super::super::vspan(super::super::empty_span(SmolStr::new("succ"))),
                datas: std::rc::Rc::new(vec![(
                    super::super::vspan(super::super::empty_span(SmolStr::new("x"))),
                    inner,
                    Icit::Expl,
                )]),
            };
        }
        let mut infer = Infer::new();
        let decl = Decls::new();
        let mut pren = PartialRenaming {
            occ: None,
            dom: Lvl(0),
            cod: Lvl(0),
            ren: std::collections::HashMap::new(),
        };
        let mut cur = infer.rename(&decl, &mut pren, v).expect("深链 rename 应成功");
        let mut depth = 0usize;
        loop {
            match cur {
                Tm::SumCase {
                    typ,
                    case_name,
                    datas,
                } => {
                    drop(typ);
                    if datas.is_empty() {
                        assert_eq!(case_name.data, "zero", "叶子应是 zero");
                        break;
                    }
                    let mut it = datas.into_iter();
                    let (_, next, _) = it.next().expect("succ 层应有 data");
                    depth += 1;
                    cur = next;
                }
                _ => panic!("深链产物应是 SumCase 链"),
            }
        }
        assert_eq!(depth, N, "剥链深度应等于构造层数");
        std::mem::forget(keep); // 泄漏给进程：避开深链的递归 Drop
    }
}
