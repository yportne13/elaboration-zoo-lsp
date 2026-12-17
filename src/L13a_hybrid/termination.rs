//! L13a 终止性检查（大小变化终止 / size-change termination）。
//!
//! 设计目标：对单个 `def` 的所有自调用做**健全**的静态证明（不靠名字白名单、
//! 不靠未经验证的“模式变量即可”启发式）。语言无前向引用＝无互递归，所以
//! 一个 def 的自调用集合就是全部递归边。
//!
//! ## 判据
//!
//! 为每个 def 参数建一个「模式节点」，其大小 `|v|` 取构造子节点计数：
//! 构造子值 `C(f1..fk)` 的大小 = `1 + Σ |fi|`；模式匹配 `C` 的每个字段节点
//! 严格小于父节点 1（父到子边 cost=1），同一值的重锚边 cost=0。对每个自调用
//! `f a1..an`，矩阵 M 的第 r 行第 c 列记录 `|a_r|` 相对第 c 个形参的大小关系：
//! `≤` / `<` / 未知（缺失）。每个条目由实参的节点锚点沿父链求出；构造子应用
//! 只有在能重建某个已解构模式节点（逐字段不大于该节点字段）时才获得锚点——
//! 这样 `ofNat a`（x 匹配 ofNat(succ a)）是严格更小，而 `succ k` 重建当前
//! 被匹配值只是 `≤`，`succ (succ k)` 则无锚点。
//!
//! 因语言只有直接自递归，闭包只需对 def 自己的调用矩阵做传递组合。按
//! size-change termination 定理（Lee–Jones–Ben-Amram）：所有调用矩阵的
//! 组合闭包中，每个幂等矩阵的对角线必须至少有一个 `<`（严格递减）。满足
//! 则每条无限调用序列都会使某个自然数度量无限下降，矛盾；不满足则报
//! `cannot prove termination of recursive call to 'f'`。`let` 别名沿用值锚点；
//! 字段投影 `Obj` 与未匹配的计算值目前没有锚点（保守拒绝，见 README 边界）。
//!
//! 预算：闭包矩阵数上限 `MAX_MATRICES`（防组合爆炸；耗尽按无法证明拒绝）。

use rustc_hash::FxHashSet;

use super::{Decls, Icit, PatternDetail, Tm, Val};

type NodeId = usize;
type Rel = u8; // 0 = 未知/缺失，1 = ≤，2 = <

const REL_NONE: Rel = 0;
const REL_LE: Rel = 1;
const REL_LT: Rel = 2;

/// 组合闭包中同时保留的矩阵数上限。矩阵是稀疏的 n×n 关系表，正常递归函数只有
/// 少量自调用；超过上限说明调用矩阵组合爆炸，按「无法证明终止」保守拒绝。
const MAX_MATRICES: usize = 4096;

/// 单个节点的父链深度上限（防意外环；节点只指向更早创建的节点，正常不会触发）。
const MAX_CHAIN: usize = 1_000_000;

/// 模式节点：一个抽象值在结构大小上的身份。
#[derive(Clone)]
struct Node {
    /// `|node| ≤ |parent| - cost`（cost 0 = 同一值重锚；1 = 构造子字段）。
    parent: Option<(NodeId, u32)>,
    /// 若这个节点被某个 `Con` 模式解构过：按构造子字段顺序的子节点。
    /// `None` = 形状未知（参数、通配字段、绑定变量）；`Some(vec![])` = 已确认无字段。
    shape: Option<Vec<NodeId>>,
}

/// 项的抽象值：若有锚点 `(node, dist)`，则 `|term| ≤ |node| - dist`。
/// 无锚点 = 无法给出结构大小上界（计算值 / 投影 / 函数结果等）。
#[derive(Clone)]
struct Prov {
    anchor: Option<(NodeId, u32)>,
}

/// 一个表达式值的构造子形状（仅在对 `match` 的 scrutinee 做抽象时按需构建）：
/// 直接字段的抽象值/形状。用来把模式匹配出的字段锚回 scrutee 的构造子实参
/// （如 `match (a, b) { case (cons(..), cons(..)) => ... }` 中 `arest`/`brest`
/// 仍下落到参数 `a`/`b`）。
#[derive(Clone)]
struct CtorShape {
    fields: Vec<(Prov, Option<CtorShape>)>,
}

impl Prov {
    fn unknown() -> Self {
        Prov { anchor: None }
    }

    fn at(node: NodeId) -> Self {
        Prov { anchor: Some((node, 0)) }
    }
}

struct Checker<'a> {
    decls: &'a Decls,
    self_key: &'a str,
    /// def 形参个数（含隐式；与 `Tm` 参数 λ 链前 n 层一一对应）。
    n_params: usize,
    /// 参数根节点（id 0..n_params），用于读回实参与形参的大小关系。
    param_nodes: Vec<NodeId>,
    nodes: Vec<Node>,
    /// 当前层环境的抽象值（下标 = de Bruijn 层号）。
    env: Vec<Prov>,
    /// 每个自调用的 n×n 大小变化矩阵（row=被调实参，col=调用方形参）。
    calls: Vec<Vec<Rel>>,
}

/// 无参 `def f: A -> B = x => ...`：前导显式 λ 是结构根（与 L13 `leading_lam_arity`
/// 同口径）。仅在 `params` 为空时由调用方启用。
pub(crate) fn leading_lam_arity(t: &Tm) -> usize {
    let mut n = 0;
    let mut cur = t;
    while let Tm::Lam(_, i, b) = cur {
        if !matches!(i, Icit::Expl) {
            break;
        }
        n += 1;
        cur = b.as_ref();
    }
    n
}

/// 对 `body` 做终止性检查；`Err(())` = 存在无法证明终止的自调用。
pub(crate) fn check_def_termination(
    decls: &Decls,
    self_key: &str,
    n_params: usize,
    body: &Tm,
) -> Result<(), ()> {
    // 绝大多数 def 不递归：一次轻量引用扫描直接放行，不建节点/不做抽象解释。
    // `tm_refs_decl` 深度 >64 保守返回 true（仅导致多跑一次完整走查，不误放）。
    if !super::tm_refs_decl(body, self_key, 0) {
        return Ok(());
    }
    let mut ck = Checker {
        decls,
        self_key,
        n_params,
        param_nodes: (0..n_params).collect(),
        nodes: (0..n_params)
            .map(|_| Node { parent: None, shape: None })
            .collect(),
        env: Vec::new(),
        calls: Vec::new(),
    };
    ck.walk(body, 0)?;
    ck.check_sct()
}

impl<'a> Checker<'a> {
    /// 目标节点偏离量：`Some(d)` 表示 `|term| ≤ |target| - d`。
    fn deficit(&self, prov: &Prov, target: NodeId) -> Option<u32> {
        let (start, start_cost) = prov.anchor?;
        let mut cur = start;
        let mut cost = start_cost;
        let mut steps = 0usize;
        loop {
            if cur == target {
                return Some(cost);
            }
            let Some((p, c)) = self.nodes.get(cur).and_then(|n| n.parent) else {
                return None;
            };
            cost = cost.saturating_add(c);
            cur = p;
            steps += 1;
            if steps > MAX_CHAIN {
                return None;
            }
        }
    }

    /// 从锚点沿父链走到各参数根节点的总代价（用于多候选时择优）。
    fn cost_to_params(&self, prov: &Prov) -> Vec<Option<u32>> {
        self.param_nodes
            .iter()
            .map(|&p| self.deficit(prov, p))
            .collect()
    }

    /// 构造子绑定器总数与数据字段数：decl 值体为 λ* → `SumCase{datas}`，
    /// 总绑定器 = 枚举隐式参数 λ 数 + datas.len()（字段数）。非构造子返回 `None`。
    fn ctor_info(&self, key: &str) -> Option<(usize, usize)> {
        let e = self.decls.get(key)?;
        if e.prim.is_some() {
            return None;
        }
        fn from_val(v: &Val) -> Option<(usize, usize)> {
            match v {
                Val::SumCase { datas, .. } => Some((0, datas.len())),
                Val::Lam(_, _, clos) => {
                    let (lams, arity) = from_tm(&clos.1)?;
                    Some((lams + 1, arity))
                }
                _ => None,
            }
        }
        fn from_tm(t: &Tm) -> Option<(usize, usize)> {
            match t {
                Tm::Lam(_, _, b) => {
                    let (lams, arity) = from_tm(b)?;
                    Some((lams + 1, arity))
                }
                Tm::SumCase { datas, .. } => Some((0, datas.len())),
                _ => None,
            }
        }
        from_val(&e.val)
    }

    /// 构造子应用的抽象值：忽略前面的枚举隐式参数，取末尾 `arity` 个实参作字段；
    /// 若某个已解构模式节点的字段数相同且逐字段被实参支配，则重建出该节点的
    /// 大小上界（严格量 = 各字段严格量之和）。
    fn ctor_prov(&self, arity: usize, arg_provs: &[Prov]) -> Prov {
        if arg_provs.len() < arity {
            return Prov::unknown();
        }
        let fields = &arg_provs[arg_provs.len() - arity..];
        let mut best: Option<(i64, Prov)> = None;
        for (nid, node) in self.nodes.iter().enumerate() {
            let Some(children) = &node.shape else { continue };
            if children.len() != arity {
                continue;
            }
            let mut total: u32 = 0;
            let mut ok = true;
            for (a, &c) in fields.iter().zip(children.iter()) {
                match self.deficit(a, c) {
                    Some(d) => total = total.saturating_add(d),
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                continue;
            }
            let prov = Prov { anchor: Some((nid, total)) };
            let costs = self.cost_to_params(&prov);
            let score: i64 = costs
                .iter()
                .map(|c| match c {
                    Some(d) => *d as i64,
                    None => 0,
                })
                .sum();
            if best.as_ref().map_or(true, |(s, _)| score > *s) {
                best = Some((score, prov));
            }
        }
        best.map_or_else(Prov::unknown, |(_, p)| p)
    }

    /// 生成一个模式根节点：父链指向 scrutinee 的锚点（cost = 原 dist；同一值重锚）。
    fn new_root_node(&mut self, scrut: &Prov) -> NodeId {
        let id = self.nodes.len();
        self.nodes.push(Node {
            parent: scrut.anchor,
            shape: None,
        });
        id
    }

    /// 为已解构的 Con 节点建子节点并返回各字段槽；同时把父节点形状登记为字段表。
    /// 槽序与 `pattern_match::Compiler::walk_con` / `PatternDetail::bind_count`
    /// 一致：Con 自己一个 head 槽，随后每个字段子模式按声明序（嵌套 Con 递归）。
    ///
    /// `known` 是 scrutinee 表达式本身若是饱和构造子应用时的实参抽象：对应字段
    /// 子节点直接挂到实参锚点（而不是只能挂父节点 -1），这样 `match (a, b)` 里
    /// 解构出的 `arest`/`brest` 仍严格小于参数 `a`/`b`；字段实参无锚点时仍可
    /// 退回「字段严格小于被匹配的构造子值」的父边。
    fn bind_children(
        &mut self,
        parent: NodeId,
        subs: &[PatternDetail],
        known: Option<&CtorShape>,
        slots: &mut Vec<Prov>,
    ) {
        let known_fields: Option<&[(Prov, Option<CtorShape>)]> =
            known.map(|s| s.fields.as_slice()).filter(|fs| fs.len() == subs.len());
        let mut child_ids = Vec::with_capacity(subs.len());
        for (i, sub) in subs.iter().enumerate() {
            let (field_anchor, field_shape) = match known_fields {
                Some(fs) => (fs[i].0.anchor, fs[i].1.as_ref()),
                None => (None, None),
            };
            let link = field_anchor.unwrap_or((parent, 1));
            let cid = self.nodes.len();
            self.nodes.push(Node {
                parent: Some(link),
                shape: None,
            });
            child_ids.push(cid);
            match sub {
                PatternDetail::Any(_) | PatternDetail::Bind(_) => {
                    slots.push(Prov::at(cid));
                }
                PatternDetail::Con(_, subsubs) => {
                    slots.push(Prov::at(cid));
                    self.bind_children(cid, subsubs, field_shape, slots);
                }
            }
        }
        self.nodes[parent].shape = Some(child_ids);
    }

    /// 模式绑定的全部槽（顺序 = 运行时 prepend / 编译期 cxt.bind 顺序）。
    fn bind_pattern(
        &mut self,
        pat: &PatternDetail,
        scrut: &Prov,
        scrut_shape: Option<&CtorShape>,
        slots: &mut Vec<Prov>,
    ) {
        match pat {
            PatternDetail::Any(_) | PatternDetail::Bind(_) => {
                slots.push(scrut.clone());
            }
            PatternDetail::Con(_, subs) => {
                let nid = self.new_root_node(scrut);
                slots.push(Prov::at(nid));
                self.bind_children(nid, subs, scrut_shape, slots);
            }
        }
    }

    fn record_call(&mut self, arg_provs: &[Prov]) -> Result<(), ()> {
        let n = self.n_params;
        if n == 0 || arg_provs.len() < n {
            return Err(());
        }
        let mut m = vec![REL_NONE; n * n];
        for r in 0..n {
            for c in 0..n {
                m[r * n + c] = match self.deficit(&arg_provs[r], self.param_nodes[c]) {
                    Some(0) => REL_LE,
                    Some(_) => REL_LT,
                    None => REL_NONE,
                };
            }
        }
        self.calls.push(m);
        Ok(())
    }

    fn walk(&mut self, t: &Tm, lvl: usize) -> Result<Prov, ()> {
        Ok(self.walk_inner(t, lvl, false)?.0)
    }

    /// 走查一项并求抽象值。`want_shape` 只在 `match` 的 scrutinee 处为真：
    /// 额外返回该项若是饱和构造子应用时的直接字段抽象（用于把模式字段锚到
    /// 构造子实参）。普通表达式不收取形状，避免为每个构造子分配 Vec。
    fn walk_inner(
        &mut self,
        t: &Tm,
        lvl: usize,
        want_shape: bool,
    ) -> Result<(Prov, Option<CtorShape>), ()> {
        match t {
            Tm::Var(ix) => {
                let i = lvl.wrapping_sub(1).wrapping_sub(ix.0 as usize);
                if (ix.0 as usize) < lvl {
                    Ok((self.env.get(i).cloned().unwrap_or_else(Prov::unknown), None))
                } else {
                    Ok((Prov::unknown(), None))
                }
            }
            Tm::Decl(key) => {
                if key.as_str() == self.self_key {
                    // 裸自引用（零参自调用 / 把自身当值传 / 部分应用）。
                    return Err(());
                }
                if let Some((total, arity)) = self.ctor_info(key) {
                    let saturated = total == 0;
                    let prov = if saturated {
                        self.ctor_prov(arity, &[])
                    } else {
                        Prov::unknown()
                    };
                    let shape = if want_shape && saturated && arity == 0 {
                        Some(CtorShape { fields: Vec::new() })
                    } else {
                        None
                    };
                    Ok((prov, shape))
                } else {
                    Ok((Prov::unknown(), None))
                }
            }
            Tm::App(..) => {
                let mut args: Vec<(&Tm, Icit)> = Vec::new();
                let mut cur = t;
                while let Tm::App(f, a, i) = cur {
                    args.push((a.as_ref(), *i));
                    cur = f.as_ref();
                }
                args.reverse();
                if let Tm::Decl(key) = cur {
                    if key.as_str() == self.self_key {
                        // 自调用：实参逐个走查（内部还可嵌套自调用），再记矩阵。
                        let mut provs = Vec::with_capacity(args.len());
                        for (a, _) in &args {
                            provs.push(self.walk(a, lvl)?);
                        }
                        self.record_call(&provs)?;
                        return Ok((Prov::unknown(), None));
                    }
                }
                self.walk_inner(cur, lvl, false)?;
                let mut outs: Vec<(Prov, Option<CtorShape>)> = Vec::with_capacity(args.len());
                for (a, _) in &args {
                    outs.push(self.walk_inner(a, lvl, want_shape)?);
                }
                if let Tm::Decl(key) = cur {
                    if let Some((total, arity)) = self.ctor_info(key) {
                        // 只有饱和构造子应用才是数据值；部分应用（构造子当函数值）没有
                        // 结构大小锚点，也不能把尾部隐式实参误当字段。
                        if outs.len() == total {
                            let provs: Vec<Prov> = outs.iter().map(|(p, _)| p.clone()).collect();
                            let prov = self.ctor_prov(arity, &provs);
                            let shape = if want_shape {
                                Some(CtorShape {
                                    fields: outs[outs.len() - arity..].to_vec(),
                                })
                            } else {
                                None
                            };
                            return Ok((prov, shape));
                        }
                        return Ok((Prov::unknown(), None));
                    }
                }
                Ok((Prov::unknown(), None))
            }
            Tm::Lam(_, _, body) => {
                let slot = if lvl < self.n_params {
                    Prov::at(self.param_nodes[lvl])
                } else {
                    Prov::unknown()
                };
                self.env.push(slot);
                let r = self.walk_inner(body, lvl + 1, false);
                self.env.pop();
                r?;
                Ok((Prov::unknown(), None))
            }
            Tm::Pi(_, _, a, b) => {
                self.walk(a, lvl)?;
                self.env.push(Prov::unknown());
                let r = self.walk_inner(b, lvl + 1, false);
                self.env.pop();
                r?;
                Ok((Prov::unknown(), None))
            }
            Tm::Let(_, ty, val, body) => {
                self.walk(ty, lvl)?;
                let vp = self.walk(val, lvl)?;
                self.env.push(vp);
                let r = self.walk_inner(body, lvl + 1, false);
                self.env.pop();
                r?;
                Ok((Prov::unknown(), None))
            }
            Tm::Match(scrut, cases) => {
                let (scrut_prov, scrut_shape) = self.walk_inner(scrut, lvl, true)?;
                let base_env = self.env.len();
                let base_nodes = self.nodes.len();
                for (pat, body) in cases {
                    self.env.truncate(base_env);
                    self.nodes.truncate(base_nodes);
                    let mut slots = Vec::with_capacity(pat.bind_count() as usize);
                    self.bind_pattern(pat, &scrut_prov, scrut_shape.as_ref(), &mut slots);
                    let count = slots.len();
                    self.env.extend(slots);
                    let r = self.walk_inner(body, lvl + count, false);
                    self.env.truncate(base_env);
                    if let Err(e) = r {
                        self.nodes.truncate(base_nodes);
                        return Err(e);
                    }
                }
                self.nodes.truncate(base_nodes);
                Ok((Prov::unknown(), None))
            }
            Tm::U(_)
            | Tm::Meta(_)
            | Tm::LiteralType
            | Tm::LiteralIntro(_)
            | Tm::Prim(_) => Ok((Prov::unknown(), None)),
            Tm::AppPruning(h, _) => {
                self.walk(h, lvl)?;
                Ok((Prov::unknown(), None))
            }
            Tm::Sum(_, params, _) => {
                for (_, v, ty, _) in params {
                    self.walk(v, lvl)?;
                    self.walk(ty, lvl)?;
                }
                Ok((Prov::unknown(), None))
            }
            Tm::SumCase { typ, datas, .. } => {
                self.walk(typ, lvl)?;
                let mut outs: Vec<(Prov, Option<CtorShape>)> = Vec::with_capacity(datas.len());
                for (_, v, _) in datas {
                    outs.push(self.walk_inner(v, lvl, want_shape)?);
                }
                let provs: Vec<Prov> = outs.iter().map(|(p, _)| p.clone()).collect();
                let prov = self.ctor_prov(datas.len(), &provs);
                let shape = if want_shape {
                    Some(CtorShape { fields: outs })
                } else {
                    None
                };
                Ok((prov, shape))
            }
            Tm::Obj(h, _) => {
                // 字段投影可能落到类型索引参数（非数据字段），不能当严格子项；保守无锚点。
                self.walk(h, lvl)?;
                Ok((Prov::unknown(), None))
            }
        }
    }
    /// 大小变化终止（SCT）：组合闭包中每个幂等矩阵的某条对角线必须是 `<`。
    fn check_sct(&self) -> Result<(), ()> {
        let n = self.n_params;
        if self.calls.is_empty() {
            return Ok(());
        }
        if n == 0 {
            return Err(());
        }
        let mut set: Vec<Vec<Rel>> = Vec::new();
        let mut seen: FxHashSet<Vec<Rel>> = FxHashSet::default();
        for m in &self.calls {
            if seen.insert(m.clone()) {
                set.push(m.clone());
            }
        }
        let mut idx = 0usize;
        while idx < set.len() {
            let m = set[idx].clone();
            idx += 1;
            let mm = compose(&m, &m, n);
            if mm == m {
                let strict_diag = (0..n).any(|k| m[k * n + k] == REL_LT);
                if !strict_diag {
                    return Err(());
                }
            }
            let snapshot = set.len();
            for j in 0..snapshot {
                let other = set[j].clone();
                for c in [compose(&m, &other, n), compose(&other, &m, n)] {
                    if seen.insert(c.clone()) {
                        set.push(c.clone());
                        if set.len() > MAX_MATRICES {
                            return Err(());
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// 矩阵组合：`left` 的实参行经 `right` 的中间形参列传递；任一环节严格即严格。
fn compose(left: &[Rel], right: &[Rel], n: usize) -> Vec<Rel> {
    let mut out = vec![REL_NONE; n * n];
    for r in 0..n {
        for k in 0..n {
            let a = left[r * n + k];
            if a == REL_NONE {
                continue;
            }
            for c in 0..n {
                let b = right[k * n + c];
                if b == REL_NONE {
                    continue;
                }
                let rel = if a == REL_LT || b == REL_LT { REL_LT } else { REL_LE };
                let slot = &mut out[r * n + c];
                if rel > *slot {
                    *slot = rel;
                }
            }
        }
    }
    out
}
