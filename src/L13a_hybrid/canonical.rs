//! Canonical search (quickfix retry 专用) for L13a.
//!
//! Ported from `src/L13_namespace/canonical.rs` (the only implementation in the
//! tree).  L13a is σ-based and returns bare `Val` values instead of `Rc<Val>`;
//! the search itself is unchanged: enumerate candidate local/decl values,
//! instantiate their Π telescopes with fresh metas, then keep a candidate whose
//! type unifies with the hole and whose reconstructed `Raw` checks against the
//! original hole type (depth 5, target_limit 6 in `iddfs`).
//!
//! This only feeds the lazy quickfix closure recorded alongside an unsolved-hole
//! `Error` (see `Infer::quickfix_records`); it never changes the verdict of a
//! normal elaboration.
//!
//! Every candidate is probed speculatively: the mutable `Infer` state a probe
//! touches (meta table/undo log, budgets, observation tables, mutable globals) is
//! snapshotted per candidate and restored when the candidate branch fails.
//! Without that rollback every candidate leaked its fresh metas into the table —
//! with depth 5 / target_limit 6 combinatorics the search then grew without
//! bound even though its depth is bounded. The candidate loop is additionally
//! bounded by a probe budget (`CANONICAL_SEARCH_BUDGET`); exhaustion is a
//! distinct `SearchError::BudgetExhausted`, not a proof that the goal is
//! uninhabited.

use std::rc::Rc;

use smol_str::SmolStr;

use crate::list::List;
use rustc_hash::FxHashMap;
use super::parser::syntax::{Either, Icit, Raw};
use super::{empty_span, Cxt, Infer, UnifyKind, Val};

/// Canonical 搜索的默认候选探测预算：一次 `iddfs`（跨它反复加深的各个
/// target_limit）总共最多尝试这么多个候选。搜索空间是候选数^depth：内存
/// 已按候选回滚有界，但无解的洞若没有预算会一直搜下去（CPU 无界）。
/// 耗尽会返回 [`SearchError::BudgetExhausted`]——**不是**「无解」，只表示
/// 这个启发式没能在预算内找到候选。
pub(crate) const CANONICAL_SEARCH_BUDGET: u32 = 100_000;

/// [`Infer::iddfs`] / [`Infer::search`] 的失败档。
///
/// - `NoCandidate`：搜索空间在 depth / target_limit 内走完，未找到候选；
/// - `BudgetExhausted`：候选探测次数达到预算，提前停止。
///
/// 两者都不代表「目标类型没有 inhabitant」（搜索本来就是不完备的启发式）；
/// 但调用方可以区分「走完了」和「没走完」，不会把预算耗尽当成确定的无解。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SearchError {
    NoCandidate,
    BudgetExhausted,
}

impl Infer {
    /// Iterative-deepening search over `search`.  `basic_target_limit` starts
    /// at 1 and includes the endpoint (`<=`), matching L13 canonical.rs.
    /// 一次 `iddfs` 最多尝试 [`CANONICAL_SEARCH_BUDGET`] 个候选（跨它反复加深的
    /// 各 target_limit 合计）；耗尽返回 [`SearchError::BudgetExhausted`]。
    pub fn iddfs(
        &mut self,
        cxt: &Cxt,
        target: &[Val],
        origin_cxt: &Cxt,
        origin_target: &Val,
        raw: Rc<dyn Fn(List<Raw>) -> Raw>,
        depth: u32,
        target_limit: usize,
        avoid_recurse: &str,
    ) -> Result<String, SearchError> {
        self.iddfs_with_budget(
            cxt,
            target,
            origin_cxt,
            origin_target,
            raw,
            depth,
            target_limit,
            avoid_recurse,
            CANONICAL_SEARCH_BUDGET,
        )
    }

    /// [`Self::iddfs`] with an explicit candidate-probe budget（测试用极小预算钉住
    /// 耗尽路径，不必在 debug 下跑满默认的 100k 个候选）。
    pub(crate) fn iddfs_with_budget(
        &mut self,
        cxt: &Cxt,
        target: &[Val],
        origin_cxt: &Cxt,
        origin_target: &Val,
        raw: Rc<dyn Fn(List<Raw>) -> Raw>,
        depth: u32,
        target_limit: usize,
        avoid_recurse: &str,
        budget: u32,
    ) -> Result<String, SearchError> {
        self.canonical_search_budget.set(budget);
        let mut basic_target_limit = 1;
        while basic_target_limit <= target_limit {
            match self.search(
                cxt,
                target,
                origin_cxt,
                origin_target,
                raw.clone(),
                depth,
                basic_target_limit,
                avoid_recurse,
            ) {
                Ok(s) => return Ok(s),
                Err(SearchError::BudgetExhausted) => return Err(SearchError::BudgetExhausted),
                Err(SearchError::NoCandidate) => {}
            }
            basic_target_limit += 1;
        }
        Err(SearchError::NoCandidate)
    }

    /// One depth-first search step.  On success returns the source string of
    /// the candidate term (built through `raw`).
    pub fn search(
        &mut self,
        cxt: &Cxt,
        target: &[Val],
        origin_cxt: &Cxt,
        origin_target: &Val,
        raw: Rc<dyn Fn(List<Raw>) -> Raw>,
        depth: u32,
        target_limit: usize,
        avoid_recurse: &str,
    ) -> Result<String, SearchError> {
        if depth == 0 || target.len() > target_limit {
            return Err(SearchError::NoCandidate);
        }
        let mut typ = self.force(cxt.decl(), target[0].clone());
        let mut cxt = cxt.clone();
        let mut lamb: List<SmolStr> = List::new();
        loop {
            let (span, icit, dom, clos) = match self.force(cxt.decl(), typ.clone()) {
                Val::Pi(span, icit, dom, clos) => (span, icit, dom, clos),
                _ => break,
            };
            let lvl = cxt.lvl;
            if icit == Icit::Expl {
                lamb = lamb.prepend(span.data.clone());
            }
            cxt = cxt.bind(
                super::tmspan(&span),
                Rc::new(self.quote(cxt.decl(), cxt.lvl, (*dom).clone())),
                (*dom).clone(),
            );
            typ = self.closure_apply(cxt.decl(), &clos, Val::vvar(lvl));
        }
        // Snapshot the candidate namespace before mutating `self`: local
        // name → its type, then all decl entries' types.  The candidate's
        // *value* is not needed: the term is reconstructed from the name and
        // re-checked against `origin_target` below.  (Evaluating the value
        // here would only repeat work and run its prim side effects.)
        let mut candidates: Vec<(SmolStr, Val)> = Vec::new();
        // `_` 是 pattern 通配 / 匿名字段在 cxt.names() 里的内部 binder 名（parser
        // 把单独的 `_` 当 Hole，源码里不能拿它当变量引用）。不滤掉它，候选枚举
        // 会把 `Raw::Var(empty_span("_"))` 当作一个合法候选，搜索结果显示 "_"。
        let unusable = |t: &str| {
            t.is_empty() || t == "_" || t == "outParam" || t == avoid_recurse
        };
        for t in cxt.names().iter() {
            if unusable(t) {
                continue;
            }
            if let Some(e) = cxt.lookup_src(t) {
                candidates.push((t.clone(), e.1.clone()));
            }
        }
        for (t, e) in cxt.decl.iter() {
            if unusable(t) {
                continue;
            }
            candidates.push((t.clone(), e.ty.clone()));
        }

        for (t, v) in candidates {
            let remaining = self.canonical_search_budget.get();
            if remaining == 0 {
                return Err(SearchError::BudgetExhausted);
            }
            self.canonical_search_budget.set(remaining - 1);
            // 候选探测是投机的：失败候选的 meta / undo 记录 / 预算 / 观察表
            // / mutable_map 必须原样回滚，否则每个候选都往 `meta` 追加新槽
            // （搜索空间随候选数组合增长时内存无界），且探测的副作用/解会
            // 污染后续候选。
            let snapshot = self.canonical_probe_snapshot();
            let mut vt = v.clone();
            let mut new_list: Vec<Val> = Vec::new();
            while let Val::Pi(_span, icit, dom, clos) = self.force(cxt.decl(), vt.clone()) {
                let new_meta = self.fresh_meta(cxt.decl(), &cxt, (*dom).clone());
                let meta = self.eval(cxt.decl(), &cxt.env, &new_meta);
                if icit == Icit::Expl {
                    new_list.push((*dom).clone());
                }
                vt = self.closure_apply(cxt.decl(), &clos, meta);
            }
            let mut this_raw = (0..new_list.len()).fold(
                Raw::Var(empty_span(t.clone())),
                |acc, _| {
                    Raw::App(
                        Box::new(acc),
                        Box::new(Raw::Hole(empty_span(()))),
                        Either::Icit(Icit::Expl),
                    )
                },
            );
            for x in lamb.iter() {
                this_raw = Raw::Lam(
                    empty_span(x.clone()),
                    Either::Icit(Icit::Expl),
                    Box::new(this_raw),
                );
            }
            let raw_list = (0..(target.len() - 1))
                .fold(List::new(), |acc, _| acc.prepend(Raw::Hole(empty_span(()))))
                .prepend(this_raw.clone());
            self.meta_refuel();
            self.reset_unify_kind();
            let type_ok = self
                .unify(cxt.decl(), cxt.lvl, &cxt, vt.clone(), typ.clone(), None)
                .is_ok()
                || self.unify_kind() != UnifyKind::Absurd;
            if type_ok
                && self
                    .check(origin_cxt, raw.clone()(raw_list), origin_target.clone())
                    .is_ok()
            {
                let new_list_len = new_list.len();
                if new_list.is_empty() {
                    if !target.get(1..).map(|x| x.is_empty()).unwrap_or(true) {
                        let raw2 = raw.clone();
                        let this_raw2 = this_raw.clone();
                        let rec = self.search(
                            &cxt,
                            &target[1..],
                            origin_cxt,
                            origin_target,
                            Rc::new(move |t| raw2.clone()(t.prepend(this_raw2.clone()))),
                            depth,
                            target_limit - 1,
                            avoid_recurse,
                        );
                        match rec {
                            Ok(ret) => return Ok(ret),
                            Err(SearchError::BudgetExhausted) => {
                                self.canonical_probe_restore(snapshot);
                                return Err(SearchError::BudgetExhausted);
                            }
                            Err(SearchError::NoCandidate) => {}
                        }
                    } else {
                        return Ok(super::raw_pretty::raw_to_string(
                            &raw(List::new().prepend(this_raw)),
                        ));
                    }
                } else {
                    let mut next_targets = new_list.clone();
                    next_targets.extend_from_slice(&target[1..]);
                    let raw2 = raw.clone();
                    let this_raw2 = this_raw.clone();
                    let lamb2 = lamb.clone();
                    let t2 = t.clone();
                    let rec = self.search(
                        &cxt,
                        &next_targets,
                        origin_cxt,
                        origin_target,
                        Rc::new(move |z| {
                            raw2.clone()({
                                let (a, b) = z.split_at(new_list_len);
                                b.prepend({
                                    let ret = a.iter().fold(
                                        Raw::Var(empty_span(t2.clone())),
                                        |acc, x| {
                                            Raw::App(
                                                Box::new(acc),
                                                Box::new(x.clone()),
                                                Either::Icit(Icit::Expl),
                                            )
                                        },
                                    );
                                    lamb2.iter().fold(ret, |acc, x| {
                                        Raw::Lam(
                                            empty_span(x.clone()),
                                            Either::Icit(Icit::Expl),
                                            Box::new(acc),
                                        )
                                    })
                                })
                            })
                        }),
                        depth - 1,
                        target_limit - 1,
                        avoid_recurse,
                    );
                    match rec {
                        Ok(ret) => return Ok(ret),
                        Err(SearchError::BudgetExhausted) => {
                            self.canonical_probe_restore(snapshot);
                            return Err(SearchError::BudgetExhausted);
                        }
                        Err(SearchError::NoCandidate) => {}
                    }
                }
            }
            self.canonical_probe_restore(snapshot);
        }
        Err(SearchError::NoCandidate)
    }
}

/// `search` 一次候选探测的可回滚 `Infer` 状态快照（回溯点）。
///
/// 候选探测会给 Π 望远镜实例化 fresh meta，再走 `unify` / `check`；这些会写
/// `meta`（追加槽 + undo log）、预算计数器、观察表，`check` 内的求值还可能
/// 触发 change_mutable* 等 prim 对 `mutable_map` 的副作用。
/// 候选失败后若不回滚，每个候选都留下一批新 meta——候选数一多（depth 5 /
/// target_limit 6 的组合搜索）就无界增长；`mutable_map` 与回滚后的 meta 状态
/// 不一致时还会把已回滚的 meta 当已解来 force（曾 panic: impossible apply）。
struct CanonicalProbeSnapshot {
    meta: super::MetaSnapshot,
    mutable_map: FxHashMap<SmolStr, Val>,
    unify_fuel: u32,
    match_cmp_budget: u32,
    unify_kind: UnifyKind,
    trait_error: Option<String>,
    trait_error_span: Option<super::Span<()>>,
    out_hint: Option<(SmolStr, Val)>,
    binding_name: Option<SmolStr>,
    meta_expanding: Vec<super::MetaVar>,
    quoted_len: usize,
    hover_len: usize,
    completion_len: usize,
    inlay_len: usize,
    println_len: usize,
    check_issue_len: usize,
    failed_decls_len: usize,
    accumulated_errors_len: usize,
}

impl Infer {
    fn canonical_probe_snapshot(&self) -> CanonicalProbeSnapshot {
        CanonicalProbeSnapshot {
            meta: self.meta_snapshot(),
            mutable_map: self.mutable_map.borrow().clone(),
            unify_fuel: self.unify_fuel.get(),
            match_cmp_budget: self.match_cmp_budget.get(),
            unify_kind: self.unify_kind.get(),
            trait_error: self.trait_error.borrow().clone(),
            trait_error_span: *self.trait_error_span.borrow(),
            out_hint: self.out_hint.clone(),
            binding_name: self.binding_name.clone(),
            meta_expanding: self.meta_expanding.borrow().clone(),
            quoted_len: self.quoted.borrow().len(),
            hover_len: self.hover_table.len(),
            completion_len: self.completion_table.len(),
            inlay_len: self.inlay_hint_table.len(),
            println_len: self.println_spans.len(),
            check_issue_len: self.check_issue_lines.len(),
            failed_decls_len: self.failed_decls.len(),
            accumulated_errors_len: self.accumulated_errors.len(),
        }
    }

    fn canonical_probe_restore(&mut self, snapshot: CanonicalProbeSnapshot) {
        self.meta_restore(snapshot.meta);
        *self.mutable_map.borrow_mut() = snapshot.mutable_map;
        self.unify_fuel.set(snapshot.unify_fuel);
        self.match_cmp_budget.set(snapshot.match_cmp_budget);
        self.unify_kind.set(snapshot.unify_kind);
        *self.trait_error.borrow_mut() = snapshot.trait_error;
        *self.trait_error_span.borrow_mut() = snapshot.trait_error_span;
        self.out_hint = snapshot.out_hint;
        self.binding_name = snapshot.binding_name;
        *self.meta_expanding.borrow_mut() = snapshot.meta_expanding;
        self.quoted.borrow_mut().truncate(snapshot.quoted_len);
        self.hover_table.truncate(snapshot.hover_len);
        self.completion_table.truncate(snapshot.completion_len);
        self.inlay_hint_table.truncate(snapshot.inlay_len);
        self.println_spans.truncate(snapshot.println_len);
        self.check_issue_lines.truncate(snapshot.check_issue_len);
        self.failed_decls.truncate(snapshot.failed_decls_len);
        self.accumulated_errors.truncate(snapshot.accumulated_errors_len);
    }
}
