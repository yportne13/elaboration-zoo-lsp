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

use std::rc::Rc;

use smol_str::SmolStr;

use crate::list::List;
use super::parser::syntax::{Either, Icit, Raw};
use super::{empty_span, Cxt, Infer, UnifyError, UnifyKind, Val};

impl Infer {
    /// Iterative-deepening search over `search`.  `basic_target_limit` starts
    /// at 1 and includes the endpoint (`<=`), matching L13 canonical.rs.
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
    ) -> Result<String, UnifyError> {
        let mut basic_target_limit = 1;
        while basic_target_limit <= target_limit {
            if let Ok(s) = self.search(
                cxt,
                target,
                origin_cxt,
                origin_target,
                raw.clone(),
                depth,
                basic_target_limit,
                avoid_recurse,
            ) {
                return Ok(s);
            }
            basic_target_limit += 1;
        }
        Err(UnifyError)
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
    ) -> Result<String, UnifyError> {
        if depth == 0 || target.len() > target_limit {
            return Err(UnifyError);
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
        // names → (its type, its value from the env); then all decl entries.
        let mut candidates: Vec<(SmolStr, Val, Val)> = Vec::new();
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
                let lvl = e.0;
                let vtm = cxt
                    .env
                    .iter()
                    .nth((cxt.lvl.0 - lvl.0 - 1) as usize)
                    .cloned()
                    .unwrap_or_else(|| Val::vvar(lvl));
                candidates.push((t.clone(), e.1.clone(), vtm));
            }
        }
        for (t, e) in cxt.decl.iter() {
            if unusable(t) {
                continue;
            }
            candidates.push((t.clone(), e.ty.clone(), e.val.clone()));
        }

        for (t, v, mut vtm) in candidates {
            let mut vt = v.clone();
            let mut new_list: Vec<Val> = Vec::new();
            while let Val::Pi(_span, icit, dom, clos) = self.force(cxt.decl(), vt.clone()) {
                let new_meta = self.fresh_meta(cxt.decl(), &cxt, (*dom).clone());
                let meta = self.eval(cxt.decl(), &cxt.env, &new_meta);
                if icit == Icit::Expl {
                    new_list.push((*dom).clone());
                }
                vt = self.closure_apply(cxt.decl(), &clos, meta.clone());
                vtm = self.v_app(cxt.decl(), vtm, meta, icit);
            }
            let mut this_raw = (0..new_list.len()).fold(
                Raw::Var(empty_span(t.clone())),
                |acc, _| {
                    Raw::App(
                        Box::new(acc),
                        Box::new(Raw::Hole),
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
                .fold(List::new(), |acc, _| acc.prepend(Raw::Hole))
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
                        if let Ok(ret) = self.search(
                            &cxt,
                            &target[1..],
                            origin_cxt,
                            origin_target,
                            Rc::new(move |t| raw2.clone()(t.prepend(this_raw2.clone()))),
                            depth,
                            target_limit - 1,
                            avoid_recurse,
                        ) {
                            return Ok(ret);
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
                    if let Ok(ret) = self.search(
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
                    ) {
                        return Ok(ret);
                    }
                }
            }
        }
        Err(UnifyError)
    }
}
