use smol_str::SmolStr;
use std::rc::Rc;

use crate::{list::List, parser_lib::Span};

use super::{Ty, parser::syntax::Icit};

pub type Pruning = List<Option<Icit>>;

/// 词法作用域的链式表示：`Bind` 是 λ/Π 引入的变量，`Define` 是 let 绑定的变量。
/// `close_ty` 把一个开放类型按 locals 重新封口（fresh_meta 存元变量类型时用）。
///
/// L13 参考版同款：子链用 `Rc` 而不是 `Box`。`Box` 版每次 `locals.clone()`
/// 都深拷整条链（O(深度)），n 个嵌套 binder ⇒ O(n²)；`Rc` 版 clone 是 O(1)，
/// 这是深作用域路径上剩余的最大平方项。
#[derive(Debug, Clone)]
pub enum Locals {
    Here,
    Define(Rc<Locals>, Span<SmolStr>, Rc<Ty>, Rc<Tm>),
    Bind(Rc<Locals>, Span<SmolStr>, Rc<Ty>),
}

use super::Tm;

pub fn close_ty(mcl: &Locals, b: Rc<Ty>) -> Rc<Ty> {
    match mcl {
        Locals::Here => b,
        Locals::Bind(mcl, x, a) => close_ty(mcl, Tm::Pi(x.clone(), Icit::Expl, a.clone(), b.clone()).into()),
        Locals::Define(mcl, x, a, t) => {
            close_ty(mcl, Tm::Let(x.clone(), a.clone(), t.clone(), b).into())
        }
    }
}

// ============================================================================
// L13 增量：精化载体（`update_cxt`/`refresh`）用到的 `Locals` 改写入口
// ============================================================================
//
// 本章与 L12 的差异面：L13 的精化载体是 `update_cxt`/`refresh`（改写 env 槽
// 后把 `Locals` 的 binder 类型重算），L12 走 σ 显式替换（`Subst`/`VSub`/`frcs`），
// `Locals` 不需要这两个入口。调用点：`cxt.rs` 的 `update_cxt`（`update_by_cxt`）。
// 载体分叉的完整证据见 `docs/l13-copy-forward-plan-2026-11-27.md` §6.1。

use super::{Infer, Lvl, Val, Decl};

impl Locals {
    pub fn update_at(&self, x: usize, v: Rc<Tm>) -> Self {
        match self {
            Locals::Here => Locals::Here,
            Locals::Define(mcl, name, ty, tm) => if x == 0 {
                Locals::Define(mcl.clone(), name.clone(), ty.clone(), v)
            } else {
                Locals::Define(Rc::new(mcl.update_at(x - 1, v)), name.clone(), ty.clone(), tm.clone())
            },
            Locals::Bind(mcl, name, ty) => if x == 0 {
                Locals::Define(mcl.clone(), name.clone(), ty.clone(), v)
            } else {
                Locals::Bind(Rc::new(mcl.update_at(x - 1, v)), name.clone(), ty.clone())
            },
        }
    }

    /// `update_cxt` 的 `Locals` 同步：按刷新后的 env 决定每个槽仍是 binder
    /// （Rigid）还是已解（Define，存 `quote` 出来的项）。
    pub fn update_by_cxt(&self, infer: &Infer, decl: &Decl, lvl: Lvl, cxt: &List<Rc<Val>>) -> Self {
        match (self, cxt) {
            (Locals::Here, _) => Locals::Here,
            (Locals::Define(mcl, name, ty, tm), cxt) => {
                Locals::Define(Rc::new(mcl.update_by_cxt(infer, decl, lvl, &cxt.tail())), name.clone(), ty.clone(), tm.clone())
            }
            (Locals::Bind(mcl, name, ty), cxt) => {
                match cxt.head() {
                    Some(v) => match v.as_ref() {
                        Val::Rigid(_, _) => Locals::Bind(Rc::new(mcl.update_by_cxt(infer, decl, lvl, &cxt.tail())), name.clone(), ty.clone()),
                        _ => Locals::Define(
                            Rc::new(mcl.update_by_cxt(infer, decl, lvl, &cxt.tail())),
                            name.clone(),
                            ty.clone(),
                            infer.quote(decl, lvl, &Val::U(0).into()),
                        )
                    },
                    _ => panic!("Internal error: unexpected value in context"),
                }
            }
        }
    }
}
