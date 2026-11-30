//! struct_eq：结构相等快路径（不 force、不展开、不求值，budget 封顶）——
//! `EqBudget`/`struct_tm_eq`/`struct_val_eq`/`struct_env_eq`。原
//! bump_spine_iter.rs 的 "结构相等" 节，逐行搬运（2026-09-23 拆分）。
//!
//! # 本文件相对 L12 的形态（2026-11-27 复制前移，见 plan §4 P4）
//!
//! L12 的 `bump_spine_iter/struct_eq.rs` 是**全文继承**：函数骨架、budget 口径
//! （20_000，与参考版 `struct_eq` 同）、env 单趟双链迭代、各 `(tag, tag)` 臂
//! 的判定顺序都逐行照搬。差异只有**本层值/项表示的形态**（C2 载体面）：
//!
//! | L12 | L13 | 处置 |
//!|---|---|---|
//! | `XCell::VSub { val, sub }` 两条臂 | 无该单元（L13 孪生的精化载体是 `update_cxt`） | 删去（L13 参考版 `struct_eq.rs` 同款处置） |
//! | `XCell::Prim(name)` | 无该单元（prim 挂 decl 表） | 删去 |
//! | `XCell::Match { scrutinee, env, cases, pending }` | `Match { scrutinee, env, cases }`（无 pending） | 去掉 pending 比较 |
//! | `Tm::Sum(name, params, cases)` | `Tm::Sum(name, params, cases, is_trait)` | 比 `is_trait` |
//! | `Tm::SumCase { typ, case_name, datas }` | `SumCase { typ, index, datas, is_trait }` | 比 `index` + `is_trait`（构造子改名不影响结构等价） |
//! | 无 | `XCell::Nat(u64)` | 新增臂：比 `u64`（原生 Nat，L13 产品增量） |
//! | 无 | `XCell::Call { name, args, body }` | 新增臂：比名字 + 实参链 + 体 |
//! | 无 | `Tm::Call(name, args, body)` | 新增臂（同上，项层） |

use super::parser::syntax::Icit;

use super::env::{Env, env_len};
use super::spine::Spine;
use super::syntax::{PrCons, Tm, V, v_clo_of, v_lvl_of, v_meta_of, v_pi_of, v_spine_of, v_tag, v_u_of, v_xcell_of, XCell};

// 结构相等（快路径专用）：不 force、不展开、不求值，忽略 span 名。
// budget 封顶（参考版 struct_eq 的 20_000 同口径），超限按"不相等"处理
// ——快路径只会把本可判等（但求值发散）的情形提前判等，回落路径保持
// 原行为。env 的解析需要 `defs`（平坦区域）与 `spine`（链实参收集）。
// --------------------------------------------------------------------------------

const EQ_BUDGET: usize = 20_000;

struct EqBudget(usize);

impl EqBudget {
    fn spend(&mut self) -> bool {
        if self.0 == 0 {
            return false;
        }
        self.0 -= 1;
        true
    }
}

/// `AppPruning` 掩码链的槽位快照（头 = 最内层）。
fn pr_slots(p: &Option<&PrCons<'_>>) -> Vec<Option<Icit>> {
    let mut out = Vec::new();
    let mut cur = *p;
    while let Some(b) = cur {
        out.push(b.slot);
        cur = b.next;
    }
    out
}

pub(super) fn struct_tm_eq(a: &Tm<'_>, b: &Tm<'_>) -> bool {
    struct_tm_eq_go(&mut EqBudget(EQ_BUDGET), a, b)
}

pub(super) fn struct_val_eq(spine: &Spine, defs: &[V], a: V, b: V) -> bool {
    struct_val_eq_go(&mut EqBudget(EQ_BUDGET), spine, defs, a, b)
}

/// 对外入口（L12 同名面）：当前消费者只有 `struct_eq` 内部的 go 族，保留
/// 该 `pub(super)` 签名以守住 L12 的可见面（与 `struct_tm_eq`/`struct_val_eq` 同）。
#[allow(dead_code)]
pub(super) fn struct_env_eq(spine: &Spine, defs: &[V], a: Env<'_>, b: Env<'_>) -> bool {
    struct_env_eq_go(&mut EqBudget(EQ_BUDGET), spine, defs, a, b)
}

fn struct_spine_eq_go(budget: &mut EqBudget, spine: &Spine, defs: &[V], h1: usize, h2: usize) -> bool {
    if spine.spine_len(h1) != spine.spine_len(h2) {
        return false;
    }
    let mut a1: Vec<(V, Icit)> = Vec::new();
    spine.collect_args(h1, &mut a1);
    let mut a2: Vec<(V, Icit)> = Vec::new();
    spine.collect_args(h2, &mut a2);
    // 头也要同（bit-equal 或同名 Decl / 同 Obj 结构）
    if !struct_val_eq_go(budget, spine, defs, spine.spine_head(h1), spine.spine_head(h2)) {
        return false;
    }
    a1.iter()
        .zip(a2.iter())
        .all(|((x, i), (y, j))| i == j && struct_val_eq_go(budget, spine, defs, *x, *y))
}

fn struct_tm_eq_go(budget: &mut EqBudget, a: &Tm<'_>, b: &Tm<'_>) -> bool {
    if !budget.spend() {
        return false;
    }
    match (a, b) {
        (Tm::Var(x), Tm::Var(y)) => x == y,
        (Tm::Decl(x), Tm::Decl(y)) => x == y,
        (Tm::Obj(x, n), Tm::Obj(y, m)) => n == m && struct_tm_eq_go(budget, x, y),
        (Tm::App(x, xu, i), Tm::App(y, yu, j)) => {
            i == j && struct_tm_eq_go(budget, x, y) && struct_tm_eq_go(budget, xu, yu)
        }
        (Tm::Lam(_, i, x), Tm::Lam(_, j, y)) => i == j && struct_tm_eq_go(budget, x, y),
        (Tm::U(x), Tm::U(y)) => x == y,
        (Tm::Pi(_, i, xa, xb), Tm::Pi(_, j, ya, yb)) => {
            i == j && struct_tm_eq_go(budget, xa, ya) && struct_tm_eq_go(budget, xb, yb)
        }
        (Tm::Let(_, xa, xb, xc), Tm::Let(_, ya, yb, yc)) => {
            struct_tm_eq_go(budget, xa, ya)
                && struct_tm_eq_go(budget, xb, yb)
                && struct_tm_eq_go(budget, xc, yc)
        }
        (Tm::Meta(x), Tm::Meta(y)) => x == y,
        (Tm::AppPruning(x, p), Tm::AppPruning(y, q)) => {
            let (sp, sq) = (pr_slots(p), pr_slots(q));
            sp.len() == sq.len()
                && sp.iter().zip(sq.iter()).all(|(a, b)| a == b)
                && struct_tm_eq_go(budget, x, y)
        }
        (Tm::LiteralType, Tm::LiteralType) => true,
        (Tm::LiteralIntro(x), Tm::LiteralIntro(y)) => x == y,
        // L13 增量：`Sum` 多带 `is_trait`（trait 脱糖的 enum）。
        (Tm::Sum(xn, xp, _, xi), Tm::Sum(yn, yp, _, yi)) => {
            xn == yn
                && *xi == *yi
                && xp.len() == yp.len()
                && xp.iter().zip(yp.iter()).all(|(a, b)| {
                    a.icit == b.icit
                        && struct_tm_eq_go(budget, a.val, b.val)
                        && struct_tm_eq_go(budget, a.ty, b.ty)
                })
        }
        // L13 增量：`SumCase` 按构造子 **index** 标识（+ is_trait），不是名字。
        (
            Tm::SumCase {
                typ: xt,
                index: xidx,
                datas: xd,
                is_trait: xit,
            },
            Tm::SumCase {
                typ: yt,
                index: yidx,
                datas: yd,
                is_trait: yit,
            },
        ) => {
            *xidx == *yidx
                && *xit == *yit
                && struct_tm_eq_go(budget, xt, yt)
                && xd.len() == yd.len()
                && xd.iter().zip(yd.iter()).all(|(a, b)| {
                    a.icit == b.icit && struct_tm_eq_go(budget, a.val, b.val)
                })
        }
        // L13 增量：内联调用节点（`Call(name, args, body)`，icit 随实参）。
        (Tm::Call(xn, xa, xb), Tm::Call(yn, ya, yb)) => {
            xn == yn
                && xa.len() == ya.len()
                && xa.iter().zip(ya.iter()).all(|((xv, xi), (yv, yi))| {
                    *xi == *yi && struct_tm_eq_go(budget, xv, yv)
                })
                && struct_tm_eq_go(budget, xb, yb)
        }
        (Tm::Match(xs, xc), Tm::Match(ys, yc)) => {
            struct_tm_eq_go(budget, xs, ys)
                && xc.len() == yc.len()
                && xc
                    .iter()
                    .zip(yc.iter())
                    .all(|((p, xb), (q, yb))| p == q && struct_tm_eq_go(budget, xb, yb))
        }
        _ => false,
    }
}

fn struct_val_eq_go(budget: &mut EqBudget, spine: &Spine, defs: &[V], x: V, y: V) -> bool {
    if !budget.spend() {
        return false;
    }
    match (v_tag(x), v_tag(y)) {
        (0, 0) => v_lvl_of(x) == v_lvl_of(y),
        (5, 5) => v_meta_of(x) == v_meta_of(y),
        (3, 3) => v_u_of(x) == v_u_of(y),
        (6, 6) => true,
        (1, 1) => {
            let c1 = v_clo_of(x);
            let c2 = v_clo_of(y);
            c1.icit == c2.icit
                && struct_env_eq_go(budget, spine, defs, c1.env, c2.env)
                && struct_tm_eq_go(budget, c1.body, c2.body)
        }
        (4, 4) => {
            let p1 = v_pi_of(x);
            let p2 = v_pi_of(y);
            p1.icit == p2.icit
                && struct_val_eq_go(budget, spine, defs, p1.dom, p2.dom)
                && struct_env_eq_go(budget, spine, defs, p1.env, p2.env)
                && struct_tm_eq_go(budget, p1.body, p2.body)
        }
        (2, 2) => struct_spine_eq_go(budget, spine, defs, v_spine_of(x), v_spine_of(y)),
        (7, 7) => match (v_xcell_of(x), v_xcell_of(y)) {
            (XCell::Lit(a), XCell::Lit(b)) => a == b,
            // L13 增量：原生 Nat（Lean/Agda 式压缩值）。
            (XCell::Nat(a), XCell::Nat(b)) => a == b,
            (XCell::Decl { name: a }, XCell::Decl { name: b }) => a == b,
            (XCell::Obj { val: a, name: an }, XCell::Obj { val: b, name: bn }) => {
                an == bn && struct_val_eq_go(budget, spine, defs, *a, *b)
            }
            (
                XCell::Sum {
                    name: xn,
                    params: xp,
                    cases: xc,
                    is_trait: xit,
                },
                XCell::Sum {
                    name: yn,
                    params: yp,
                    cases: yc,
                    is_trait: yit,
                },
            ) => {
                xn == yn
                    && *xit == *yit
                    // L12 此处 `..` 跳过 `cases`；L13 的构造子集合参与结构（
                    // 同名的两个 Sum 若构造子表不同，判定能力必然不同）。
                    && xc.len() == yc.len()
                    && xc.iter().zip(yc.iter()).all(|(a, b)| a == b)
                    && xp.len() == yp.len()
                    && xp.iter().zip(yp.iter()).all(|(a, b)| {
                        a.icit == b.icit
                            && struct_val_eq_go(budget, spine, defs, a.val, b.val)
                            && struct_val_eq_go(budget, spine, defs, a.ty, b.ty)
                    })
            }
            (
                XCell::SumCase {
                    typ: xt,
                    index: xidx,
                    datas: xd,
                    is_trait: xit,
                },
                XCell::SumCase {
                    typ: yt,
                    index: yidx,
                    datas: yd,
                    is_trait: yit,
                },
            ) => {
                *xidx == *yidx
                    && *xit == *yit
                    && struct_val_eq_go(budget, spine, defs, *xt, *yt)
                    && xd.len() == yd.len()
                    && xd.iter().zip(yd.iter()).all(|(a, b)| {
                        a.icit == b.icit && struct_val_eq_go(budget, spine, defs, a.val, b.val)
                    })
            }
            // L13 增量：内联调用值。
            (
                XCell::Call {
                    name: xn,
                    args: xa,
                    body: xb,
                },
                XCell::Call {
                    name: yn,
                    args: ya,
                    body: yb,
                },
            ) => {
                xn == yn
                    && xa.len() == ya.len()
                    && xa.iter().zip(ya.iter()).all(|((xv, xi), (yv, yi))| {
                        *xi == *yi && struct_val_eq_go(budget, spine, defs, *xv, *yv)
                    })
                    && struct_val_eq_go(budget, spine, defs, *xb, *yb)
            }
            (
                XCell::Match {
                    scrutinee: xs,
                    env: xe,
                    cases: xc,
                },
                XCell::Match {
                    scrutinee: ys,
                    env: ye,
                    cases: yc,
                },
            ) => {
                struct_val_eq_go(budget, spine, defs, *xs, *ys)
                    && struct_env_eq_go(budget, spine, defs, *xe, *ye)
                    && xc.len() == yc.len()
                    && xc
                        .iter()
                        .zip(yc.iter())
                        .all(|((p, xb), (q, yb))| p == q && struct_tm_eq_go(budget, xb, yb))
            }
            _ => false,
        },
        _ => false,
    }
}

fn struct_env_eq_go(
    budget: &mut EqBudget,
    spine: &Spine,
    defs: &[V],
    a: Env<'_>,
    b: Env<'_>,
) -> bool {
    let la = env_len(a);
    if la != env_len(b) {
        return false;
    }
    // 单趟双链迭代（原 (0..la).all(env_nth) 对链段是 O(d²)）：槽序与
    // env_nth 一致——各自链段先走（头 = 最内层），链尽后平坦区按
    // `flat_base + flat_len - 1 - k` 倒序读。两侧链/平坦划分可以不同，
    // 各自独立切换即可（env_nth 同款优先序）。
    let mut na = a.binds;
    let mut nb = b.binds;
    let mut fa = a.flat_base + a.flat_len;
    let mut fb = b.flat_base + b.flat_len;
    for _ in 0..la {
        let va = match na {
            Some(e) => {
                let v = e.val;
                na = e.next;
                v
            }
            None => {
                fa -= 1;
                defs[fa as usize]
            }
        };
        let vb = match nb {
            Some(e) => {
                let v = e.val;
                nb = e.next;
                v
            }
            None => {
                fb -= 1;
                defs[fb as usize]
            }
        };
        if !struct_val_eq_go(budget, spine, defs, va, vb) {
            return false;
        }
    }
    true
}
