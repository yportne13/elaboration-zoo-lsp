//! quote：任务栈迭代 quote（`QJob`/`quote_iter` + `QuoteMemo` 记忆化）与
//! 原生 Nat 的项层展开（`quote_nat_chain`）。原 bump_spine_iter.rs 的
//! "quote" 节（"unify" 节标题之后的 `quote_nat_chain` 一并归属本模块），
//! 逐行搬运（2026-09-23 拆分）。

use bumpalo::Bump;
use rustc_hash::FxHashMap;
use std::cell::RefCell;

use crate::L13_namespace::eval_budget;

use super::parser::syntax::Icit;

use super::env::{env_ext, Env, PiCell};
use super::eval::{eval_iter, W};
use super::force::{force, QUOTE_NAT_TM};
use super::machine::v_u0;
use super::prim::{Decls, Mutable};
use super::spine::{MetaEntry, Spine};
use super::syntax::{
    SumDataT, SumDataV, SumParamT, SumParamV, Tm, V, XCell, lvl2ix, v_clo_of, v_lvl, v_lvl_of,
    v_meta_of, v_pi_of, v_spine_of, v_tag, v_u_of, v_xcell_of,
};
use super::unify::declb_of;
use super::PatternDetail;


// quote（任务栈迭代 + 流式右链；L09 变体）
// --------------------------------------------------------------------------------

/// quote 任务。`ChainRun` 的「断点续跑」语义见 L01/L04/L05/L06；quote 不产
/// `AppPruning`（项层洞形态，值层不存在）。L09 增量：`Obj1` / `SumAsm` /
/// `SumCaseAsm` 装配任务；`Match` 直接内联处理（分支体在"捕获 env + fresh
/// rigid 槽"下用**中性 global 视图**重求值再以真实表 quote——参考版
/// quote 的 Match 臂：avoid_recursive 克隆只作用于 eval，quote 用 self）。
pub(super) enum QJob<'a> {
    /// 引一个值（先 force）。
    Q(V, u32),
    /// done 栈顶是体，包一层 Lam（名字与 icit 随闭包携带）。
    Lam1(&'a str, Icit),
    /// done 栈顶两个（先 cod 后 dom），合一个 Pi（icit 在 PiCell 里）。
    Pi1(&'a PiCell<'a>),
    /// 先 eval（引出闭包/余定义域的体）再引。
    EvalQ(&'a Tm<'a>, Env<'a>, u32),
    /// done 栈顶两个（先 f 后 a），合一个 App（icit 随任务携带）。
    App1(Icit),
    /// 记忆化屏障：done 栈顶是刚完成的 `Q(key, level)` 结果，入表后放回。
    MemoStore(u64, u32),
    /// 流式右链：next..=end 逐层 App 自底向上；f 与 f0 同一变量 / 同一未解
    /// meta 时用共享节点，否则挂起（Q 引 f）后续跑。
    ChainRun {
        level: u32,
        next: usize,
        end: usize,
        f0: V,
        idx_node: Option<&'a Tm<'a>>,
        prev: Option<&'a Tm<'a>>,
    },
    /// done 栈顶是投影接收者的引读：包 `Tm::Obj`。
    Obj1(&'a str),
    /// done 栈顶自底向上是 (v0,t0,...)：装配 Tm::Sum（元数据取值层槽）。
    SumAsm {
        name: &'a str,
        params: &'a [SumParamV<'a>],
        cases: &'a [&'a str],
        is_trait: bool,
    },
    /// done 栈顶自底向上是 (typ, d0..)：装配 Tm::SumCase（元数据取值层槽）。
    SumCaseAsm {
        index: u32,
        datas: &'a [SumDataV<'a>],
        is_trait: bool,
    },
    /// done 栈顶自底向上是 (a0..a_{n-1}, body)：装配 `Tm::Call`（icit 取值
    /// 层 args 槽，与实参项 zip）。
    CallAsm {
        name: &'a str,
        icits: &'a [Icit],
    },
}

/// (值打包字, quote level) → 已引结果子树。icit 不进键：它随 `V` 指向的
/// 单元/槽位携带，同一打包字在同一 level 的 quote 产出（含 icit）唯一。
/// tag 7 的变体（Match/Sum/…）不进表：它们的引读依赖中性 global 视图与
/// meta 状态（参考版无 quote 记忆化，保守起见对新增值形态保持无记忆化
/// 口径）。
pub(super) type QuoteMemo<'a> = FxHashMap<(u64, u32), &'a Tm<'a>>;

/// 任务栈 quote 的引擎内部入口（machine 的 quote/quote_memo、rename/
/// unify/force 逐点调用）：原生 Nat 维持一元 succ 链展开——succ 模式匹配、
/// meta 解的项层比较等引擎内部消费方依赖该形状（参考版 `quote` 同口径）。
#[allow(clippy::too_many_arguments)]
pub(super) fn quote_iter<'a>(
    bump: &'a Bump,
    spine: &mut Spine,
    tasks: &mut Vec<QJob<'a>>,
    done: &mut Vec<&'a Tm<'a>>,
    work: &mut Vec<W<'a>>,
    vals: &mut Vec<V>,
    icits: &mut Vec<Icit>,
    defs: &mut Vec<V>,
    metas: &[MetaEntry],
    decl: &Decls<'a>,
    mutable: &RefCell<Mutable>,
    level0: u32,
    v0: V,
    mut memo: Option<&mut QuoteMemo<'a>>,
) -> &'a Tm<'a> {
    quote_go(
        bump, spine, tasks, done, work, vals, icits, defs, metas, decl, mutable, level0, v0, memo,
        false,
    )
}

/// 任务栈 quote 本体（L06 版 + LiteralType/LiteralIntro/Prim/Obj/Sum/SumCase/
/// Match 臂；L09：tag 0 的大下标直通、tag 3 带层级）。`nat_dec` = 显示口径
/// （R4 大数显示压缩）：只有 machine 的 [`Machine::quote_dec`] 传 true
/// （**该方法当前未接线**，理由见其文档——孪生 println 显示位仍走
/// `quote_iter`）；此时原生 `XCell::Nat(k)` 不展开成 k 节点 succ 链，直接产
/// 十进制 `Tm::LiteralIntro`——与 nat_to_dec prim 的 `n.to_string()` 同格式
/// 化，小数与展开后 pretty_nat 的十进制输出逐字节一致，仅原先挂死的大数域
/// 从挂死变十进制。
#[allow(clippy::too_many_arguments)]
pub(super) fn quote_go<'a>(
    bump: &'a Bump,
    spine: &mut Spine,
    tasks: &mut Vec<QJob<'a>>,
    done: &mut Vec<&'a Tm<'a>>,
    work: &mut Vec<W<'a>>,
    vals: &mut Vec<V>,
    icits: &mut Vec<Icit>,
    defs: &mut Vec<V>,
    metas: &[MetaEntry],
    decl: &Decls<'a>,
    mutable: &RefCell<Mutable>,
    level0: u32,
    v0: V,
    mut memo: Option<&mut QuoteMemo<'a>>,
    nat_dec: bool,
) -> &'a Tm<'a> {
    // tick 补点（backlog §3）：quote 此前零 tick（同 force）。
    #[cfg(feature = "sampler")]
    crate::sampler::tick();
    tasks.clear();
    done.clear();
    tasks.push(QJob::Q(v0, level0));
    while let Some(job) = tasks.pop() {
        match job {
            QJob::Q(v0, level) => {
                // 先 force（metacontext 在 quote 期间冻结，同键同结果）
                let v = force(bump, spine, defs, metas, decl, mutable, v0);
                match v_tag(v) {
                    0 => {
                        let l = v_lvl_of(v);
                        done.push(bump.alloc(Tm::Var(lvl2ix(level, l))));
                    }
                    1 => {
                        if let Some(t) = memo.as_deref_mut().and_then(|m| m.get(&(v.0, level))) {
                            done.push(*t);
                            continue;
                        }
                        let c = v_clo_of(v);
                        if memo.is_some() {
                            tasks.push(QJob::MemoStore(v.0, level));
                        }
                        let env = env_ext(bump, c.env, v_lvl(level));
                        tasks.push(QJob::Lam1(c.name, c.icit));
                        tasks.push(QJob::EvalQ(c.body, env, level + 1));
                    }
                    5 => done.push(bump.alloc(Tm::Meta(v_meta_of(v)))),
                    3 => done.push(bump.alloc(Tm::U(v_u_of(v)))),
                    // 字面量类型与字面量值（叶子，无 memo 收益）
                    6 => done.push(bump.alloc(Tm::LiteralType)),
                    7 => match v_xcell_of(v) {
                        XCell::Lit(s) => done.push(bump.alloc(Tm::LiteralIntro(s))),
                        // 卡住声明引用：原样产出 `Tm::Decl`（参考版 quote
                        // 的 Decl 臂；spine 在 tag 2 头分派处走 ChainRun）
                        XCell::Decl { name } => done.push(bump.alloc(Tm::Decl(name))),
                        // 原生 Nat → 等价的 succ/zero SumCase 链（参考版
                        // quote_nat：Nat 类型项查 decl["Nat"] 登记值并 quote，
                        // 缺失回退 U(0)——下游看到与一元链完全相同的形状）；
                        // 显示口径（nat_dec）下不建链，直接十进制字面量
                        // （nat_to_dec prim 同款格式化，不经 prim 机器）
                        XCell::Nat(k) => {
                            if nat_dec {
                                done.push(bump.alloc(Tm::LiteralIntro(bump.alloc_str(&k.to_string()))));
                                continue;
                            }
                            let nat_ty = decl.get("Nat").map(|e| e.val).unwrap_or_else(v_u0);
                            // Nat 类型项缓存（[`QUOTE_NAT_TM`]）：闭合 Sum 值
                            // 的引出项轮内恒定、与层级无关，免每次嵌套 quote
                            // + 双草稿栈。轮界 force_memo_clear 清。
                            let nat_tm: &'a Tm<'a> = match QUOTE_NAT_TM.with(|c| {
                                c.borrow().filter(|(k0, _)| *k0 == nat_ty.0).map(|(_, t)| t)
                            }) {
                                Some(t) => t,
                                None => {
                                    let t = quote_iter(
                                        bump,
                                        spine,
                                        &mut Vec::new(),
                                        &mut Vec::new(),
                                        work,
                                        vals,
                                        icits,
                                        defs,
                                        metas,
                                        decl,
                                        mutable,
                                        level,
                                        nat_ty,
                                        None,
                                    );
                                    QUOTE_NAT_TM.with(|c| {
                                        // SAFETY：'static 仅是存放口径，条目
                                        // 指向当轮 bump，轮界随
                                        // force_memo_clear 清空。
                                        *c.borrow_mut() = Some((
                                            nat_ty.0,
                                            unsafe {
                                                std::mem::transmute::<
                                                    &'a Tm<'a>,
                                                    &'static Tm<'static>,
                                                >(t)
                                            },
                                        ));
                                    });
                                    t
                                }
                            };
                            done.push(quote_nat_chain(bump, nat_tm, *k));
                        }
                        XCell::Obj { val, name } => {
                            tasks.push(QJob::Obj1(name));
                            tasks.push(QJob::Q(*val, level));
                        }
                        XCell::Sum {
                            name,
                            params,
                            cases,
                            is_trait,
                        } => {
                            let is_trait = *is_trait;
                            tasks.push(QJob::SumAsm {
                                name,
                                params,
                                cases,
                                is_trait,
                            });
                            for p in params.iter().rev() {
                                tasks.push(QJob::Q(p.ty, level));
                                tasks.push(QJob::Q(p.val, level));
                            }
                        }
                        XCell::SumCase {
                            typ,
                            index,
                            datas,
                            is_trait,
                        } => {
                            tasks.push(QJob::SumCaseAsm { index: *index, datas, is_trait: *is_trait });
                            for d in datas.iter().rev() {
                                tasks.push(QJob::Q(d.val, level));
                            }
                            tasks.push(QJob::Q(*typ, level));
                        }
                        XCell::Call { name, args, body } => {
                            // icit 与实参值成对存放；任务携带需单独的 icit 切片
                            let icits: &'a [Icit] =
                                bump.alloc_slice_fill_iter(args.iter().map(|(_, i)| *i));
                            tasks.push(QJob::CallAsm { name, icits });
                            tasks.push(QJob::Q(*body, level));
                            for &(a, _) in args.iter().rev() {
                                tasks.push(QJob::Q(a, level));
                            }
                        }
                        XCell::Match {
                            scrutinee,
                            env: menv,
                            cases,
                        } => {
                            // 分支体在"捕获 env + fresh rigid 槽"下用
                            // **simpl_decl 存根表**重新求值（每 def 条目换成
                            // `Decl(name)` 卡住值、**Sum 类型值保留**——规则见
                            // [`declb_of`]），再以**真实表** quote。
                            let declb = declb_of(bump, decl);
                            let mut qc: Vec<(PatternDetail, &'a Tm<'a>)> =
                                Vec::with_capacity(cases.len());
                            for (p, b) in cases.iter() {
                                let count = p.bind_count();
                                let mut env2 = *menv;
                                for i in 0..count {
                                    env2 = env_ext(bump, env2, v_lvl(level + i));
                                }
                                let tv = eval_iter(
                                    bump, spine, work, vals, icits, defs, metas, &declb, mutable,
                                    env2, b,
                                );
                                let q = quote_go(
                                    bump,
                                    spine,
                                    &mut Vec::new(),
                                    &mut Vec::new(),
                                    work,
                                    vals,
                                    icits,
                                    defs,
                                    metas,
                                    &declb,
                                    mutable,
                                    level + count,
                                    tv,
                                    None,
                                    nat_dec,
                                );
                                qc.push(((*p).clone(), q));
                            }
                            let cs: &'a [(PatternDetail, &'a Tm<'a>)] =
                                bump.alloc_slice_fill_iter(qc);
                            // scrutinee 用真实表（调用方的 level 下正确）
                            let sq = quote_go(
                                bump,
                                spine,
                                &mut Vec::new(),
                                &mut Vec::new(),
                                work,
                                vals,
                                icits,
                                defs,
                                metas,
                                decl,
                                mutable,
                                level,
                                *scrutinee,
                                None,
                                nat_dec,
                            );
                            done.push(bump.alloc(Tm::Match(sq, cs)));
                        }
                    },
                    4 => {
                        if let Some(t) = memo.as_deref_mut().and_then(|m| m.get(&(v.0, level))) {
                            done.push(*t);
                            continue;
                        }
                        let cell = v_pi_of(v);
                        if memo.is_some() {
                            tasks.push(QJob::MemoStore(v.0, level));
                        }
                        let env = env_ext(bump, cell.env, v_lvl(level));
                        tasks.push(QJob::Pi1(cell));
                        tasks.push(QJob::EvalQ(cell.body, env, level + 1));
                        tasks.push(QJob::Q(cell.dom, level));
                    }
                    _ => {
                        // spine 链（Rigid / Flex / Obj 头）
                        if let Some(t) = memo.as_deref_mut().and_then(|m| m.get(&(v.0, level))) {
                            done.push(*t);
                            continue;
                        }
                        if memo.is_some() {
                            tasks.push(QJob::MemoStore(v.0, level));
                        }
                        // 先拷出标量再继续（后续任务会 push spine，Vec 可能扩容）
                        let h = v_spine_of(v);
                        let (ea, len, base, top_icit) = {
                            let e = &spine.stack[h];
                            (e.a, e.len, e.base, e.icit)
                        };
                        // **Decl 头的连续右链不走快路径**（task-29）：快路径
                        // 只对 base 槽实参下 `Q`（force+quote），`next..=end`
                        // 各槽自身的实参不进 `Q`——卡住 prim 应用里「prim 从未
                        // 检查的那个实参」中的 redex 就会原样留在范式里
                        // （`(a + 0) + x`：`nat_add` 只看第 2 个实参，第 1 个
                        // 永不被 force ⇒ 孪生渲染 `{a + 0} + x`，参考版渲染
                        // `a + x`）。改走下面的通用臂：它对 `ea`（本槽实参）
                        // 与 `fval`（函数部分）都下 `Q`，与参考版 `quote_sp`
                        // 「每个 spine 项先 `quote_inner`（内含 force）」一致。
                        if len > 1
                            && base as usize + len as usize - 1 == h
                            && spine.stack[h].hk != super::spine::HK_DECL
                        {
                            // 连续右链：先引 base，再 ChainRun 自底向上扫
                            let f0 = spine.stack[base as usize].f;
                            let idx_node = match v_tag(f0) {
                                0 => {
                                    let l = v_lvl_of(f0);
                                    Some(&*bump.alloc(Tm::Var(lvl2ix(level, l))) as &Tm<'a>)
                                }
                                // flex 链头：未解 meta 立即数（已解的在
                                // force 里早已展开），共享单一 ?m 节点
                                5 => Some(&*bump.alloc(Tm::Meta(v_meta_of(f0))) as &Tm<'a>),
                                // Obj 头的链（内层值要按 level 引读）挂起走 Q
                                _ => None,
                            };
                            let base_v = spine.stack[base as usize].a;
                            tasks.push(QJob::ChainRun {
                                level,
                                next: base as usize,
                                end: h,
                                f0,
                                idx_node,
                                prev: None,
                            });
                            tasks.push(QJob::Q(base_v, level));
                        } else {
                            // 函数部分可能是「陈旧应用链」：建链后其头 meta
                            // 被解成 λ（值里的位模式不随后续求解更新）。force
                            // 单独引函数部分会停在部分应用的 λ 上，照搬 App
                            // 拼接就产出 β-redex 项（参考版整值 force 经
                            // vAppSp 一路 β，永不产出）。故函数部分 force 为
                            // 闭包时，先按 β 语义应用本槽实参、再引应用结果。
                            let fval = spine.stack[h].f;
                            let ff = force(bump, spine, defs, metas, decl, mutable, fval);
                            if v_tag(ff) == 1 {
                                let c = v_clo_of(ff);
                                let applied = {
                                    let env = env_ext(bump, c.env, ea);
                                    eval_iter(
                                        bump, spine, work, vals, icits, defs, metas, decl,
                                        mutable, env, c.body,
                                    )
                                };
                                tasks.push(QJob::Q(applied, level));
                            } else {
                                tasks.push(QJob::App1(top_icit));
                                tasks.push(QJob::Q(ea, level));
                                tasks.push(QJob::Q(fval, level));
                            }
                        }
                    }
                }
            }
            QJob::Lam1(name, icit) => {
                let body = done.pop().expect("quote 栈：Lam 缺体");
                done.push(bump.alloc(Tm::Lam(name, icit, body)));
            }
            QJob::Pi1(cell) => {
                let cod = done.pop().expect("quote 栈：Pi 缺余定义域");
                let dom = done.pop().expect("quote 栈：Pi 缺定义域");
                done.push(bump.alloc(Tm::Pi(cell.name, cell.icit, dom, cod)));
            }
            QJob::EvalQ(body, env, level) => {
                let v = eval_iter(
                    bump, spine, work, vals, icits, defs, metas, decl, mutable, env, body,
                );
                tasks.push(QJob::Q(v, level));
            }
            QJob::App1(icit) => {
                let a = done.pop().expect("quote 栈：App 缺实参");
                let f = done.pop().expect("quote 栈：App 缺函数");
                done.push(bump.alloc(Tm::App(f, a, icit)));
            }
            QJob::MemoStore(key, level) => {
                let m = memo
                    .as_deref_mut()
                    .expect("quote 栈：MemoStore 缺 memo 表");
                let t = done.pop().expect("quote 栈：MemoStore 缺结果");
                m.insert((key, level), t);
                done.push(t);
            }
            QJob::Obj1(name) => {
                let inner = done.pop().expect("quote 栈：Obj 缺接收者");
                done.push(bump.alloc(Tm::Obj(inner, name)));
            }
            QJob::SumAsm {
                name,
                params,
                cases,
                is_trait,
            } => {
                // done 槽序 = v0, t0, v1, t1, ...（先压者在底）→ 按 params
                // 逆序逐槽收进 ps 再反转，省掉 items 中转 + 二次下标拷贝
                let mut ps: Vec<SumParamT<'_>> = Vec::with_capacity(params.len());
                for p in params.iter().rev() {
                    let ty = done.pop().expect("quote 栈：Sum 缺参数");
                    let val = done.pop().expect("quote 栈：Sum 缺参数");
                    ps.push(SumParamT {
                        name: p.name,
                        val,
                        ty,
                        icit: p.icit,
                    });
                }
                ps.reverse();
                done.push(bump.alloc(Tm::Sum(
                    name,
                    bump.alloc_slice_fill_iter(ps),
                    cases,
                    is_trait,
                )));
            }
            QJob::SumCaseAsm { index, datas, is_trait } => {
                // datas 字段在 done 栈顶（typ 先压在底）：逆序 pop 落槽后
                // 反转，typ 最后 pop
                let mut ds: Vec<SumDataT<'_>> = Vec::with_capacity(datas.len());
                for d in datas.iter().rev() {
                    let val = done.pop().expect("quote 栈：SumCase 缺字段");
                    ds.push(SumDataT {
                        name: d.name,
                        val,
                        icit: d.icit,
                    });
                }
                ds.reverse();
                let typ = done.pop().expect("quote 栈：SumCase 缺 typ");
                done.push(bump.alloc(Tm::SumCase {
                    typ,
                    index,
                    datas: bump.alloc_slice_fill_iter(ds),
                    is_trait,
                }));
            }
            QJob::CallAsm { name, icits } => {
                let n = icits.len();
                // done 自底向上是 (a0, ..., a_{n-1}, body)（实参按逆序压任务，
                // 故 a0 先引、body 最后引在最顶）
                let body = done.pop().expect("quote 栈：Call 缺体");
                let mut items: Vec<&'a Tm<'a>> = Vec::with_capacity(n);
                for _ in 0..n {
                    items.push(done.pop().expect("quote 栈：Call 缺实参"));
                }
                // 逐个弹出得 a_{n-1}..a0——反转回自然序再与 icits 对齐
                // （否则 2+ 实参的卡住 Call 会实参倒序、icit 错配）
                items.reverse();
                let args: Vec<(&'a Tm<'a>, Icit)> =
                    items.into_iter().zip(icits.iter().copied()).collect();
                done.push(bump.alloc(Tm::Call(name, bump.alloc_slice_copy(&args), body)));
            }
            QJob::ChainRun {
                level,
                next,
                end,
                f0,
                idx_node,
                prev,
            } => {
                let mut prev = match prev {
                    Some(p) => {
                        // 恢复点：非平凡 f 刚引完在 done 栈顶，合掉一层
                        // （悬挂槽位 = next-1，其 icit 即本层应用的 icit）
                        let f_node = done.pop().expect("quote 栈：链缺函数头");
                        let icit = spine.stack[next - 1].icit;
                        bump.alloc(Tm::App(f_node, p, icit))
                    }
                    None => done.pop().expect("quote 栈：链缺 base"),
                };
                let mut i = next;
                loop {
                    if i > end {
                        done.push(prev);
                        break;
                    }
                    let fi = spine.stack[i].f;
                    match idx_node {
                        Some(n) if fi.0 == f0.0 => {
                            prev = bump.alloc(Tm::App(n, prev, spine.stack[i].icit));
                            i += 1;
                        }
                        _ => {
                            // 非平凡链头：挂起引 f，ChainRun 续跑。f 可能是
                            // 「陈旧应用链」（建链后头 meta 被解成 λ）：force
                            // 单独引它停在部分应用的 λ 上，恢复点照搬 App 拼
                            // 接就产出 β-redex 项（参考版整值 force 经 vAppSp
                            // 一路 β，永不产出）。故 f force 为闭包时改为引
                            // 「f 应用本槽实参」的整值，恢复点直接取该结果为
                            // 已累计项（prev:None = 弹出为初始累计，不再拼接）。
                            let ff = force(bump, spine, defs, metas, decl, mutable, fi);
                            if v_tag(ff) == 1 {
                                let arg_v = spine.stack[i].a;
                                let c = v_clo_of(ff);
                                let applied = {
                                    let env = env_ext(bump, c.env, arg_v);
                                    eval_iter(
                                        bump, spine, work, vals, icits, defs, metas, decl,
                                        mutable, env, c.body,
                                    )
                                };
                                tasks.push(QJob::ChainRun {
                                    level,
                                    next: i + 1,
                                    end,
                                    f0,
                                    idx_node,
                                    prev: None,
                                });
                                tasks.push(QJob::Q(applied, level));
                            } else {
                                tasks.push(QJob::ChainRun {
                                    level,
                                    next: i + 1,
                                    end,
                                    f0,
                                    idx_node,
                                    prev: Some(prev),
                                });
                                tasks.push(QJob::Q(fi, level));
                            }
                            break;
                        }
                    }
                }
            }
        }
    }
    done.pop().expect("quote 必须恰有一个根")
}

/// 原生 `Nat(k)` → 等价的 succ/zero `Tm::SumCase` 链（参考版 `quote_nat`：
/// `zero` = index 0 空字段；`succ^n` = n 层 index 1 单字段 `"n"`；迭代构造
/// 防深栈）。`nat_tm` 是已 quote 的 Nat 类型项。
///
/// **内存护栏**：k 是运行期值（`nat_mul 100000 100000` → 10^10），裸循环
/// 会把提交量顶到上百 GB 并拖垮主机（2026-10-07 事件 2004：121.8 GB）——
/// 先过 [`eval_budget::guard_nat_chain`]（超限立即中止，不开始分配），循环
/// 内补预算 checkpoint 让时间维度也受管。见 `eval_budget::NAT_CHAIN_LIMIT`。
pub(super) fn quote_nat_chain<'a>(bump: &'a Bump, nat_tm: &'a Tm<'a>, k: u64) -> &'a Tm<'a> {
    eval_budget::guard_nat_chain(k);
    let mut inner: &Tm<'a> =
        bump.alloc(Tm::SumCase { typ: nat_tm, index: 0, datas: &[], is_trait: false });
    // tick 补点：本循环此前零 checkpoint（同 force/quote 的历史缺口）
    let mut budget_ctr: u32 = 0;
    for _ in 0..k {
        eval_budget::tick(&mut budget_ctr);
        let datas: &'a [SumDataT<'a>] =
            bump.alloc([SumDataT { name: "n", val: inner, icit: Icit::Expl }]);
        inner = bump.alloc(Tm::SumCase { typ: nat_tm, index: 1, datas, is_trait: false });
    }
    inner
}

#[cfg(all(test, feature = "l13-twin"))]
mod task29_unchecked_redex_parity {
    //! task-29 回归钉：**卡住 prim 应用里「prim 从未检查的那个实参」中的 redex
    //! 必须被 quote 归一化**。`nat_add`/`nat_mul` 只看第 2 个实参；当它是裸
    //! rigid 变量时 prim 返回 `None`，第 1 个实参永不被 prim force ⇒ 参考版
    //! `quote_sp` 对每个 spine 项都 `quote_inner`（内含 force）会把它归约掉，
    //! 孪生侧若走「连续右链快路径」就会把 redex 原样留在范式里（曾致
    //! `(a + 0) + x` 两版 7/12、`e18` 413/222 的 NF-DIVERGE）。
    //!
    //! 放在 lib 内（而非 `tests/`）：`bench_check_nf_bounded` 与 `PRELUDE_CORE`
    //! 都是 `pub(crate)`，集成测试拿不到。
    use crate::L13_namespace::{PRELUDE_CORE, bench_check_nf_bounded, parse_prelude_files};

    fn nf_pair(src: &str) -> (u64, u64) {
        let p = parse_prelude_files(PRELUDE_CORE);
        let user = crate::L13_namespace::parser::parser_with_macros(
            &crate::L13_namespace::preprocess(src),
            PRELUDE_CORE.len() as u32,
            &p.macros,
        )
        .expect("user file must parse")
        .0;
        let mut all = p.decls.clone();
        all.extend(user);
        let b = bench_check_nf_bounded(&all, &p.nat_after);
        let mut t = super::super::Tycker::new();
        let f = t.bench_check_nf_bounded(&all, &p.nat_after);
        (b, f)
    }

    #[test]
    fn unchecked_stuck_argument_redex_is_normalized() {
        for src in [
            // 四个「redex 落在 prim 从不检查的第 1 实参」形状
            "def z_f(a: Nat, x: Nat): Nat = (a + 0) + x",
            "def z_f(a: Nat, x: Nat): Nat = (a * 0) + x",
            "def z_f(a: Nat, x: Nat): Nat = (a * 1) + x",
            "def z_f(a: Nat, x: Nat): Nat = (a * 100) + x",
            // 控制组：redex 落在**被检查**的第 2 实参（本就一致）
            "def z_f(a: Nat, x: Nat): Nat = x + (a + 0)",
            "def z_f(a: Nat, x: Nat): Nat = a + x + 5",
        ] {
            let (b, f) = nf_pair(src);
            assert_eq!(b, f, "nf parity broken for {src:?} (basic={b} fast={f})");
            assert!(b != 0, "both engines failed to check {src:?} (nf=0)");
        }
    }
}
