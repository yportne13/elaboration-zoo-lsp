//! spine：扁平中性栈（`Spine`/`Entry`/链头种类 `HK_*`）与 metacontext
//! （`MetaEntry`/`meta_val_of`）。原 bump_spine_iter.rs 的 "spine 栈" 与
//! "metacontext" 两节，逐行搬运（2026-09-23 拆分）。
//!
//! L13 增量（见文件末尾 `L13 增量` 两节）：`HK_FLEX` 链头档（force 的未解
//! meta 链 O(1) 判定）、meta 创建时刻快照 `MetaSnap`（trait 求解用创建处
//! 上下文）、以及就地写的撤销日志 `journal_meta` 族。

use super::parser::syntax::Icit;

use super::syntax::{V, v_meta, v_meta_of, v_spine, v_spine_of, v_tag, v_xcell_of, XCell};

// spine 栈（扁平中性）
// --------------------------------------------------------------------------------

/// 链头种类（`Entry.hk`）：push 时随函数侧传播，O(1) 判定链头是 Decl /
/// Prim / Obj（force 的三分派）还是其它（Rigid/Flex/Lit——直接中性）。
pub(super) const HK_OTHER: u8 = 0;
pub(super) const HK_DECL: u8 = 1;
// L12 的 `HK_PRIM`（builtin 体单元 `XCell::Prim` 的链头档）在 L13 无消费者
// （prim 挂 decl 表），但保留条目以守住 L12 的常量面（见账本 identical 口径）。
#[allow(dead_code)]
pub(super) const HK_PRIM: u8 = 2;
pub(super) const HK_OBJ: u8 = 3;

// ---- L13 增量 1：`HK_FLEX` 链头档 -------------------------------------------
//
// L12 的 force 只对 Decl/Prim/Obj 三档做顶端槽快判，Flex 头靠 `spine_head`
// 走底；L13 的 force 把「未解 meta 头 + 链」也并入顶端槽快判（每次中性应用
// 省一趟走底）。L13 的 prim 挂在 decl 表、**没有** `XCell::Prim` 单元，故
// `HK_PRIM` 只在 `XCell` 匹配里用不到——常量保留以守住 L12 的调用面形状。
pub(super) const HK_FLEX: u8 = 4;

/// spine 栈槽：一次中性应用（icit 随槽携带）。`len`/`base` 支撑流式右链
/// quote；`hk` 记录链头种类（push 时随函数侧传播）。
pub(super) struct Entry {
    pub(super) f: V,
    pub(super) a: V,
    pub(super) icit: Icit,
    pub(super) len: u32,
    pub(super) base: u32,
    pub(super) hk: u8,
}

/// 求值机持有的扁平中性栈（只增不减，槽位下标即句柄）。
pub(crate) struct Spine {
    pub(super) stack: Vec<Entry>,
}

impl Spine {
    /// 中性应用 `f a`（icit i）压栈，返回句柄值。`hk` 随函数侧传播：
    /// 裸 XCell 直查种类，既有链延伸保持原种类。
    #[inline]
    pub(super) fn push(&mut self, f: V, a: V, icit: Icit) -> V {
        let idx = self.stack.len();
        let hk = match v_tag(f) {
            5 => HK_FLEX,
            7 => match v_xcell_of(f) {
                XCell::Obj { .. } => HK_OBJ,
                XCell::Decl { .. } => HK_DECL,
                _ => HK_OTHER,
            },
            2 => self.stack[v_spine_of(f)].hk,
            _ => HK_OTHER,
        };
        let (len, base) = if v_tag(a) == 2 {
            let prev = &self.stack[v_spine_of(a)];
            (prev.len + 1, prev.base)
        } else {
            (1, idx as u32)
        };
        self.stack.push(Entry {
            f,
            a,
            icit,
            len,
            base,
            hk,
        });
        v_spine(idx)
    }

    /// 沿 `f` 指针走到链的最底层头（f 指针严格指向更早的槽位，必终止）。
    #[inline]
    pub(super) fn spine_head(&self, h: usize) -> V {
        let mut cur = h;
        loop {
            let f = self.stack[cur].f;
            if v_tag(f) == 2 {
                cur = v_spine_of(f);
            } else {
                return f;
            }
        }
    }

    /// 收集链的**引用语义实参**（逆应用序：先 `h.a` 再沿 `f` 下行）。
    #[inline]
    pub(super) fn collect_args(&self, h: usize, out: &mut Vec<(V, Icit)>) {
        let mut cur = h;
        loop {
            let e = &self.stack[cur];
            out.push((e.a, e.icit));
            if v_tag(e.f) == 2 {
                cur = v_spine_of(e.f);
            } else {
                return;
            }
        }
    }

    /// 链长（元数预检：长度失配 / 元数不足时不收集、零分配）。
    #[inline]
    pub(super) fn spine_len(&self, h: usize) -> usize {
        let mut cur = h;
        let mut n = 1;
        loop {
            let e = &self.stack[cur];
            if v_tag(e.f) == 2 {
                cur = v_spine_of(e.f);
                n += 1;
            } else {
                return n;
            }
        }
    }

    /// force 后的未解 flex 探测：`tag 5`（空 spine）或 spine 头是 `Meta`。
    /// 返回 meta 号并把逆应用序实参（带 icit）收进 `out`。要求调用方先 force。
    pub(super) fn flex_of(&self, v: V, out: &mut Vec<(V, Icit)>) -> Option<u32> {
        match v_tag(v) {
            5 => Some(v_meta_of(v)),
            2 => {
                let h = v_spine_of(v);
                // L13 增量：顶端槽的 `hk` 直接给出分派（L12 此处走 `spine_head`）
                if self.stack[h].hk != HK_FLEX {
                    return None;
                }
                let hd = self.spine_head(h);
                self.collect_args(h, out);
                Some(v_meta_of(hd))
            }
            _ => None,
        }
    }
}

/// 值侧头种类判定（裸单元直查；链查顶端槽的 `hk` 标志，O(1)）。
#[inline]
pub(super) fn head_kind(spine: &Spine, v: V) -> u8 {
    match v_tag(v) {
        // L13 增量：Flex 立即数（L12 的 `_ => HK_OTHER` 把它归入其它）
        5 => HK_FLEX,
        7 => match v_xcell_of(v) {
            XCell::Obj { .. } => HK_OBJ,
            XCell::Decl { .. } => HK_DECL,
            _ => HK_OTHER,
        },
        2 => spine.stack[v_spine_of(v)].hk,
        _ => HK_OTHER,
    }
}

/// 链（或裸单元）是否 Obj 头——unify 的位相等捷径对它关闭（`(Obj, Obj)`
/// 走专门合同臂比较接收者 + 实参；捷径关闭使同单元也进专臂而非字面放行）。
#[inline]
pub(super) fn is_objheaded(spine: &Spine, v: V) -> bool {
    head_kind(spine, v) == HK_OBJ
}

/// 取链（或裸单元）头的 Decl 名（调用方已判定头种类）。
///
/// L13 增量：L12 的 `xcell_head_name` 同时认 `XCell::Prim`（builtin 体单元）；
/// 本层 prim 挂 decl 表、无该单元，故只认 Decl，其余 `unreachable!`。
#[inline]
pub(super) fn xcell_head_name<'a>(spine: &Spine, v: V) -> &'a str {
    let head = if v_tag(v) == 7 {
        v
    } else {
        spine.spine_head(v_spine_of(v))
    };
    match v_xcell_of(head) {
        XCell::Decl { name } => name,
        _ => unreachable!("头名只对 Decl 链取（L13 无 Prim 单元）"),
    }
}

/// 值是否 Flex（裸未解 meta 立即数或 meta 头的链）。unify 的 pm 特化臂
/// 要求另一侧"非 Flex"（交给 Flex 规则 meta := 值）。
#[inline]
pub(super) fn is_flex(spine: &Spine, v: V) -> bool {
    match v_tag(v) {
        5 => true,
        // L13 增量：顶端槽快判（L12 此处用 `v_tag(spine.spine_head(..)) == 5`）
        2 => spine.stack[v_spine_of(v)].hk == HK_FLEX,
        _ => false,
    }
}

// metacontext
// --------------------------------------------------------------------------------

/// metacontext 条目（与参考版同构）：**类型一律保留**（pruning 检查与
/// `lams` 都要读），解是 bump 内的打包值。Clone 供 flex_flex 的快照回滚。
#[derive(Clone)]
pub(crate) enum MetaEntry {
    Solved(V, V),
    /// L13 增量：L12 是 `Unsolved(V)`；本层的 `solve_multi_trait` 必须用
    /// **meta 创建处**的上下文求解，故多带创建时刻快照、开放类型与 span
    /// （错误消息 pretty / no_metas 定位用）。见 `docs/\*.md` 的
    /// `IntoTrait Nat→UInt` 越界变量案例。
    Unsolved(V, std::rc::Rc<MetaSnap<'static>>, V, crate::parser_lib::Span<()>),
}

/// `vMeta` 的打包版：已解给解值，未解给 Meta 立即数。
#[inline]
pub(super) fn meta_val_of(metas: &[MetaEntry], m: u32) -> V {
    match &metas[m as usize] {
        MetaEntry::Solved(v, _) => *v,
        MetaEntry::Unsolved(..) => v_meta(m),
    }
}

// ============================================================================
// L13 增量 2：meta 创建时刻快照（`MetaSnap`）与就地写撤销日志
// ============================================================================
//
// 这两块 L12 完全没有（L12 的 metacontext 只有类型与解，且探测失败靠整表
// clone 回滚）。L13 的产品面需要：①`solve_multi_trait` 用创建处上下文求解
// （否则 Rigid 层级按调用方编号、越界）；②探测窗口（`META_JOURNAL` 帧）
// 就地写可整体回滚（省整表克隆）。

use super::force::META_JOURNAL;
use super::machine::{Cxt, TCons};
use super::prim::Decls;

/// meta 创建时刻的上下文快照（参考版 `Arc<Cxt>` 的孪生：错误路径的
/// pretty/lvl/decls 重建 **+ 求解时用创建处上下文**）。`'static` 存放口径
/// 同工作栈（跨轮 reset 前一切句柄已消亡）。
pub(crate) struct MetaSnap<'a> {
    /// meta 创建时的层级。
    pub(crate) lvl: u32,
    /// 名字 telescope（pretty 的 names 用）。
    pub(crate) types: Option<&'a TCons<'a>>,
    /// decl 表快照（错误路径 quote/eval 用）。
    pub(crate) decls: std::rc::Rc<Decls<'a>>,
    /// **完整上下文快照**（参考版 `MetaEntry::Unsolved(v, Arc<Cxt>, ..)`
    /// 的第二元）：`solve_multi_trait` 必须用 **meta 创建处**的上下文求解，
    /// 不能用调用方的——goal 里的 Rigid 层级按创建处 de Bruijn 编号，换用
    /// 浅上下文会让 rename/quote 算出越界变量（HDL prelude decl 308 的
    /// `impl Add for UInt[width]`：meta 创建于 lvl=4，被以 lvl=0 求解，
    /// 报 `Into[Nat, UInt[Variable index out of bounds]]`）。
    pub(crate) cxt: Cxt<'static>,
}

/// 取未解条目的（闭类型, 快照, 原始类型, span）。非未解 → unreachable。
/// 对外经 `bump_spine_iter::meta_unsolved` 导出（`pub(crate)` 面保留）。
#[inline]
#[allow(dead_code)]
pub(crate) fn meta_unsolved<'a>(m: &MetaEntry) -> (V, &'a MetaSnap<'a>, V, crate::parser_lib::Span<()>) {
    match m {
        MetaEntry::Unsolved(a, snap, o, sp) => {
            let snap: &'a MetaSnap<'a> = unsafe { &*(snap.as_ref() as *const MetaSnap<'static> as *const MetaSnap<'a>) };
            (*a, snap, *o, *sp)
        }
        _ => unreachable!(),
    }
}

/// meta 就地写统一入口：journal 激活时先记旧值再写新值。
pub(super) fn journal_meta(metas: &mut [MetaEntry], m: usize, entry: MetaEntry) {
    META_JOURNAL.with(|j| {
        if let Some(top) = j.borrow_mut().last_mut() {
            top.push((m, metas[m].clone()));
        }
    });
    metas[m] = entry;
}

/// journal 回滚：逆序恢复旧值（跳过探测期新增下标），然后截断 append。
/// 返回值无；`metas` 由调用方在恢复后 truncate 到探测前长度。
pub(super) fn meta_journal_rollback(metas: &mut Vec<MetaEntry>, pre_len: usize) {
    let top = META_JOURNAL.with(|j| j.borrow_mut().pop());
    if let Some(log) = top {
        for (idx, old) in log.iter().rev() {
            if *idx < pre_len {
                metas[*idx] = old.clone();
            }
        }
    }
    metas.truncate(pre_len);
}

/// journal 帧丢弃（探测**成功**路径）：帧内记录的全部保留（就地写与
/// append 都成立），只把帧从栈上拿掉。与 [`meta_journal_rollback`] 成对——
/// 失败回滚、成功丢弃，两路径都必须出帧，否则后续写点记错层。
pub(super) fn meta_journal_discard() {
    META_JOURNAL.with(|j| {
        j.borrow_mut().pop();
    });
}
