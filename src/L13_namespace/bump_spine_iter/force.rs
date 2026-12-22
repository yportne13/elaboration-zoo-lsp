//! force：迭代 force 主循环（`force`/`force_inner`）、独立应用（`vapp1`）
//! 与值级投影（`project`），以及 force 记忆化与孪生缓存读数块
//! （`FORCE_MEMO`/`force_memo_clear`/`TWIN_STAT_*`/`twin_mem_stats`/
//! `ReclaimOnClear`——各子系统轮界清空共用的 thread_local 缓存表一并挂此，
//! 跨模块使用的表/阈值按 `pub(super)` 开放）。原 bump_spine_iter.rs 的
//! "force（迭代）" 节及其前的 v_app/project 与 memo 基础设施块，逐行搬运
//! （2026-09-23 拆分）。

use bumpalo::Bump;
use rustc_hash::FxHashMap;
use smol_str::SmolStr;
use std::cell::RefCell;
use std::rc::Rc;

use super::parser::syntax::Icit;

use super::env::{env_ext, env_len};
use super::eval::{eval_iter, W};
use super::prim::{prim_exec, Decls, Mutable, PrimId};
use super::quote::quote_iter;
use super::spine::{Entry, HK_DECL, HK_FLEX, HK_OBJ, MetaEntry, Spine};
use super::syntax::{
    SumDataV, Tm, V, XCell, v_clo_of, v_meta_of, v_spine_of, v_tag, v_xcell, v_xcell_of,
};
use super::PatternDetail;


/// `v.field` 的值级投影：Sum 取索引参数的值；SumCase 先查 typ 的参数（索引）
/// 再查构造子字段。其余返回 None。（参考版 eval 的 Tm::Obj 臂自带
/// unwrap-panic 语义，调用方处理；本函数只在命中时给出值。）
pub(super) fn project<'a>(v: V, name: &str) -> Option<V> {
    match v_tag(v) {
        7 => match v_xcell_of(v) {
            XCell::Sum { params, .. } => {
                params.iter().find(|p| p.name == name).map(|p| p.val)
            }
            XCell::SumCase { typ, datas, .. } => {
                // 索引参数先查；`typ` 不是裸 `Sum`（如 σ 包裹形态）时**继续查字段**，
                // 不能直接放弃（2026-12-10，与 L07-L12 的 `project` 同款修复）。
                if let XCell::Sum { params, .. } = v_xcell_of(*typ) {
                    if let Some(p) = params.iter().find(|p| p.name == name) {
                        return Some(p.val);
                    }
                }
                datas.iter().find(|d| d.name == name).map(|d| d.val)
            }
            _ => None,
        },
        _ => None,
    }
}

/// 独立应用（eval_iter 之外的 v_app：force 的解值展开、prim 执行等）。
/// 逐臂对齐参考版 v_app：λ → β；Flex/Rigid（裸或链）→ spine；Decl 头 →
/// prim 检查（命中执行：`Some` 直接返回、`None` 压 spine 卡住）；Obj 头 →
/// spine；Call 头 → args prepend + 对 body 递归 v_app；卡住 Match → 应用
/// splice 进每个分支体（参考版 L13 的 Match 臂：quote 实参后 `Tm::App`）；
/// 其余 panic（"impossible apply"——两版同时不可达 / 同时 panic）。
#[allow(clippy::too_many_arguments)]
pub(super) fn vapp1<'a>(
    bump: &'a Bump,
    spine: &mut Spine,
    work: &mut Vec<W<'a>>,
    vals: &mut Vec<V>,
    icits: &mut Vec<Icit>,
    defs: &mut Vec<V>,
    metas: &[MetaEntry],
    decl: &Decls<'a>,
    mutable: &RefCell<Mutable>,
    lazy_pure_prim: bool,
    f: V,
    a: V,
    i: Icit,
) -> V {
    // tick 补点：force 的未打点调用方（tag-7 区间归因用）。
    #[cfg(feature = "sampler")]
    crate::sampler::tick();
    if v_tag(f) == 1 {
        let c = v_clo_of(f);
        let env = env_ext(bump, c.env, a);
        eval_iter(bump, spine, work, vals, icits, defs, metas, decl, mutable, env, c.body)
    } else if v_tag(f) == 2 {
        // 链头：Decl 头先查 prim（带全部既有实参 + 新实参执行）。顶端槽的
        // `hk` 让非 Decl 链免去整趟走底——每次中性应用都省这一笔。
        // lazy_pure_prim（eval 语境）= 纯 prim 不在 eval 点执行：纯 prim 的
        // 结果只依赖实参，force 期归约同值——而急切执行会让"逐层字面量
        // 串接"的 def 链每层物化全串（strchain O(D²) 字节）；保持中性则
        // 最终 quote/force 一次归约 O(n)。非纯 prim 的副作用必须发生在
        // eval 点，保持急切。
        let h = v_spine_of(f);
        if spine.stack[h].hk == HK_DECL {
            let hd = spine.spine_head(h);
            if let XCell::Decl { name } = v_xcell_of(hd) {
                let name = *name;
                // 单次查表取 prim-ness（旧实现 pure 判定与执行各查一次）
                let pid = decl.get(name).and_then(|e| e.prim);
                let pure = pid.is_some_and(prim_is_pure);
                if !(lazy_pure_prim && pure) {
                    if let Some(pid) = pid {
                        if !prim_is_pure(pid) {
                            force_taint_bump();
                        }
                        let mut args: Vec<(V, Icit)> = Vec::new();
                        spine.collect_args(h, &mut args); // 逆应用序（最新在前）
                        args.reverse(); // 自然序（最老在前）
                        args.push((a, i));
                        if let Some(r) = prim_exec(
                            bump, spine, work, vals, icits, defs, metas, decl, mutable, pid, &args,
                        ) {
                            return r;
                        }
                    }
                }
            }
        }
        spine.push(f, a, i)
    } else if v_tag(f) == 7 {
        match v_xcell_of(f) {
            XCell::Obj { .. } => spine.push(f, a, i),
            XCell::Decl { name } => {
                // 裸 Decl 单元上应用：prim 以单实参试执行（实参不足 → None
                // → 压 spine；参考版 v_app 的 Decl 臂同款）。单次查表取
                // prim-ness（旧实现 pure 判定与执行各查一次）。
                let name = *name;
                let pid = decl.get(name).and_then(|e| e.prim);
                let pure = pid.is_some_and(prim_is_pure);
                if !(lazy_pure_prim && pure) {
                    if let Some(pid) = pid {
                        if !prim_is_pure(pid) {
                            force_taint_bump();
                        }
                        let args = [(a, i)];
                        if let Some(r) = prim_exec(
                            bump, spine, work, vals, icits, defs, metas, decl, mutable, pid, &args,
                        ) {
                            return r;
                        }
                    }
                }
                spine.push(f, a, i)
            }
            XCell::Call { name, args, body } => {
                let mut new_args: Vec<(V, Icit)> = Vec::with_capacity(args.len() + 1);
                new_args.push((a, i));
                new_args.extend_from_slice(args);
                let nb = vapp1(
                    bump, spine, work, vals, icits, defs, metas, decl, mutable,
                    lazy_pure_prim, *body, a, i,
                );
                v_xcell(bump.alloc(XCell::Call {
                    name,
                    args: bump.alloc_slice_copy(&new_args),
                    body: nb,
                }))
            }
            XCell::Match { scrutinee, env, cases } => {
                // splice：每个分支体追 `App(body, quote_l(u), i)`；quote 用
                // 独立任务栈（quote_iter 自清）。
                let l = env_len(*env);
                let u_tm = quote_iter(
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
                    l,
                    a,
                    None,
                );
                let new_case_vec: Vec<(PatternDetail, &'a Tm<'a>)> = cases
                    .iter()
                    .map(|(p, b)| {
                        // bump.alloc 返回 &mut，冻结成 &（collect 期望 &Tm）
                        ((*p).clone(), &*bump.alloc(Tm::App(*b, u_tm, i)))
                    })
                    .collect();
                let new_cases: &'a [(PatternDetail, &'a Tm<'a>)] =
                    bump.alloc_slice_fill_iter(new_case_vec);
                v_xcell(bump.alloc(XCell::Match {
                    scrutinee: *scrutinee,
                    env: *env,
                    cases: new_cases,
                }))
            }
            _ => panic!("impossible apply"),
        }
    } else if v_tag(f) == 3 || v_tag(f) == 4 || v_tag(f) == 6 {
        panic!("impossible apply")
    } else {
        spine.push(f, a, i)
    }
}


// force 记忆化（参考版 mod.rs `FORCE_MEMO` 的 bump 版；L13 参考版靠它把
// prelude 22.4s → 6.0s，见 docs/l13-perf-review-4.md §16）。
//
// 参考版的三根正确性支柱在 bump 模型下的处置：
// 1. **keepalive**（条目持有输入 Rc 防地址复用）——bump 同代内单调分配、
//    地址不复用，跨代 `bump.reset()` 前一切句柄已消亡；只要 memo 在每轮
//    入口清空（见 `force_memo_clear` 的调用点）即可，无需持有输入。
// 2. **taint**：walk 途中 consult 了不可抽象状态（未解 meta / 有副作用
//    prim）就 bump 计数器，动过的条目不插入。
// 3. **prim-ness 版本**：force 唯一读的 decl 表状态是名字的 prim-ness
//    （Decl / prim 两条臂）；`decl_reg` 时 prim-ness 变化即 bump 版本，
//    条目记版本、不匹配即 miss。
thread_local! {
    /// key = 输入 `V` 的打包字（仅 tag 7 复合形状入表；同代内唯一）。
    static FORCE_MEMO: RefCell<FxHashMap<u64, (V, u64)>> =
        RefCell::new(FxHashMap::default());
    static FORCE_TAINT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// **纯 prim 结果缓存**（键 = `(prim, 已 force 的实参打包字列)`）。
    /// 与 `FORCE_MEMO` 的区别：后者的键是**输入值指针**、且插在 `force`
    /// 入口；本表的键是**已求值的实参内容**、且查在 `force_inner` 的
    /// `HK_DECL` 臂**实参 force 之后**——这正是 §10.3 的设计要点：实参强制
    /// 的副作用（其余路径上的 `report_check_issue` 等）必须照跑，缓存只能
    /// 挡在它后面。轮界 `force_memo_clear()` 清空。
    pub(super) static FORCE_PRIM_MEMO: RefCell<FxHashMap<(u8, Vec<u64>), V>> =
        RefCell::new(FxHashMap::default());
    /// **纯 prim「零进展(stuck)」标记表**（窗口 15 Step T2；键与
    /// `FORCE_PRIM_MEMO` 同款 = `(prim, 已 force 实参打包字列)`，值 =
    /// 插入时的 `(PRIM_VERSION, FORCE_TAINT)` 快照，**不含任何 `V`**）。
    ///
    /// 为什么不缓存「卡住链本身」（窗口 14 Step T 的实测教训）：卡住链是
    /// spine 句柄（`tag 2`），把它存进表再在后续命中里返回，等于让同一条链
    /// 被多处共享/改写，实测在 `twin_information_diagnostics_match_reference_on_proof_examples`
    /// 触发 `memory allocation of 30064771072 bytes failed`（28 GiB ⇒ abort）。
    /// 本表只记「这个应用在 (version, taint) 下**已确认零进展**」，命中时返回
    /// **调用方自己的当前链 `v`**——与 `prim_exec → None` 那次的返回逐位相同
    /// ——因此不持有任何 arena 句柄，从根本上消除共享/复用风险，也不需要
    /// keepalive。注意 `None` 路径本来就要把 `v` 返回给调用方（这条返回路径
    /// 是既有语义），本表没有引入任何新的值共享。
    ///
    /// 健全性：只在 prim 返回 `None`（零进展）且 `taint`/`PRIM_VERSION` 未变时
    /// 插入；纯 prim 在「相同的已 force 实参 + 相同版本 + 相同 taint」下结果
    /// 确定 ⇒ 命中时跳过 `prim_exec` 与再跑一遍等价（与 `Some` 结果缓存同款
    /// 论证，只是负载从值换成标记）。轮界 `force_memo_clear()` 清空。
    /// **不得**用它缓存 `Some` 结果（那条路径仍只走 `FORCE_PRIM_MEMO`）。
    static PRIM_STUCK: RefCell<FxHashMap<(u8, Vec<u64>), (u64, u64, u64)>> =
        RefCell::new(FxHashMap::default());
    /// 轮次代号（第 3 轮窗口 1 · 交付物 2）：`force_memo_clear()` 每清一次 +1；
    /// `PRIM_STUCK` 的条目把插入时的代号一并存下，命中时代号不同即**跨轮命中**
    /// （= 某个 arena/spine 身份变更点漏了清表）⇒ 计入 `PRIM_STUCK_STALE`。
    /// 这就是「跨轮永不复用」的可检查形式：任一 `bump.reset()` / 压实 / 换 arena
    /// 站点若漏调 `force_memo_clear()`，被回收复用的槽位下标就会命中旧条目。
    static PRIM_STUCK_GEN: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Step T2 验证用开关（`TYPORT_STUCK_PROBE=1`；默认关 ⇒ 零输出）。
    static PRIM_STUCK_PROBE: bool = std::env::var_os("TYPORT_STUCK_PROBE").is_some();
    pub(super) static PRIM_VERSION: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// meta 就地写的撤销日志（perf-debt 评审轮）：栈非空时所有
    /// `metas[idx] = …` 写点先记 (下标, 旧值) 到栈顶；探测回滚 = 弹栈顶
    /// 逆序恢复 + 截断到探测前长度，替代整表 clone（metas 万条级时每分派
    /// 一次整拷是 prelude-hdl 慢 decl 的主因）。栈式以支持嵌套探测：
    /// 内层回滚把自身条目并入外层（内层恢复的旧值对外层而言仍是「探测期
    /// 写入」，外层回滚需继续撤销）。
    pub(super) static META_JOURNAL: RefCell<Vec<Vec<(usize, MetaEntry)>>> =
        const { RefCell::new(Vec::new()) };
    /// `declb_of` 的**多条目**缓存：Match/Match unify、quote、rename 每碰到
    /// 一对 Match 值就重建整张 decl 存根表（O(D) 键克隆 + 2 次 bump 分配/
    /// 条目），adder_proof 这类 Match/Match 密集证明每 kick 上万次。键 =
    /// (decl 表地址, len)：decl 表是 COW `Rc`，轮内 `Rc::make_mut` 重分配换
    /// 地址即自然 miss 重建；(addr, len) 双键挡住同轮 free→realloc 同址不同
    /// 内容的 ABA。**存放口径 'static**：条目全指向当轮 bump（与 `unify_stack`
    /// 同纪律），`force_memo_clear()`——每个 `bump.reset()` 轮入口的唯一钩子
    /// ——清空。
    ///
    /// **为什么不是单条目**（2026-09-24）：单条目在"两个 decl 表实例交替出现"
    /// 的负载上 100% 抖动——实测 adder_proof 的 LSP kick 里 `declb_of` 44,757
    /// 次调用有 27,837 次重建（62% miss），每次重建 O(D=1416) ⇒ 2,100 万条目
    /// /kick ≈ 1.7GB 的 arena 分配，正是该 kick 分配量的全部来源（参考版不
    /// 走这条路，0 次）。多条目让交替访问命中；容量小且随轮清空，内存可控。
    pub(super) static TWIN_DECLB_CACHE: RefCell<Vec<(usize, usize, Rc<Decls<'static>>)>> =
        const { RefCell::new(Vec::new()) };
    /// quote 的 `Nat` 类型项缓存：`XCell::Nat(k)` quote 每次都要嵌套 quote
    /// 一遍闭合的 `Nat` Sum 值（轮内恒定、与层级无关）+ 两个新草稿栈。键 =
    /// Nat 值打包字（fake/真登记各一个地址，键随值换代自然失效）。轮界
    /// `force_memo_clear()` 清。
    pub(super) static QUOTE_NAT_TM: RefCell<Option<(u64, &'static Tm<'static>)>> =
        const { RefCell::new(None) };
    /// `stuck_decl` 裸 Decl 存根 intern 表（参考版 `Val::Decl` 基座共享同
    /// 款）：旧实现每次卡住都新造单元——同名基座地址永不同，位相等捷径
    /// （`t.0 == u.0`）与 conv.memo 键系统性 miss。intern 后同名存根轮内共
    /// 享同一 bump 单元（值不可变，共享即等价）。键 = 名字内容（SmolStr
    /// 内联零堆）。轮界 `force_memo_clear()` 清。
    pub(super) static STUCK_DECL_INTERN: RefCell<FxHashMap<SmolStr, V>> =
        RefCell::new(FxHashMap::default());
}

/// 条目上限；溢出整表清空（防 keepalive 钉住垃圾，代价是一次重走）。
const FORCE_MEMO_CAP: usize = 1 << 20;

/// 整表/整栈清空不归还缓冲：容量到过该量级时在轮边界主动归还，
/// 否则峰值容量会一路常驻到进程结束（LSP 是长驻进程，这一项直接算进稳态 RSS）。
/// 阈值取 [`FORCE_MEMO_CAP`] 的 1/4——小表重建比留着更贵，大表留着就是
/// 几 MB 起的空桶（1<<18 条 × ~24B ≈ 6MB）。与参考版 L13 的
/// `CACHE_SHRINK_MIN_ENTRIES` 同值同口径（`mod.rs` 的 `force_memo_clear`）。
pub(super) const CACHE_SHRINK_MIN_ENTRIES: usize = 1 << 18;
/// 工作表栈（[`Spine::stack`] 与 unify 草稿 `scratch1/scratch2`）的同一阈值：
/// 槽位（[`Entry`] 32B / `(V, Icit)` 16B）比 memo 条目小，阈值低一档
/// （1<<16 槽 ≈ 1–2MB）。
pub(super) const SPINE_SHRINK_MIN_ENTRIES: usize = 1 << 16;

/// `Vec` / `HashMap` / `HashSet` 共用的「清空 + 按阈值归还缓冲」口径
/// （三者没有公共 trait，自备一个最小版本）：`clear()` 只清条目、桶数组照留，
/// 容量到过阈值的表在清空时顺带 `shrink_to_fit()`；阈值以下照旧只 `clear()`
/// （重建比留着更贵），故常态只是「clear 前多读一次 capacity」的固定开销。
/// **只改清空的写法，不动清空时机**——时机是既有语义（地址复用、epoch、
/// 轮边界），正确性不依赖容量。
pub(super) trait ReclaimOnClear {
    /// 清空并（容量到 `min_entries` 时）归还缓冲；返回
    /// `(清空前 len, 清空后 capacity)` 供 [`twin_stat_record`] 登记。
    fn reclaim(&mut self, min_entries: usize) -> (usize, usize);
}

impl<T> ReclaimOnClear for Vec<T> {
    #[inline]
    fn reclaim(&mut self, min_entries: usize) -> (usize, usize) {
        let len = self.len();
        let big = self.capacity() >= min_entries;
        self.clear();
        if big {
            self.shrink_to_fit();
        }
        (len, self.capacity())
    }
}

// `shrink_to_fit` 对 hash 容器还要 `K: Hash + Eq` / `T: Hash + Eq`（std 的
// 方法界），故如下 impl 比 `clear()` 单独可用的界更紧——调用点都是具名
// 类型，无感。
impl<K, T, S> ReclaimOnClear for std::collections::HashMap<K, T, S>
where
    K: std::hash::Hash + Eq,
    S: std::hash::BuildHasher,
{
    #[inline]
    fn reclaim(&mut self, min_entries: usize) -> (usize, usize) {
        let len = self.len();
        let big = self.capacity() >= min_entries;
        self.clear();
        if big {
            self.shrink_to_fit();
        }
        (len, self.capacity())
    }
}

impl<T, S> ReclaimOnClear for std::collections::HashSet<T, S>
where
    T: std::hash::Hash + Eq,
    S: std::hash::BuildHasher,
{
    #[inline]
    fn reclaim(&mut self, min_entries: usize) -> (usize, usize) {
        let len = self.len();
        let big = self.capacity() >= min_entries;
        self.clear();
        if big {
            self.shrink_to_fit();
        }
        (len, self.capacity())
    }
}

thread_local! {
    /// 孪生缓存读数槽（[`twin_mem_stats`] 的唯一数据源）：每个清空点登记一次
    /// `(清空前 len, 清空后 capacity)`。四张表的存储都在 `Machine` 实例里
    /// （LSP 侧实例挂在 lib.rs 的 `TWIN_RESIDENT` TLS），模块级函数取不到，
    /// 故用影子登记；纯只读观测，不参与任何求值/统一/quote 决策。
    pub(super) static TWIN_STAT_FORCE: std::cell::Cell<(usize, usize)> =
        const { std::cell::Cell::new((0, 0)) };
    pub(super) static TWIN_STAT_CONV: std::cell::Cell<(usize, usize)> =
        const { std::cell::Cell::new((0, 0)) };
    pub(super) static TWIN_STAT_QUOTE: std::cell::Cell<(usize, usize)> =
        const { std::cell::Cell::new((0, 0)) };
    pub(super) static TWIN_STAT_SPINE: std::cell::Cell<(usize, usize)> =
        const { std::cell::Cell::new((0, 0)) };
}

/// 登记一次清空快照（`try_with`：TLS 未初始化/已析构则跳过，读数保持上次值）。
#[inline]
pub(super) fn twin_stat_record(
    slot: &'static std::thread::LocalKey<std::cell::Cell<(usize, usize)>>,
    snapshot: (usize, usize),
) {
    let _ = slot.try_with(|c| c.set(snapshot));
}

/// 孪生版缓存容量读数（`typort stats` 的孪生口径）。与参考版
/// `Infer::memory_stats_with_cxt`（`mod.rs`）对位：那份报 meta / 约束 /
/// 观察表，这份报孪生引擎各自的常驻缓存（`FORCE_MEMO` / unify 判等表 /
/// quote 表 / spine 栈）——孪生仍是可选 LSP 引擎（2026-12-18 前为默认），这些
/// 容量就是选中 twin 时 LSP 稳态 RSS 里真实占住的部分（hashbrown 的 `clear()`
/// 不还桶数组，故关键读数是
/// shrink 后的 `capacity`）。
///
/// 口径：四张表的存储都不在本函数的可达范围（`Machine` 实例字段），故读的是
/// 清空点登记的影子快照（[`TWIN_STAT_FORCE`] 等）：
/// - `len` = 最近一次清空前该表累积的条目数（上一段用量的峰值口径）；
/// - `capacity` = 清空（必要时含 `shrink_to_fit`）后的常驻桶容量。
/// `spine` 只计 [`Spine::stack`]（`conv.scratch1/scratch2` 同受
/// [`SPINE_SHRINK_MIN_ENTRIES`] 回收，但不在本 JSON 形状里）。
///
/// `resident` / `bump_allocated_bytes` 报常量：常驻检查点与 `Bump` 都在
/// `Tycker` 实例里（`TWIN_RESIDENT` 在 lib.rs，本文件取不到），本统计口径
/// 仅覆盖表层缓存，不假装知道 LSP 侧状态。TLS 未初始化或已析构时全部字段
/// 回落到 0。
pub fn twin_mem_stats() -> serde_json::Value {
    use serde_json::json;
    let force = TWIN_STAT_FORCE.try_with(|c| c.get()).unwrap_or((0, 0));
    let conv = TWIN_STAT_CONV.try_with(|c| c.get()).unwrap_or((0, 0));
    let quote = TWIN_STAT_QUOTE.try_with(|c| c.get()).unwrap_or((0, 0));
    let spine = TWIN_STAT_SPINE.try_with(|c| c.get()).unwrap_or((0, 0));
    let entry_size = std::mem::size_of::<Entry>();
    json!({
        "force_memo": { "len": force.0, "capacity": force.1 },
        "conv_memo": { "len": conv.0, "capacity": conv.1 },
        "quote_memo": { "len": quote.0, "capacity": quote.1 },
        "spine": { "len": spine.0, "capacity": spine.1, "entry_size": entry_size },
        "resident": false,
        "bump_allocated_bytes": 0,
    })
}

/// 每轮入口清空 memo（bump.reset() 处调用；地址可能被下一代复用）。
/// 容量到过 [`CACHE_SHRINK_MIN_ENTRIES`] 时顺带归还桶数组（长驻进程里
/// 峰值容量否则活到进程结束）。
///
/// 同为「轮界清」纪律的 TLS 缓存在此一并清空：`TWIN_DECLB_CACHE` /
/// `QUOTE_NAT_TM` 的条目是当轮 bump 句柄、`STUCK_DECL_INTERN` 的值同理——
/// 本函数是每个 `bump.reset()` 轮入口的唯一汇聚点（bench / run / prelude /
/// kick 各入口均配对调用），挂这里即继承其完整失效纪律。
/// Step T2 验证计数（只在 `TYPORT_STUCK_PROBE=1` 时于轮界打印；默认零输出）。
pub(super) static PRIM_STUCK_INS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub(super) static PRIM_STUCK_HIT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
/// 跨轮命中数（不变量被破坏的证据）：正常恒为 0。
pub(super) static PRIM_STUCK_STALE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

pub(super) fn force_memo_clear() {
    let snap = FORCE_MEMO.with(|m| m.borrow_mut().reclaim(CACHE_SHRINK_MIN_ENTRIES));
    twin_stat_record(&TWIN_STAT_FORCE, snap);
    TWIN_DECLB_CACHE.with(|c| c.borrow_mut().clear());
    FORCE_PRIM_MEMO.with(|c| c.borrow_mut().clear());
    if PRIM_STUCK_PROBE.with(|b| *b) {
        eprintln!(
            "[T2] stuck_ins={} stuck_hit={} stuck_tbl={} stale={}",
            PRIM_STUCK_INS.load(std::sync::atomic::Ordering::Relaxed),
            PRIM_STUCK_HIT.load(std::sync::atomic::Ordering::Relaxed),
            PRIM_STUCK.with(|c| c.borrow().len()),
            PRIM_STUCK_STALE.load(std::sync::atomic::Ordering::Relaxed),
        );
    }
    PRIM_STUCK.with(|c| c.borrow_mut().clear());
    // 轮界：清表后换代号（此后插入的条目带新代号；旧代号条目若还能命中，
    // 说明有身份变更站点漏清 —— 那正是本不变量要抓的）。
    PRIM_STUCK_GEN.with(|g| g.set(g.get().wrapping_add(1)));
    QUOTE_NAT_TM.with(|c| *c.borrow_mut() = None);
    STUCK_DECL_INTERN.with(|c| c.borrow_mut().clear());
}

/// 当前 `FORCE_MEMO` 的条目数（`L13BENCH_DECLTIME` 逐声明读数用：该表是
/// **纯缓存**，键是打包值指针，命中率与表大小共同决定 force 的单位成本）。
pub(super) fn force_memo_len() -> usize {
    FORCE_MEMO.with(|m| m.borrow().len())
}

#[inline]
fn force_taint_bump() {
    FORCE_TAINT.with(|t| t.set(t.get() + 1));
}

/// decl 条目的 prim-ness 发生变化时调用（缓存失效）。
#[inline]
pub(super) fn prim_version_bump() {
    PRIM_VERSION.with(|v| v.set(v.get() + 1));
}

/// 结果只依赖实参的 prim（可安全记忆化）；其余（mutable 全局 / 文件 IO /
/// 诊断）一律按 impure 处理。参考版 `prim_is_pure` 的 PrimId 版。
///
/// **语义边界**：只声明「结果由实参决定」，**不含**「求值过程无副作用」
/// ——`prim_exec` 内部的实参 force 可能触发其它路径的副作用 prim。任何基于
/// 本函数的缓存都必须保证**实参强制仍然发生**（见 `FORCE_PRIM_MEMO`）。
fn prim_is_pure(pid: PrimId) -> bool {
    matches!(
        pid,
        PrimId::NatAdd
            | PrimId::NatMul
            | PrimId::NatSub
            | PrimId::NatDiv
            | PrimId::NatRem
            | PrimId::NatToDec
            | PrimId::WidthRange
            | PrimId::StringConcat
            | PrimId::StrEq
            | PrimId::StrIndent2
    )
}

/// `PrimId` → 紧凑编号（`FORCE_PRIM_MEMO` 的键首项；`PrimId` 本身不是
/// `Hash`，且用 u8 让键更小）。只对 `prim_is_pure` 白名单内的取值有意义；
/// 其余返回 `u8::MAX`（它们不会进表）。
fn pid_code(pid: PrimId) -> u8 {
    match pid {
        PrimId::NatAdd => 0,
        PrimId::NatMul => 1,
        PrimId::NatSub => 2,
        PrimId::NatDiv => 3,
        PrimId::NatRem => 4,
        PrimId::NatToDec => 5,
        PrimId::WidthRange => 6,
        PrimId::StringConcat => 7,
        PrimId::StrEq => 8,
        PrimId::StrIndent2 => 9,
        _ => u8::MAX,
    }
}

// force（迭代；L13 参考版 force_inner 的臂集：Flex 链 / Nat 叶 / Obj 重建
// / Call 归一 / Decl prim / SumCase typ+datas / Sum 与其余 WHNF 叶）
// --------------------------------------------------------------------------------

/// **force**：把值更新到 metacontext 的当前状态，带记忆化（参考版
/// `Infer::force` 的 memo 壳）。只有 `SumCase | Call | Obj` 三种复合形状
/// 走 memo（叶子臂是 O(1)，连哈希查找都省）。逐臂语义见 [`force_inner`]。
pub(super) fn force<'a>(
    bump: &'a Bump,
    spine: &mut Spine,
    defs: &mut Vec<V>,
    metas: &[MetaEntry],
    decl: &Decls<'a>,
    mutable: &RefCell<Mutable>,
    v0: V,
) -> V {
    super::prof_count(&super::FUNC_PROF.force.1);
    // tick 补点（backlog §3）：`force` 此前零 tick，于是它的时间全被"上一个
    // tick 点"（多半是 `eval`）吸收——2026-09-23 的 self% 报告里 `eval` 独占
    // 85.8% 而无法分辨。这条声明单次 kick 就有 173 万次 force，不拆开就只能
    // 停在"eval 里"。
    #[cfg(feature = "sampler")]
    crate::sampler::tick();
    let compound = v_tag(v0) == 7
        && matches!(
            v_xcell_of(v0),
            XCell::SumCase { .. } | XCell::Call { .. } | XCell::Obj { .. }
        );
    // **纯 prim 的 spine 链不进本 memo**（`FORCE_MEMO` 只认 tag 7 的三种
    // 复合形状）——它们的缓存做在 `force_inner` 的 `HK_DECL` 臂、**实参
    // force 之后**（`FORCE_PRIM_MEMO`）。这里记两条走过的弯路，防止有人
    // 图省事把 tag-2 直接并进 `compound`：
    //
    // 1. **按下标当键（错）**：`Spine` 是 push/pop 栈，槽位下标会被回收复用
    //    （`reclaim`/`clear_round`），同一轮内先后两条链可能同下标 → 错命中。
    //    实测症状：输出里残留未归约的 `string_concat {...}` 链，并伴随
    //    `Vec[ModuleDef](1) vs (0)` 的 unify 错误。（tag 7 没这个问题：
    //    bump 分配地址同轮不复用——同一个 `V.0` 字段，两种语义。）
    // 2. **在本函数入口按链内容当键（仍不等价）**：早退**跳过了 `prim_exec`
    //    内部的实参 force**，而那一步可能触发其它路径上的副作用 prim
    //    （`report_check_issue` 等 HDL 自检）→ 孪生少报 HDL001 警告
    //    （02-arithmetic 实测）。taint 计数器只覆盖被 memo 的那次求值
    //    **内部**，覆盖不到被整条跳过的链。
    //
    // 即 **纯度 ≠ 可跳过**。正解见 `FORCE_PRIM_MEMO` 与 docs §10/§11。
    if !compound {
        // 叶子臂（95-96% 的 force 调用，实测 21-crossclock 16.03M/16.04M）：
        // 这些形状里绝大多数是**纯 WHNF 叶**——`force` 的结果与输入逐位相同
        // （`Rigid`/`Clo`/`U`/`Pi`/`LiteralType` 与 `Nat`/`Sum`/`Lit`/`Match`），
        // `force_inner` 对它们一律 `return v` 且无副作用；其余（tag 5 裸 meta、
        // tag 2 spine 链、tag 7 的 `Decl`/`Obj`/`Call`/`SumCase`）才需要查
        // `metas`/`decl` 或带副作用，那部分仍走 `force_inner`。
        //
        // 快路径：tag 0/1/3/4/6 与 tag 7 的 `Nat`/`Sum`/`Lit`/`Match` 这些
        // **纯 WHNF 叶**在这里就地返回，省掉 `force_inner` 的四份草稿栈
        // 构造 + `v_tag` 重派发 + loop 骨架（实测该 arm 的 self 时间占
        // tag-7 分派的绝大部分）。语义与 `force_inner` 的对应臂逐位相同：
        // 这些臂在 `force_inner` 里都是 `return v` 且无副作用。
        //
        // 注意**不能**在快路径里处理 tag 5（meta）与 tag 2（spine 链）与
        // tag 7 的 `Decl`/`Obj`/`Call`/`SumCase`：它们要么需要查 `metas`，
        // 要么有副作用（prim 执行 / taint），仍走 `force_inner`。
        match v_tag(v0) {
            // 0 = Lvl（Rigid）、1 = Clo、3 = U、4 = Pi、6 = LiteralType：
            // 全部是 WHNF 叶，`force_inner` 的 `_ => return v` 臂。
            0 | 1 | 3 | 4 | 6 => return v0,
            7 => match v_xcell_of(v0) {
                // Nat 是原生 WHNF（succ^n zero 的压缩表示）
                XCell::Nat(_) | XCell::Sum { .. } | XCell::Lit(_) | XCell::Match { .. } => {
                    return v0
                }
                // Decl / Obj / Call / SumCase 需要 `decl`/`metas` 或副作用
                _ => {}
            },
            // tag 2（spine 链）与 tag 5（meta）：需要 metas / 可能 taint
            _ => {}
        }
        let _g = super::prof_enter(&super::FUNC_PROF.force_leaves.0, &super::FUNC_PROF.force_leaves.1);
        return force_inner(bump, spine, defs, metas, decl, mutable, v0);
    }
    let key = v0.0;
    let ver = PRIM_VERSION.with(|v| v.get());
    // tick 补点：复合值走 memo 的**查找**路径（命中即返回；本点与下一个 tick
    // 之间的区间 = 一次哈希查找 + 命中返回）。用于把 `force` 的 283ns/tick
    // 拆成"值单元解引用 + memo 查找"与"真正的 force_inner"。
    #[cfg(feature = "sampler")]
    crate::sampler::tick();
    if let Some(r) = FORCE_MEMO.with(|m| {
        m.borrow()
            .get(&key)
            .filter(|(_, v)| *v == ver)
            .map(|(r, _)| *r)
    }) {
        // `.0` 计时槽测的是**命中路径本身**（探针开销），不是整条 force。
        let _g = super::prof_enter(&super::FUNC_PROF.force_hits.0, &super::FUNC_PROF.force_hits.1);
        return r;
    }
    let _g = super::prof_enter(&super::FUNC_PROF.force_misses.0, &super::FUNC_PROF.force_misses.1);
    let taint0 = FORCE_TAINT.with(|t| t.get());
    let r = force_inner(bump, spine, defs, metas, decl, mutable, v0);
    // walk 途中 consult 了未解 meta / 有副作用 prim → 不插入
    if FORCE_TAINT.with(|t| t.get()) == taint0 && PRIM_VERSION.with(|v| v.get()) == ver {
        FORCE_MEMO.with(|m| {
            let mut m = m.borrow_mut();
            if m.len() >= FORCE_MEMO_CAP {
                // 表满路径：容量必已远超 `CACHE_SHRINK_MIN_ENTRIES`，清空的
                // 同时归还桶数组（否则这几十 MB 空桶常驻到进程结束）。
                twin_stat_record(&TWIN_STAT_FORCE, m.reclaim(CACHE_SHRINK_MIN_ENTRIES));
            }
            m.insert(key, (r, ver));
        });
    } else {
        // taint / prim 版本变化 → 不入表：同一形状下次还要整走一遍。
        super::prof_count(&super::FUNC_PROF.force_tainted.1);
    }
    r
}

/// `declb_of` 缓存容量（多条目，FIFO）。4 足以覆盖"少数几个 decl 表实例
/// 交替"的访问形态，同时把常驻压在小量级（每条目 ≈ D×~80B）。
pub(super) const DECLB_CACHE_ENTRIES: usize = 4;

/// force 的实际臂集（无 memo；参考版 `force_inner` 逐臂对齐）：
/// Flex（已解 → 展开应用；未解原样）、原生 Nat（WHNF 叶）、Obj（递归进内层
/// 重建）、Call（stale nat-primop 归一 / force body + 实参）、Decl（prim
/// 执行：`Some` 结果**再 force**）、SumCase（force typ + 逐 data 重建）、
/// Sum 与其余（WHNF 叶，不下钻）。
///
/// 内部的 eval_iter 调用用**本调用私有的草稿栈**：外层 eval/unify 循环的
/// work/vals 不能被清空（force 可能在它们循环体中途被调用，且经 eval_aux
/// 与本函数互递归；Decl prim 的 `Some` 结果也就地再 force）。L04-L06 的
/// force 借用调用方的栈，是因为那几章的 eval_iter 不回调 force——这个差异
/// **不是**漏同步，别往那方向改。四个 `Vec::new()` 本身不分配，只有真正
/// 下钻时才增长，早退路径零成本。
pub(super) fn force_inner<'a>(
    bump: &'a Bump,
    spine: &mut Spine,
    defs: &mut Vec<V>,
    metas: &[MetaEntry],
    decl: &Decls<'a>,
    mutable: &RefCell<Mutable>,
    v0: V,
) -> V {
    // tick 补点：真正的 forcing（memo 未命中/叶子臂）。与上面的 memo 查找点
    // 配对，把 `force` 的 ns/tick 拆成两半。
    #[cfg(feature = "sampler")]
    crate::sampler::tick();
    let mut v = v0;
    let mut work: Vec<W<'a>> = Vec::new();
    let mut vals: Vec<V> = Vec::new();
    let mut icits: Vec<Icit> = Vec::new();
    let mut args: Vec<(V, Icit)> = Vec::new();
    loop {
        match v_tag(v) {
            5 => match &metas[v_meta_of(v) as usize] {
                MetaEntry::Solved(sol, _) => v = *sol,
                _ => {
                    // 裸未解 meta：taint（参考版 force 的 Flex 臂同款）
                    force_taint_bump();
                    return v;
                }
            },
            2 => {
                // tick 补点：spine 链臂（解 flex 链 / prim 执行 / 卡住）
                #[cfg(feature = "sampler")]
                crate::sampler::tick();
                let h = v_spine_of(v);
                // 顶端槽的 `hk` 直接给出分派（省去非 flex/Decl 链的整趟走底）
                match spine.stack[h].hk {
                    HK_FLEX => {
                        let hd = spine.spine_head(h);
                        // flex 链：解应用到全部实参（应用序 = 收集序的逆序）；
                        // 每步都可能 β（参考版 vAppSp 逐步 vApp 同款）
                        match &metas[v_meta_of(hd) as usize] {
                            MetaEntry::Unsolved(..) => {
                                // 未解 meta：解会变（ns 探测还会快照回滚），
                                // 不可抽象 → taint（参考版同款）
                                force_taint_bump();
                                return v;
                            }
                            MetaEntry::Solved(sol, _) => {
                                args.clear();
                                spine.collect_args(h, &mut args);
                                let mut t = *sol;
                                for &(a, i) in args.iter().rev() {
                                    t = vapp1(
                                        bump, spine, &mut work, &mut vals, &mut icits, defs, metas,
                                        decl, mutable, false, t, a, i,
                                    );
                                }
                                v = t;
                            }
                        }
                    }
                    HK_DECL => {
                        let hd = spine.spine_head(h);
                        // Decl 头的链：prim 执行（Some 结果再 force；None
                        // 卡住返回原链——参考版 force 的 Decl 臂）
                        let name = match v_xcell_of(hd) {
                            XCell::Decl { name } => *name,
                            _ => return v,
                        };
                        match decl.get(name).and_then(|e| e.prim) {
                            Some(pid) => {
                                // 有副作用 prim：重执行可观察 → taint（参考版
                                // force 的 Decl 臂 `prim_is_pure` 同款）
                                if !prim_is_pure(pid) {
                                    force_taint_bump();
                                }
                                args.clear();
                                spine.collect_args(h, &mut args);
                                args.reverse();
                                // 实参先 force 再交 prim（参考版 force 的 Decl
                                // 臂"实参先 force 再检查字面量"同款纪律）——
                                // eval 期纯 prim 保持中性（lazy_pure_prim）后，
                                // 链上实参是中性 spine，不 force 则 lit_of /
                                // Nat 检查永不命中，prim 链无法归约。
                                //
                                // **这一步的副作用必须照跑**：§10.3 的设计要点
                                // ——纯 prim 的实参强制本身可能触发其它路径上的
                                // 副作用 prim（`report_check_issue` 等 HDL 自检），
                                // 所以缓存只能挡在**实参 force 之后**。
                                for a in args.iter_mut() {
                                    a.0 = force(bump, spine, defs, metas, decl, mutable, a.0);
                                }
                                // **纯 prim 的结果缓存（键 = 已 force 的实参）**：
                                // 实参此刻已全部 WHNF，`prim_is_pure(pid)` 保证结果
                                // 只由实参决定，因此命中即等价——省掉 `prim_exec`
                                // 的分派与**结果在 arena 里的重新分配**（实测
                                // `string_concat` 单条 2.79M 次/kick、33× 重入，
                                // ≈84MB/kick 的中间值）。见 docs §10.1/§10.3。
                                //
                                // 键用实参打包字（`args` 已 reverse 成应用序）；
                                // 轮界 `force_memo_clear()` 清空。
                                let memo_key = if prim_is_pure(pid) {
                                    Some((pid_code(pid), args.iter().map(|x| x.0 .0).collect::<Vec<_>>()))
                                } else {
                                    None
                                };
                                if let Some(k) = &memo_key {
                                    if let Some(r) = FORCE_PRIM_MEMO.with(|m| m.borrow().get(k).copied()) {
                                        return r;
                                    }
                                    // 零进展标记命中 ⇒ 原样返回**当前**链（与
                                    // `prim_exec → None` 那次的返回一致），
                                    // 不碰 arena、不共享任何句柄。
                                    let ver_now = PRIM_VERSION.with(|p| p.get());
                                    let taint_now = FORCE_TAINT.with(|t| t.get());
                                    let gen_now = PRIM_STUCK_GEN.with(|g| g.get());
                                    let stuck = PRIM_STUCK.with(|m| {
                                        m.borrow()
                                            .get(k)
                                            .map(|&(v0, t0, g0)| {
                                                if v0 == ver_now && t0 == taint_now {
                                                    if g0 != gen_now {
                                                        // 跨轮命中：不变量被破坏。
                                                        PRIM_STUCK_STALE.fetch_add(
                                                            1,
                                                            std::sync::atomic::Ordering::Relaxed,
                                                        );
                                                    }
                                                    g0 == gen_now
                                                } else {
                                                    false
                                                }
                                            })
                                            .unwrap_or(false)
                                    });
                                    if stuck {
                                        if PRIM_STUCK_PROBE.with(|b| *b) {
                                            PRIM_STUCK_HIT
                                                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                        }
                                        return v;
                                    }
                                }
                                // 复用本函数主栈（arm 入口处已排空，vapp1 臂
                                // :同款）——旧实现每次 prim 执行三个新 Vec
                                let ver0 = PRIM_VERSION.with(|p| p.get());
                                let taint0 = FORCE_TAINT.with(|t| t.get());
                                match prim_exec(
                                    bump, spine, &mut work, &mut vals, &mut icits, defs, metas,
                                    decl, mutable, pid, &args,
                                ) {
                                    Some(r) => {
                                        // S3 轮本地短路：force 的结果契约是规范
                                        // WHNF，循环重派发只会原样落到叶臂（至多
                                        // 白付 2~3 次必命中 memo 查询）——直接返回。
                                        // 内层仍是 memo wrapper：中间结果的 memo
                                        // 插入不受影响（命中率的来源）。
                                        let r = force(bump, spine, defs, metas, decl, mutable, r);
                                        if let Some(k) = memo_key {
                                            FORCE_PRIM_MEMO.with(|m| {
                                                let mut m = m.borrow_mut();
                                                if m.len() >= FORCE_MEMO_CAP {
                                                    m.reclaim(CACHE_SHRINK_MIN_ENTRIES);
                                                }
                                                m.insert(k, r);
                                            });
                                        }
                                        return r;
                                    }
                                    None => {
                                        // 零进展结局：只记标记（见 `PRIM_STUCK`
                                        // 声明处），**不缓存任何句柄**。门与参考版
                                        // 同款：`taint`/`PRIM_VERSION` 未变才记。
                                        if let Some(k) = memo_key {
                                            if FORCE_TAINT.with(|t| t.get()) == taint0
                                                && PRIM_VERSION.with(|p| p.get()) == ver0
                                            {
                                                PRIM_STUCK.with(|m| {
                                                    let mut m = m.borrow_mut();
                                                    if m.len() >= FORCE_MEMO_CAP {
                                                        m.reclaim(CACHE_SHRINK_MIN_ENTRIES);
                                                    }
                                                    m.insert(
                                                        k,
                                                        (ver0, taint0, PRIM_STUCK_GEN.with(|g| g.get())),
                                                    );
                                                });
                                                if PRIM_STUCK_PROBE.with(|b| *b) {
                                                    PRIM_STUCK_INS.fetch_add(
                                                        1,
                                                        std::sync::atomic::Ordering::Relaxed,
                                                    );
                                                }
                                            }
                                        }
                                        return v;
                                    }
                                }
                            }
                            None => return v,
                        }
                    }
                    // 挂起选择子（cong 死锁修复）：Obj 头链——头单元经上方
                    // 裸 Obj 臂 force 后若已重投影（字典 meta 落地成
                    // Sum/SumCase），链上实参经 vapp1 回放后继续 force 循环；
                    // 头未变（基座仍 flex/卡住）→ 原样返回等下次 force。
                    // 与参考版 mod.rs force 的 Obj 臂（Val::Obj 自带 spine，
                    // 重投影 + v_app_sp 回放一体）逐行对齐；此处拆成
                    // 「头重投影（走 force）+ 链回放」两步是 twin 的
                    // Obj/spine 分离表示所致。
                    HK_OBJ => {
                        let hd = spine.spine_head(h);
                        let hd2 = force(bump, spine, defs, metas, decl, mutable, hd);
                        if hd2.0 == hd.0 {
                            return v;
                        }
                        args.clear();
                        spine.collect_args(h, &mut args);
                        let mut t = hd2;
                        for &(a, i) in args.iter().rev() {
                            t = vapp1(
                                bump, spine, &mut work, &mut vals, &mut icits, defs, metas,
                                decl, mutable, false, t, a, i,
                            );
                        }
                        v = t;
                    }
                    // Rigid 头的链：卡住
                    _ => return v,
                }
            }
            7 => {
                // tick 补点：tag-7 值单元臂（Nat 叶 / Obj / Call / Decl / SumCase）
                #[cfg(feature = "sampler")]
                crate::sampler::tick();
                match v_xcell_of(v) {
                // 原生 Nat 是 WHNF（定义上 succ^n zero 的压缩表示）
                XCell::Nat(_) => return v,
                // force 递归进卡住投影的内层并**重建** Obj（参考版 force
                // 的 Obj 臂；不变则原样返回）。挂起选择子（cong 死锁修复）：
                // 基座 force 后落地成构造形态（字典 record/构造子）→ 就地
                // 重投影字段（project 与 eval 的 ObjSel 同款查找）并继续
                // force 循环；基座仍 flex/卡住 → 维持卡死 Obj 挂起等下次
                // force。consult 的是已解 meta 的解值（未解走 taint 路径
                // 不入 memo），"consult 未解 meta 即 taint"纪律不受影响。
                XCell::Obj { val, name } => {
                    // 构造子头投影是 redex（与参考版 force 的 Obj 臂同步）：旧实现
                    // 只在 force(val) **改写**了基座时才重投影，基座构造时已是
                    // 构造子（字段类型 telescope 的 Val::Obj(eval(receiver), field)）
                    // 就永久卡住，定义等价看不见 `(mk ...).num ≡ 1`。这里对
                    // 已是构造子的基座直接投影（不先 force(SumCase)——那会强推
                    // 全部 data 字段，eval 的 ObjSel 同款快速路径）。
                    let is_ctor = v_tag(*val) == 7
                        && matches!(
                            v_xcell_of(*val),
                            XCell::Sum { .. } | XCell::SumCase { .. }
                        );
                    let v2 = if is_ctor {
                        *val
                    } else {
                        force(bump, spine, defs, metas, decl, mutable, *val)
                    };
                    if let Some(p) = project(v2, name) {
                        v = p;
                        continue;
                    }
                    if v2 == *val {
                        return v;
                    }
                    return v_xcell(bump.alloc(XCell::Obj { val: v2, name }));
                }
                XCell::Call { name, args, body } => {
                    // stale def-shape 归一：名字现被 prim 接管时，重放实参
                    // 走 prim 路径归一到与 prim 产物相同的形状（参考版
                    // force 的 Call 臂；nat_primop_symbol 预过滤 + decl 表
                    // 权威检查）
                    let name: &str = name;
                    if super::nat_primop_symbol(name).is_some()
                        && decl.get(name).is_some_and(|e| e.prim.is_some())
                    {
                        let mut acc = v_xcell(bump.alloc(XCell::Decl { name }));
                        for &(a, i) in args.iter() {
                            acc = vapp1(
                                bump, spine, &mut work, &mut vals, &mut icits, defs, metas, decl,
                                mutable, false, acc, a, i,
                            );
                        }
                        // prim 不能返回另一个 Call；Call 形态再 force 一次
                        return if v_tag(acc) == 7 && matches!(v_xcell_of(acc), XCell::Call { .. })
                        {
                            force(bump, spine, defs, metas, decl, mutable, acc)
                        } else {
                            acc
                        };
                    }
                    let bf = force(bump, spine, defs, metas, decl, mutable, *body);
                    let mut changed = bf != *body;
                    let mut new_args: Vec<(V, Icit)> = Vec::with_capacity(args.len());
                    for &(a, i) in args.iter() {
                        let af = force(bump, spine, defs, metas, decl, mutable, a);
                        if af != a {
                            changed = true;
                        }
                        new_args.push((af, i));
                    }
                    return if changed {
                        v_xcell(bump.alloc(XCell::Call {
                            name,
                            args: bump.alloc_slice_copy(&new_args),
                            body: bf,
                        }))
                    } else {
                        v
                    };
                }
                // 裸 Decl 单元：prim 以空实参试执行（各 prim 需 ≥1 实参 →
                // None 卡住；参考版 force 的 Decl 臂同款路径）
                XCell::Decl { name } => {
                    let name = *name;
                    let prim = decl.get(name).and_then(|e| e.prim);
                    match prim {
                        Some(pid) => {
                            if !prim_is_pure(pid) {
                                force_taint_bump();
                            }
                            // 复用本函数主栈（vapp1/prim 臂同款，旧实现三个新 Vec）
                            if let Some(r) = prim_exec(
                                bump,
                                spine,
                                &mut work,
                                &mut vals,
                                &mut icits,
                                defs,
                                metas,
                                decl,
                                mutable,
                                pid,
                                &[],
                            ) {
                                // S3 轮本地短路：同 Decl 链 prim 臂——结果已是
                                // 规范 WHNF，直接返回免循环重派发。
                                return force(bump, spine, defs, metas, decl, mutable, r);
                            } else {
                                return v;
                            }
                        }
                        None => return v,
                    }
                }
                // SumCase：force typ + 逐 data（副作用必须跑），变化才重建
                XCell::SumCase { typ, index, datas, is_trait } => {
                    let tf = force(bump, spine, defs, metas, decl, mutable, *typ);
                    // 是否已进入"需要重建"状态：`typ` 变了就立刻进入。
                    let mut changed = tf != *typ;
                    // **惰性分配**：`new_datas` 只在首次检测到变化时才建。
                    // 旧实现无条件 `Vec::with_capacity(datas.len())`——求和
                    // 构造子的每个字段都在堆上要一块，而"无变化"（全部字段
                    // force 后逐位不变）在 kick 里是常态，于是绝大多数
                    // SumCase force 都白付一次分配 + 释放。改成 `None` 起步、
                    // 首个变化处回填已见字段（与旧实现的回填语义逐位相同）。
                    let mut new_datas: Option<Vec<SumDataV<'a>>> = None;
                    for (i, d) in datas.iter().enumerate() {
                        let df = force(bump, spine, defs, metas, decl, mutable, d.val);
                        if changed || df != d.val {
                            changed = true;
                            let out = new_datas.get_or_insert_with(|| {
                                // 首变化：把已见未变字段按原值指针回填。
                                datas.iter().take(i)
                                    .map(|d0| SumDataV { name: d0.name, val: d0.val, icit: d0.icit })
                                    .collect()
                            });
                            out.push(SumDataV { name: d.name, val: df, icit: d.icit });
                        }
                    }
                    debug_assert_eq!(changed, new_datas.is_some());
                    return match new_datas {
                        Some(new_datas) => v_xcell(bump.alloc(XCell::SumCase {
                            typ: tf,
                            index: *index,
                            datas: bump.alloc_slice_copy(&new_datas),
                            is_trait: *is_trait,
                        })),
                        None => v,
                    };
                }
                _ => return v,
                }
            }
            _ => return v,
        }
    }
}
