use std::cell::RefCell;
use std::rc::Rc;

use rustc_hash::FxHashMap;

use crate::{list::List, parser_lib::Span};
use smol_str::SmolStr;

use super::{
    Env, Infer, Ix, Lvl, Tm, Ty, Val, VTy,
    empty_span,
    parser::syntax::Icit,
    syntax::{Locals, Pruning},
};

/// 全局 decl 表：名字 → (类型值, WHNF 值)。
///
/// 顶层定义（def / enum / 构造子）都登记在这里；项层引用用 `Tm::Decl(名字)`，
/// 求值时查表取缓存的 WHNF。递归通过"先插入指向自身的占位值、检查完再覆盖"实现。
///
/// 条目按 `Rc` 共享：`decl_insert` 的写时复制只需重建哈希桶 + 逐条 Rc 递增，
/// 不再深拷贝 `DeclEntry` 里的值（`Val` 的 clone 对 `Lam`/`Pi` 是整棵
/// `Box<Tm>` 闭包树的深拷贝、对 `LiteralIntro` 是 String 分配）。插入频次
/// 随 decl 数增长（每 def 一次），值深拷贝是其中的主项——L07 的 `strchain`
/// 参考版曾因此到 O(n²) 字节量级。
///
/// `ver` = 实例代数（性能评审 P1-2 的旁表缓存键）：`decl_insert` 每次 COW
/// 出的新实例取全局单调的唯一代数——**同 ver ⟹ 同实例**（表创建后不可变，
/// COW 只出新实例），`simpl_decl` 缓存以此判"同实例同内容"；`ver == 0` 的
/// 手工空表内容恒等（空），命中同样安全。简化表继承源的 ver——`simpl` 对
/// 自身幂等（非 Sum 条目归一为 `Decl(自身名, [])`），对简化表再简化内容
/// 不变，命中缓存的简化表语义一致。
#[derive(Debug, Clone, Default)]
pub struct Decls {
    /// crate 内可构造（mod.rs 的 simpl_decl 组装）；常规读写走 Deref(Mut)
    /// 与 `decl_insert`。
    pub(crate) map: FxHashMap<SmolStr, Rc<DeclEntry>>,
    /// 实例代数（见上）：同 ver ⟹ 同实例同内容。crate 内可读
    /// （simpl_decl 缓存键），写入只经 `decl_insert`。
    pub(crate) ver: u64,
}

impl Decls {
    pub fn new() -> Self {
        Self::default()
    }
}

impl std::ops::Deref for Decls {
    type Target = FxHashMap<SmolStr, Rc<DeclEntry>>;
    fn deref(&self) -> &FxHashMap<SmolStr, Rc<DeclEntry>> {
        &self.map
    }
}

impl std::ops::DerefMut for Decls {
    fn deref_mut(&mut self) -> &mut FxHashMap<SmolStr, Rc<DeclEntry>> {
        &mut self.map
    }
}

/// [`Decls`] 实例代数发生器（全局单调，进程级；单线程语义下仅用于保证
/// ver 不重复）。
static DECL_VERSION: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn next_decl_version() -> u64 {
    std::sync::atomic::AtomicU64::fetch_add(&DECL_VERSION, 1, std::sync::atomic::Ordering::Relaxed) + 1
}

#[derive(Clone)]
pub struct PrimFunc(pub Rc<dyn Fn(&Infer, &Decls, &[Val]) -> Option<Val>>);

impl std::fmt::Debug for PrimFunc {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "PrimFunc")
    }
}

#[derive(Debug, Clone)]
pub struct DeclEntry {
    pub ty: VTy,
    pub val: Val,
    /// L13 式 prim：builtin 的归约函数挂在 decl 条目上，而不是
    /// `Tm::Prim`/`Val::Prim` 特例。`force` 在 `Val::Decl` 上按 spine 调用。
    pub prim: Option<PrimFunc>,
    /// builtin 的 η 展示壳（仅 quote/pretty 用；不求值、不参与应用）。
    pub eta: Option<Tm>,
    /// builtin 的 Π 参数名（partial application 的 η 展开显示用）。
    pub prim_names: Option<Rc<Vec<Span<SmolStr>>>>,
    /// 自引用（递归）缓存：纯值惰性计算一次，`force` / `simpl_decl` / `unify`
    /// 不再每次展开 `Decl` 都全树扫描函数体 `Tm`。默认空，首次查询填充。
    pub self_ref: std::cell::OnceCell<bool>,
}

impl DeclEntry {
    pub(crate) fn is_self_ref(&self, name: &str) -> bool {
        *self.self_ref.get_or_init(|| super::self_ref_decl(&self.val, name, 0))
    }
}

/// 源码名表 + 撤销轨迹（L08 孪生 `bump_spine_iter.rs` 的 `name_map` +
/// `name_trail` 的参考版对应物）。
///
/// 旧实现是 `Rc<FxHashMap>` 持久表：`bind` 里 `Rc::clone` + `Rc::make_mut`
/// ——强计数恒为 2，`make_mut` 于是每次**深拷整张表**（逐键 String 分配 +
/// 逐条 Rc 递增），n 个绑定器的精化是 O(n²)。
///
/// 新实现改为"单张表 + 撤销轨迹 + 按 mark 惰性回退"：`bind`/`define` 只做
/// 一次哈希插入 + 追加一条 (名字, 旧值) 轨迹，O(1)；上下文退出不显式
/// 撤销，而在**下一次访问名字表前**把轨迹裁回本上下文的 `name_mark`——
/// 语义与持久表一致（每个 Cxt 看到的名字集 = 创建时的快照），但不再有
/// 整表拷贝。轨迹是单线程深度优先遍历的日志，(mark, 轨迹长度) 一一对应
/// 地标识一个名字表版本。
#[derive(Debug, Default)]
pub struct NameState {
    map: FxHashMap<SmolStr, Rc<(Lvl, VTy)>>,
    /// (名字, 旧值)；旧值 `None` = 该名字此前不在表里。
    trail: Vec<(SmolStr, Option<Rc<(Lvl, VTy)>>)>,
}

impl NameState {
    /// 把轨迹裁回 `mark`（= 某个上下文的基线）：逆序还原被覆盖/删除的
    /// 条目。调用方保证 `mark <= trail.len()`（mark 只会取自已发生过的
    /// 轨迹长度，且深度优先下不会访问比自身更浅的上下文之后再用更深上下文
    /// ——见 `Cxt::unwind_names` 的 debug_assert）。
    fn unwind(&mut self, mark: u32) {
        debug_assert!(
            mark as usize <= self.trail.len(),
            "unwind: mark {} 超出轨迹长度 {}",
            mark,
            self.trail.len()
        );
        while self.trail.len() > mark as usize {
            let (k, prev) = self.trail.pop().expect("unwind: 轨迹为空");
            match prev {
                Some(v) => {
                    self.map.insert(k, v);
                }
                None => {
                    self.map.remove(&k);
                }
            }
        }
    }

    /// 插入一条（名字, 层级, 类型），旧值入轨迹。
    fn insert(&mut self, k: SmolStr, v: Rc<(Lvl, VTy)>) {
        let prev = self.map.insert(k.clone(), v);
        self.trail.push((k, prev));
    }
}

#[derive(Debug, Clone)]
pub struct Cxt {
    pub env: Env, // 求值环境（局部变量，内层在前）
    pub lvl: Lvl, // 下一个 fresh 层级（unify / quote 用）
    pub locals: Locals,
    pub pruning: Pruning, // 与 env 一一对应：Some(icit) = 该槽是待插入的隐式参数
    /// 源码变量名 → (绑定层级, 类型值)，共享可变表（见 [`NameState`]）。
    /// 每次访问前先把轨迹裁回 `name_mark`，因此本上下文看到的名字集合
    /// 恒等于创建时的快照；`bind` 条目值仍是 `Rc<(Lvl, VTy)>`（O(1)）。
    names: Rc<RefCell<NameState>>,
    /// 本上下文的名字表基线（轨迹长度）。
    name_mark: u32,
    pub decl: Rc<Decls>,
}

/// 上下文局部作用域的快照（env/lvl/locals/pruning）：trait meta 创建处记忆
/// （`TraitMetaInfo`）只存这四件。**不含 decl**——`Cxt.decl` 是共享的 `Rc<Decls>`，
/// 若把它一直留在 meta 表里，`decl_insert_mut` 的 `Rc::make_mut` 会因强计数 > 1
/// 退化成每个 def 深拷整张 decl 表（性能评审 P0 优化被反转）。求解时用当时的
/// 上下文提供 decl/名字表，经 [`Cxt::with_saved_scope`] 重挂本快照。
#[derive(Debug, Clone)]
pub(crate) struct CxtScope {
    pub(crate) env: Env,
    pub(crate) lvl: Lvl,
    pub(crate) locals: Locals,
    pub(crate) pruning: Pruning,
}

/// `(name : dom) -> cod` 的 Tm 层 Π 链（builtin 注册期类型描述用）。
fn tm_pi(name: &str, dom: Tm, cod: Tm) -> Tm {
    Tm::Pi(
        empty_span(SmolStr::new(name)),
        Icit::Expl,
        Rc::new(dom),
        Rc::new(cod),
    )
}

/// `(String ->)^n ret` 的 Tm 层 Π 链——builtin 参数类型全部是 String。
fn str_pi(params: &[&str], ret: Tm) -> Tm {
    params
        .iter()
        .rev()
        .fold(ret, |cod, name| tm_pi(name, Tm::LiteralType, cod))
}

/// `string_to_global_type Var(ix)`——de Bruijn 引用第 ix 个前导参数
/// （动态类型：check 期求值时查 decl 表取登记类型；未登记名 → 卡住
/// Decl 逃逸舱口）。
fn st2g_app(ix: u32) -> Tm {
    Tm::App(
        Box::new(Tm::Decl(SmolStr::new("string_to_global_type"))),
        Box::new(Tm::Var(Ix(ix))),
        Icit::Expl,
    )
}

impl Cxt {
    /// builtin 注册表（L06 全组移植）：`String` 类型 + string /
    /// report_check_issue / string_to_global_type / 可变全局族 / 文件 IO
    /// 族。归约统一在 `Infer::force` 的 `prim_reduce`（L07 的 force 触发
    /// 语义；L06 是应用时触发）。
    ///
    /// 注册顺序敏感：`string_to_global_type` 必须先于引用它的 global 族
    /// （其类型的闭包体在 check 期才查表，但防御性保持 L06 顺序）。
    pub fn new(infer: &Infer) -> Self {
        let mut cxt = Self::empty();
        cxt.decl_insert_mut(
            "String",
            DeclEntry { prim: None, eta: None, prim_names: None, self_ref: std::cell::OnceCell::new(),
                ty: Val::U(0),
                val: Val::LiteralType,
            },
        );
        cxt.add_builtin(infer, "string_concat", str_pi(&["x", "y"], Tm::LiteralType))
            .add_builtin(infer, "str_eq", str_pi(&["x", "y"], Tm::LiteralType))
            .add_builtin(infer, "str_indent2", str_pi(&["x"], Tm::LiteralType))
            .add_builtin(
                infer,
                "report_check_issue",
                str_pi(&["code", "module", "signal", "message"], Tm::U(0)),
            )
            .add_builtin(infer, "string_to_global_type", str_pi(&["x"], Tm::U(0)))
            // 组合环检测（hdl-check-graph）：边表以 `dst|src|cross|leaves` 的换行串到达；
            // 报告写进 CheckIssues 通道（HDL030 / HDL031）。见 `comb_cycles`。
            .add_builtin(
                infer,
                "check_comb_cycles",
                str_pi(&["module", "edges"], Tm::U(0)),
            )
            .add_builtin(
                infer,
                "create_global",
                tm_pi("x", Tm::LiteralType, tm_pi("y", st2g_app(0), Tm::U(0))),
            )
            .add_builtin(
                infer,
                "change_mutable",
                tm_pi(
                    "x",
                    Tm::LiteralType,
                    tm_pi("f", tm_pi("_", st2g_app(0), st2g_app(1)), Tm::U(0)),
                ),
            )
            .add_builtin(
                infer,
                "get_global",
                tm_pi("x", Tm::LiteralType, st2g_app(0)),
            )
            .add_builtin(
                infer,
                "get_global_default",
                tm_pi(
                    "x",
                    Tm::LiteralType,
                    tm_pi("z", st2g_app(0), st2g_app(1)),
                ),
            )
            .add_builtin(
                infer,
                "change_mutable_default",
                tm_pi(
                    "x",
                    Tm::LiteralType,
                    tm_pi(
                        "f",
                        tm_pi("_", st2g_app(0), st2g_app(1)),
                        tm_pi("z", st2g_app(1), Tm::U(0)),
                    ),
                ),
            )
            .add_builtin(
                infer,
                "file_read_all_text",
                str_pi(&["path"], Tm::LiteralType),
            )
            .add_builtin(
                infer,
                "file_write_all_text",
                str_pi(&["path", "content"], Tm::U(0)),
            )
            .add_builtin(
                infer,
                "file_append_all_text",
                str_pi(&["path", "content"], Tm::U(0)),
            )
            .add_builtin(infer, "file_exists", str_pi(&["path"], Tm::LiteralType))
            .add_builtin(infer, "file_delete", str_pi(&["path"], Tm::U(0)))
    }

    /// 注册一个 builtin（L13 式）：类型求值后挂在 decl 条目上，归约函数
    /// `PrimFunc` 也挂在同一张表；值只是 `Val::Decl(自身名)` 的中性占位。
    /// 应用后的实参由 spine 到达 `force`，由 `prim_reduce` 直接消费；
    /// 不再生成 `Tm::Prim`/`Val::Prim` 特例。
    fn add_builtin(mut self, infer: &Infer, name: &str, ty_tm: Tm) -> Self {
        // Π 链参数名（η 展示壳用）先取出来。
        let mut names = Vec::new();
        let mut cur = &ty_tm;
        while let Tm::Pi(n, _, _, body) = cur {
            names.push(n.clone());
            cur = body.as_ref();
        }
        let ty = infer.eval(&self.decl, &List::new(), &ty_tm);
        let nm = SmolStr::new(name);
        let prim_name = nm.clone();
        let prim = PrimFunc(Rc::new(move |infer: &Infer, decl: &Decls, args: &[Val]| {
            infer.prim_reduce(decl, &prim_name, args)
        }));
        // η 展示壳：`λ p1 … pn. ((Decl 名 p1) … pn)`，仅 quote/pretty 用。
        let mut eta = Tm::Decl(nm.clone());
        let n = names.len() as u32;
        for k in 0..n {
            eta = Tm::App(
                Box::new(eta),
                Box::new(Tm::Var(Ix(n - 1 - k))),
                Icit::Expl,
            );
        }
        for p in names.iter().rev() {
            eta = Tm::Lam(p.clone(), Icit::Expl, Rc::new(eta));
        }
        let val = Val::Decl(nm.clone(), List::new());
        self.decl_insert_mut(
            nm,
            DeclEntry { ty, val, prim: Some(prim), eta: Some(eta), prim_names: Some(Rc::new(names)), self_ref: std::cell::OnceCell::new() },
        );
        self
    }
    /// `nat.typort` 装载之后的 Nat 基元注册（L13 `register_nat_builtins` 的同位移植）。
    ///
    /// 只注册本层**尚无同名 def** 的三个（名字解析缺它们就装不进 HDL prelude）：
    /// `nat_to_dec` / `width_range` / `nat_is_ground`。算术族（`nat_add` 等）保持
    /// prelude 的递归 def：本层没有原生 `Val::Nat`，换成基元会改变卡住 match 的形状，
    /// 反而破坏既有证明（见 `docs/L13a-move-2026-12-13.md`）。
    /// `bool.typort` 装载之后把 `str_eq` 重注册成 `String → String → Boolean`
    /// （L13 的契约）：HDL prelude 用 `match str_eq(…) { case true … }`，
    /// 返回 String 的话 match 的对象不是和类型。`prim_reduce` 里同一实现会
    /// 检测 `Boolean` 是否已定义来决定结果形式，因此两种签名下都自洽。
    pub fn register_str_eq_bool(infer: &Infer, cxt: Self) -> Self {
        cxt.add_builtin(
            infer,
            "str_eq",
            str_pi(&["x", "y"], Tm::Decl(SmolStr::new("Boolean"))),
        )
    }
    /// `vconnT`（Verilog-compat 命名端口连接）的注册：签名提到 `ModuleTree`/`Expr`，
    /// 只能在 HDL prelude 之后注册（L13 `register_vconn_builtin` 同位）。
    pub fn register_vconn_builtin(infer: &Infer, cxt: Self) -> Self {
        let mt = Tm::Decl(SmolStr::new("ModuleTree"));
        let ex = Tm::Decl(SmolStr::new("Expr"));
        cxt.add_builtin(
            infer,
            "vconnT",
            tm_pi(
                "childTree",
                mt,
                tm_pi("port", ex.clone(), tm_pi("sig", ex, Tm::U(0))),
            ),
        )
    }
    pub fn register_nat_builtins(infer: &Infer, cxt: Self) -> Self {
        let nat = Tm::Decl(SmolStr::new("Nat"));
        cxt.add_builtin(infer, "nat_to_dec", tm_pi("n", nat.clone(), Tm::LiteralType))
            .add_builtin(infer, "width_range", tm_pi("w", nat.clone(), Tm::LiteralType))
            .add_builtin(
                infer,
                "nat_is_ground",
                tm_pi("w", nat, Tm::Decl(SmolStr::new("Boolean"))),
            )
    }
    pub fn empty() -> Self {
        Cxt {
            env: List::new(),
            lvl: Lvl(0),
            locals: Locals::Here,
            pruning: List::new(),
            names: Rc::new(RefCell::new(NameState::default())),
            name_mark: 0,
            decl: Rc::new(Decls::new()),
        }
    }

    /// 名字表访问前统一入口：把共享轨迹裁回本上下文的基线（惰性回滚）。
    /// 深度优先遍历下这是幂等的零/常数开销；跨兄弟作用域时把对方残留的
    /// 绑定逐条还原（每条只还原一次，均摊 O(1)）。
    #[inline]
    fn unwind_names(&self) {
        self.names.borrow_mut().unwind(self.name_mark);
    }

    /// 查一个源码局部名（局部 binder 优先于 decl 表）：返回
    /// `(绑定层级, 类型值)` 的共享条目（克隆 = 一次 Rc 递增）。
    pub fn lookup_src(&self, n: &str) -> Option<Rc<(Lvl, VTy)>> {
        self.unwind_names();
        self.names.borrow().map.get(n).cloned()
    }

    /// 冻结当前可见的源码名表，返回一个**不与活动上下文共享 trail** 的
    /// 独立快照。仅 canonical quickfix 用：搜索闭包会在错误返回之后才被
    /// 调用，届时原 Cxt 的 `name_mark` 早已被后续 unwinding 复用/截断，
    /// 直接克隆原 Cxt 会读到错的名字表。env/pruning/decl 本来就是不可变
    /// 值/Rc 快照，只有 names 的可变 trail 需要单独复制。
    pub(crate) fn detached_snapshot(&self) -> Cxt {
        self.unwind_names();
        let map = self.names.borrow().map.clone();
        Cxt {
            env: self.env.clone(),
            lvl: self.lvl,
            locals: self.locals.clone(),
            pruning: self.pruning.clone(),
            names: Rc::new(RefCell::new(NameState { map, trail: Vec::new() })),
            name_mark: 0,
            decl: Rc::clone(&self.decl),
        }
    }

    /// [`Self::detached_snapshot`] 的 canonical-quickfix 变体：`decl` 先放一个
    /// 空占位，不持有 `self.decl` 的 Rc。
    ///
    /// `meta_search` 里的快照会一直活到 def 收尾（只有无解洞才取用）。若它
    /// 持有洞当时的 decl 表，下一个 def 的 `decl_insert_mut` 会看到 `Rc` 强计数
    /// > 1 而把整张 decl 表深拷一遍——2000-hole 压力源里 collect=true 的
    /// +61% 主要就是这个 O(#decls) COW（每个 def 一次），而不是快照本身。
    /// 取用点（elaboration.rs 的未解洞错误）在同一个 def 的 `cxt` 上把 `decl`
    /// 补回：def 体内只有检查前的递归占位会写 decl，且该名字已由
    /// `avoid_recurse` 排除，所以补回后的候选集与洞当时一致。
    pub(crate) fn detached_snapshot_without_decl(&self) -> Cxt {
        let mut c = self.detached_snapshot();
        c.decl = Rc::new(Decls::new());
        c
    }

    /// 源码名是否已在本作用域绑定（`Enum.case` 限定构造子快捷路径的
    /// 局部遮蔽判定用）。
    pub fn has_src(&self, n: &str) -> bool {
        self.unwind_names();
        self.names.borrow().map.contains_key(n)
    }

    /// 用 `self` 的**层级/环境**（入口上下文）配上 `other` 的**声明表**返回。
    ///
    /// 声明臂（如 `impl`）在检查方法体时只**临时** bind 参数；登记表要保留，
    /// 但层级绝不能泄进后续 decl——prelude 每处理一个 impl 就 +1 层，累积到
    /// ~200 层后每个 `fresh_meta` 都带巨型 pruning spine，`unify`/`invert` 解不动
    /// （07-registers / 27-blackbox / 18-utils 的深 spine 症状同源）。
    /// 只克隆局部作用域与名字表基线，`decl` 换为一张全新的空表（不持有源表 Rc）。
    /// 用于 `infer_owned` 跨 `decl_insert_mut` 保存入口作用域而不抬升 `decl` 强计数
    /// （强计数 > 1 会让 `Rc::make_mut` 每次都深拷整张声明表）。
    pub(crate) fn scope_clone_detached_decl(&self) -> Cxt {
        Cxt {
            env: self.env.clone(),
            lvl: self.lvl,
            locals: self.locals.clone(),
            pruning: self.pruning.clone(),
            names: Rc::clone(&self.names),
            name_mark: self.name_mark,
            decl: Rc::new(Decls::new()),
        }
    }

    pub fn with_decl_from(&self, other: &Cxt) -> Cxt {
        let mut c = self.clone();
        c.decl = other.decl.clone();
        c
    }

    /// 抓一份当前局部作用域的快照（不含 decl/名字表）。
    pub(crate) fn scope_snapshot(&self) -> CxtScope {
        CxtScope {
            env: self.env.clone(),
            lvl: self.lvl,
            locals: self.locals.clone(),
            pruning: self.pruning.clone(),
        }
    }

    /// 用 `self` 的 decl 与名字表（诊断用）重挂 `scope` 里保存的局部作用域。
    /// 供 trait meta 在创建上下文之外（如 def 体检查完后的 `solve_multi_trait`）
    /// 以创建处 lvl/env 求解/求值实例项。
    pub(crate) fn with_saved_scope(&self, scope: &CxtScope) -> Cxt {
        Cxt {
            env: scope.env.clone(),
            lvl: scope.lvl,
            locals: scope.locals.clone(),
            pruning: scope.pruning.clone(),
            names: Rc::clone(&self.names),
            name_mark: self.name_mark,
            decl: self.decl.clone(),
        }
    }

    pub fn decl(&self) -> &Decls {
        &self.decl
    }

    pub fn decl_get(&self, k: &str) -> Option<&DeclEntry> {
        self.decl.get(k).map(|e| &**e)
    }

    /// 写入一个 decl。写时复制：Rc 共享时才克隆整表，父上下文不受影响——
    /// 这正是递归定义需要的"占位只对本定义的检查可见"。表克隆是逐条 `Rc`
    /// 递增 + 重建哈希桶（条目本身共享，不深拷贝值）。新实例取唯一代数
    /// （`ver`，见 [`Decls`] 文档）。
    /// 就地写入一个 decl（顺序声明路径专用）：调用方持有 `Cxt` 所有权，
    /// 表的 `Rc` 强计数为 1，`Rc::make_mut` 原地写，不深拷整表。
    ///
    /// 这是 L13 参考版 `fake_bind`/`decl` 就地写模式在 L07 的对应物。
    /// 旧 [`Cxt::decl_insert`] 先 `self.decl.clone()` 再 `Rc::make_mut`，
    /// 强计数恒为 2 ⇒ 每个顶层 def 都深拷一次整张 decl 表（strchain/global
    /// 这类每 k 翻倍生成 2^(k+1) 个 def 的负载上是 O(D²) 放大器）。
    pub fn decl_insert_mut(&mut self, k: impl Into<SmolStr>, e: DeclEntry) {
        let d = Rc::make_mut(&mut self.decl);
        d.ver = next_decl_version();
        d.insert(k.into(), Rc::new(e));
    }

    /// 持久化插入包装（保持 `&Cxt` 调用方兼容）：浅克隆上下文后就地写。
    pub fn decl_insert(&self, k: impl Into<SmolStr>, e: DeclEntry) -> Self {
        let mut cxt = self.clone();
        cxt.decl_insert_mut(k, e);
        cxt
    }

    pub fn names(&self) -> List<SmolStr> {
        fn go(locals: &Locals) -> List<SmolStr> {
            match locals {
                Locals::Here => List::new(),
                Locals::Define(locals, name, _, _) => go(locals).prepend(name.data.clone()),
                Locals::Bind(locals, name, _) => go(locals).prepend(name.data.clone()),
            }
        }
        go(&self.locals)
    }

    /// 引入一个源码变量（模式绑定 / λ 参数 / Π 域）：env 压入 fresh rigid。
    ///
    /// 名字表 O(1)：先裁轨迹回本上下文基线（丢弃兄弟作用域残留），插入
    /// `(名字 → 本层级/类型)` 并把旧值追加进轨迹；子上下文只带新的
    /// `name_mark`（= 轨迹长度）。语义等价于旧持久表（条目仍是共享 Rc，
    /// 无 `Val` 深拷贝），但不再每次 `Rc::make_mut` 深拷整张表。
    pub fn bind(&self, x: Span<SmolStr>, a_quote: Rc<Tm>, a: VTy) -> Self {
        let name_mark = {
            let mut s = self.names.borrow_mut();
            s.unwind(self.name_mark);
            s.insert(x.data.clone(), Rc::new((self.lvl, a)));
            s.trail.len() as u32
        };
        Cxt {
            env: self.env.prepend(Val::vvar(self.lvl)),
            lvl: self.lvl + 1,
            locals: Locals::Bind(Rc::new(self.locals.clone()), x, a_quote),
            pruning: self.pruning.prepend(Some(Icit::Expl)),
            names: Rc::clone(&self.names),
            name_mark,
            decl: self.decl.clone(),
        }
    }

    /// 引入一个"编译器插入"的绑定器（非 λ 项 against 隐式 Π 时）：不进名字表。
    pub fn new_binder(&self, x: Span<SmolStr>, a_quote: Rc<Tm>) -> Self {
        Cxt {
            env: self.env.prepend(Val::vvar(self.lvl)),
            lvl: self.lvl + 1,
            locals: Locals::Bind(Rc::new(self.locals.clone()), x, a_quote),
            pruning: self.pruning.prepend(Some(Icit::Expl)),
            names: Rc::clone(&self.names),
            name_mark: self.name_mark,
            decl: self.decl.clone(),
        }
    }

    /// let 绑定：env 压入定义的值，pruning 对应槽为 None（后续隐式插入不再经过它）。
    pub fn define(&self, x: Span<SmolStr>, t: Rc<Tm>, vt: Val, a: Rc<Ty>, va: VTy) -> Self {
        let name_mark = {
            let mut s = self.names.borrow_mut();
            s.unwind(self.name_mark);
            s.insert(x.data.clone(), Rc::new((self.lvl, va)));
            s.trail.len() as u32
        };
        Cxt {
            env: self.env.prepend(vt),
            lvl: self.lvl + 1,
            locals: Locals::Define(Rc::new(self.locals.clone()), x, a, t),
            pruning: self.pruning.prepend(None),
            names: Rc::clone(&self.names),
            name_mark,
            decl: self.decl.clone(),
        }
    }

    /// 把精化替换 σ 施加到上下文（dpm-nbe `subst sub ctx`）：env 槽与
    /// 名字表类型包 `VSub`；lvl / locals / pruning / decl 不动——
    /// **槽位布局（= 运行时布局）不变**，被解变量仍在原槽位，读点经
    /// force 展开看到解。σ 为空时零开销直通。
    ///
    /// 名字表按轨迹改写：现有条目（父链 + 本作用域）逐条换成包了 `VSub`
    /// 的新条目并记录旧值，`name_mark` 指到轨迹新长度；父上下文下次访问
    /// 时惰性还原（与 `bind`/`define` 同一机制）。
    pub fn subst_cxt(&self, sub: &Rc<super::Subst>) -> Self {
        if sub.is_empty() {
            return self.clone();
        }
        let wrap = |v: &super::Val| super::Val::VSub(Rc::new(v.clone()), sub.clone());
        let name_mark = {
            let mut s = self.names.borrow_mut();
            s.unwind(self.name_mark);
            // 宇宙 `Type n` 不含任何刚性变量，包裹 `VSub` 对它是纯恒等——跳过这些条目
            // 可省去 Rc 分配、HashMap 重写与 trail 还原（普通 let 变量的类型也常是 Type n）。
            let entries: Vec<(SmolStr, Rc<(Lvl, VTy)>)> =
                s.map
                    .iter()
                    .filter(|(_, v)| !matches!(v.1, super::Val::U(_) | super::Val::LiteralType))
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
            for (k, e) in entries {
                let new_e = Rc::new((e.0, wrap(&e.1)));
                let prev = s.map.insert(k.clone(), new_e);
                s.trail.push((k, prev));
            }
            s.trail.len() as u32
        };
        Cxt {
            env: self.env.map(wrap),
            lvl: self.lvl,
            locals: self.locals.clone(),
            pruning: self.pruning.clone(),
            names: Rc::clone(&self.names),
            name_mark,
            decl: self.decl.clone(),
        }
    }

    /// 当前上下文里"真变量"（bind 槽，env 槽仍指向自身 vvar）的层级集合：
    /// 这些是模式特化方程可以求解的对象。let 定义槽（槽里是值不是
    /// vvar）天然不在其中。嵌套 match 的入口上下文可能已被外层精化
    /// 包裹（`subst_cxt`）——解包 VSub 看**槽的原始形态**；外层已解变量
    /// 也按 raw 层级进入基线（无害：方程里它不再以 bare rigid 出现，
    /// force 在读点已展开）。
    pub fn bind_slots(&self) -> Vec<Lvl> {
        let n = self.lvl.0;
        self.env
            .iter()
            .enumerate()
            .filter_map(|(i, v)| {
                let mut raw = v;
                while let Val::VSub(inner, _) = raw {
                    raw = inner;
                }
                match raw {
                    Val::Rigid(l, sp) if sp.is_empty() && l.0 + (i as u32) + 1 == n => Some(*l),
                    _ => None,
                }
            })
            .collect()
    }
}
