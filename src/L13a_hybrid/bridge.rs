//! L13 parser AST → L12 编译器 AST 的桥。
//!
//! 这是 L13a 实验的核心：两套 AST 不是同一份代码的复制（L13 在 L12 之后又
//! 加了 package/import/class、原生 Nat、trait supertrait/默认方法、inherent
//! impl、`Raw::Tm` 预检查项等），桥的**每一条“无法表示”都是实验结论**。
//!
//! 策略：**不 panic**。无法表示的声明记进 [`BridgeReport`] 后跳过，让文件里
//! 其余声明继续精化；子项（`Raw`）无法表示时整条声明跳过（L12 的 Raw 是树，
//! 没有“部分表示”的位置）。
//!
//! 信息损失逐条对应 `docs/l13a-hybrid-report-2026-12-01.md` §2 的表格。

use std::collections::BTreeMap;

use smol_str::SmolStr;

use crate::parser_lib::{Span, ToSpan};

use super::ast;
use super::parser::syntax as s13;

/// 一条被跳过的顶层声明。
#[derive(Clone, Debug)]
pub struct DroppedDecl {
    /// L13 侧声明类别（`def` / `enum` / `trait` / `impl` / `package` / ...）。
    pub kind: String,
    /// 跳过原因（`ast-loss:nat`、`ast-loss:package-import`、...）。
    pub why: String,
    pub span: Span<()>,
}

/// 会**改变判定结果**的损失类别（verdict 读 `semantic_losses`）。
///
/// 判据只有一条：丢掉这项信息，会不会让一个坏程序被接受？
///
/// - `impl-static-method`：L13 的 `static def` 不挂 `this`、挂类型名空间；
///   L12 的 impl 方法一律按 this 接收者登记 ⇒ static 方法退化成实例方法，
///   **错误的函数体实现了 trait 方法**。
/// - `impl-from-class`：class 展开出的 impl 方法序不等于 trait 字段序，而 L12
///   按声明序位置应用 ⇒ 方法体可能绑到错误的字段（L13 用按 trait 字段序的
///   `sort_by_key`，桥里没有这一步）。
/// - `trait-supertraits`：supertrait 整条丢 ⇒ L13 的**环检测**随之消失，
///   环状 supertrait 从「报错」变成「接受」；supertrait 方法也不并入记录。
/// - `named-arg`：`Either::Name` 降级为位置隐参 ⇒ 多隐参构造子上
///   `cons[b=b0](..)` 会绑到第一个隐参（L13 按 pattern 上的名字绑定）。
///
/// 不在此列的（`obj-empty-field` / `sum-struct-flag` / `enum-is-trait` 等）
/// 只影响显示或诊断位置，丢掉不改变判定，故不阻塞 verdict。
const SEMANTIC_LOSS_KINDS: &[&str] = &[
    "impl-static-method",
    "impl-from-class",
    "trait-supertraits",
    "named-arg",
];
/// 桥的记账。
#[derive(Clone, Debug, Default)]
pub struct BridgeReport {
    /// 被跳过的顶层声明（逐条保留，便于报告取证）。
    pub dropped: Vec<DroppedDecl>,
    /// 字段级信息损失计数：类别 → 次数。
    pub loss_counts: BTreeMap<String, usize>,
    /// 前若干条损失明细（类别 + 具体内容），避免报告只给总数。
    pub loss_samples: Vec<(String, String)>,
    /// **语义级**损失：会改变判定结果的损失（不是只影响显示/诊断的那种）。
    ///
    /// 为什么单列一张表：`loss_counts` 混着两类完全不同的东西——
    /// `sum-struct-flag`（只影响渲染）、`obj-empty-field`（诊断位置）丢掉无妨；
    /// 而 `impl-static-method`（static 退化成实例方法 ⇒ 错误的函数体实现
    /// trait 方法）、`impl-from-class`（方法序可能与 trait 字段序不符 ⇒ 把 A
    /// 的方法体绑到 B 字段）、`trait-supertraits`（L13 的环检测随之消失）丢掉
    /// 会让**坏程序通过**。两类混在一起时，任何「把 loss 纳入 verdict」的
    /// 做法都会误伤前者，于是此前谁也没纳入——那几项就一直是静默通道。
    /// 现在按类别分开记，verdict 只读本表。
    pub semantic_losses: Vec<(String, String)>,
    /// 最近一次导致 `raw` 失败的原因（`decl` 用它给 DroppedDecl 归因）。
    last_unsupported: Option<String>,
    /// class 展开产生的**额外**声明（一条 class 会展开成 struct + create +
    /// inherent impl + trait impls 多条），由 [`decl_multi`] 收走。
    pub class_expansions: Vec<Vec<ast::Decl>>,
}

impl BridgeReport {
    /// [`decl`] 的方法形式（调用点更顺：`report.decl(d)`）。
    pub fn decl(&mut self, d: s13::Decl) -> Option<ast::Decl> {
        decl(self, d)
    }

    /// 一条 L13 声明 → **若干** L12 声明（class 是唯一的一对多来源）。
    pub fn decl_multi(&mut self, d: s13::Decl) -> Vec<ast::Decl> {
        self.class_expansions.clear();
        let one = decl(self, d);
        let extra = std::mem::take(&mut self.class_expansions);
        let mut out: Vec<ast::Decl> = extra.into_iter().flatten().collect();
        if let Some(x) = one {
            out.insert(0, x);
        }
        out
    }

    fn loss(&mut self, kind: &str, detail: impl Into<String>) {
        *self.loss_counts.entry(kind.to_owned()).or_insert(0) += 1;
        let detail = detail.into();
        if self.loss_samples.len() < 64 {
            self.loss_samples.push((kind.to_owned(), detail.clone()));
        }
        // 会改变判定的一类额外记进 `semantic_losses`（verdict 只读它）。
        // 分类依据见字段文档；新增 loss 类别时必须先回答「丢掉它会不会让
        // 坏程序通过」，会则加进这张白名单。
        if SEMANTIC_LOSS_KINDS.contains(&kind) {
            self.semantic_losses.push((kind.to_owned(), detail));
        }
    }

    fn unsupported(&mut self, why: &str) -> Option<ast::Raw> {
        self.last_unsupported = Some(why.to_owned());
        None
    }

    fn drop_decl(&mut self, kind: &str, why: impl Into<String>, span: Span<()>) {
        self.dropped.push(DroppedDecl { kind: kind.to_owned(), why: why.into(), span });
    }

    /// CSV / 终端用的一行摘要：`dropped[package=1,import=2] loss[nat=1,...]`。
    pub fn summary(&self) -> String {
        let mut drops: BTreeMap<&str, usize> = BTreeMap::new();
        for d in &self.dropped {
            *drops.entry(d.why.as_str()).or_insert(0) += 1;
        }
        let drop_s = drops
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect::<Vec<_>>()
            .join(",");
        let loss_s = self
            .loss_counts
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect::<Vec<_>>()
            .join(",");
        if drop_s.is_empty() && loss_s.is_empty() {
            "clean".to_owned()
        } else if drop_s.is_empty() {
            format!("loss[{loss_s}]")
        } else if loss_s.is_empty() {
            format!("dropped[{drop_s}]")
        } else {
            format!("dropped[{drop_s}] loss[{loss_s}]")
        }
    }
}


/// class 的字段类型表：与 `expand_class_decls` 的 `fields` 参数同形
/// （字段名 + 类型 Raw）。未注解字段给 `Raw::Hole`（`prechecked: None` 路径下
/// create 体会重新精化这些值，hole 由那里的 check 解出真实类型）。
fn class_field_types(
    report: &mut BridgeReport,
    items: &[s13::ClassItem],
) -> Option<Vec<(Span<SmolStr>, s13::Raw)>> {
    let mut out = Vec::new();
    for item in items {
        // `expand_class_decls` 取的是 L13 侧的 Raw（它内部再交给本桥转换），
        // 故这里原样透传，只做 Hole 归一。
        if let s13::ClassItem::Field(n, t, _) = item {
            out.push((n.clone(), t.clone()));
        }
    }
    Some(out)
}

/// 数字字面量展开用的 `Nat` 枚举名（仓库内稳定契约：
/// `src/prelude/core/nat.typort` 的 `enum Nat { zero  succ(n: Nat) }`）。
const NAT_ENUM: &str = "Nat";

fn empty_smol_span() -> Span<SmolStr> {
    Span { data: SmolStr::new(""), start_offset: 0, end_offset: 0, path_id: 0 }
}

/// L13 `Either` → L12 `Icit`。`Either::Name(_)`（命名隐参 / 命名隐式子模式）
/// 在 L12 侧没有名字，按 L13 自己的 `to_icit()` 口径降为 `Impl`。
fn icit(report: &mut BridgeReport, e: s13::Either) -> ast::Icit {
    match e {
        s13::Either::Icit(s13::Icit::Impl) => ast::Icit::Impl,
        s13::Either::Icit(s13::Icit::Expl) => ast::Icit::Expl,
        // 只在必须给出 Icit 的位置（Pi 头 / 模式 icit）降级：L12 的 AST 那两处
        // 没有名字槽。App / Lam 的 Either 走 either_to_l12，名字得以保留。
        s13::Either::Name(n) => {
            report.loss("named-arg", format!("Either::Name({}) → Impl", n.data));
            ast::Icit::Impl
        }
    }
}

/// Either 的无损桥。L12 的 ast::Either 本来就有 Name 变体，且它的 elaborator
/// 早已实现按名字查找隐参（insert_until_name，错误文案 no named implicit arg）。
/// 早期实现把 Name 一律擦成 Impl，于是 id[NoSuchBinder = Nat] zero 这类不存在
/// 的命名隐参会被当成位置隐参而静默接受；反过来，合法的乱序具名实参也会被
/// 当成位置顺序误拒。
fn either_to_l12(e: s13::Either) -> ast::Either {
    match e {
        s13::Either::Icit(s13::Icit::Impl) => ast::Either::Icit(ast::Icit::Impl),
        s13::Either::Icit(s13::Icit::Expl) => ast::Either::Icit(ast::Icit::Expl),
        s13::Either::Name(n) => ast::Either::Name(n),
    }
}

/// 顶层声明桥。返回 `None` = 该声明被跳过（原因已记账）。
pub fn decl(report: &mut BridgeReport, d: s13::Decl) -> Option<ast::Decl> {
    let span = decl_span(&d);
    let kind = decl_kind(&d);
    report.last_unsupported = None;
    let out = decl_inner(report, d);
    if out.is_none() {
        // 子项不可表示（nat / prechecked / ...）导致的跳过在这里归因；package
        // 等“主动丢弃”的 arm 已在内部记账，`last_unsupported` 保持 None。
        if let Some(why) = report.last_unsupported.clone() {
            report.drop_decl(&kind, why, span);
        }
    }
    out
}

fn decl_inner(report: &mut BridgeReport, d: s13::Decl) -> Option<ast::Decl> {
    let span = decl_span(&d);
    let kind = decl_kind(&d);
    match d {
        // ── L12 没有命名空间：package/import 只能丢 ─────────────────────────
        s13::Decl::Package { path } => {
            let path = path
                .iter()
                .map(|s| s.data.as_str())
                .collect::<Vec<_>>()
                .join(".");
            report.drop_decl(&kind, "ast-loss:package-import", span);
            report.loss("package", path);
            None
        }
        s13::Decl::Import { prefix, names, wildcard } => {
            report.drop_decl(&kind, "ast-loss:package-import", span);
            report.loss(
                "import",
                format!(
                    "{}{}{}",
                    prefix.join("."),
                    if prefix.is_empty() { "" } else { "." },
                    if wildcard { "_".to_owned() } else { names.join(",") }
                ),
            );
            None
        }
        // ── class：Route A —— 走 parser 的 `expand_class_decls`（无预检查路径）──
        //
        // L12 的 `Decl` 里没有 `Class`，所以把 class 在这里展开成它本来就会
        // 展开出的那串声明（struct + def Name.create + inherent impl + trait
        // impls），全部用 L12 的 AST 表达。`prechecked: None` 走 Raw 回退路径：
        // 不做 Phase A 复用，字段值会在 create 体里**重新精化一次**（语义等价，
        // 只损失 class 的那个性能优化）。
        s13::Decl::Class { name, params, items, traits } => {
            let struct_field_types = class_field_types(report, &items)?;
            let decls = super::parser::expand_class_decls(
                name.clone(),
                params,
                items,
                traits,
                struct_field_types,
                None,
            );
            report.loss("class", name.data.to_string());
            let mut out: Vec<ast::Decl> = Vec::new();
            for d in decls {
                match decl_inner(report, d) {
                    Some(x) => out.push(x),
                    None => {
                        report.drop_decl(&kind, "ast-loss:class-inner", span);
                        return None;
                    }
                }
            }
            // 展开后是多条声明，桥的 `Option<ast::Decl>` 装不下：
            // 调用点用 `decl_multi` 走这条分支（见 bridge 文档）。
            report.class_expansions.push(out);
            None
        }
        // ── Derive 应由 parser 的 expand_derives 消掉；到达即内部错误 ───────
        s13::Decl::Derive { traits, .. } => {
            report.drop_decl(&kind, "internal:derive-unexpanded", span);
            report.loss(
                "derive",
                traits.iter().map(|t| t.data.as_str()).collect::<Vec<_>>().join(","),
            );
            None
        }
        s13::Decl::Def { name, params, ret_type, body } => {
            let params = bridge_params(report, params)?;
            let ret_type = raw(report, ret_type)?;
            let body = raw(report, body)?;
            Some(ast::Decl::Def { name, params, ret_type, body })
        }
        s13::Decl::Println(r) => Some(ast::Decl::Println(raw(report, r)?)),
        s13::Decl::Enum { is_trait, name, params, cases } => {
            if is_trait {
                report.loss("enum-is-trait", name.data.to_string());
            }
            let params = bridge_params(report, params)?;
            let mut out_cases = Vec::with_capacity(cases.len());
            for (cn, fields, ret) in cases {
                let mut out_fields = Vec::with_capacity(fields.len());
                for (fname, fty, ficit) in fields {
                    out_fields.push((
                        fname,
                        raw(report, fty)?,
                        match ficit {
                            s13::Icit::Impl => ast::Icit::Impl,
                            s13::Icit::Expl => ast::Icit::Expl,
                        },
                    ));
                }
                out_cases.push((cn, out_fields, match ret {
                    Some(r) => Some(raw(report, r)?),
                    None => None,
                }));
            }
            Some(ast::Decl::Enum { name, params, cases: out_cases })
        }
        s13::Decl::TraitDecl { name, params, supertraits, methods, assoc_defaults } => {
            // L12 的 trait = 「方法签名的 enum」，没有 supertrait / 关联类型 /
            // 默认方法体。三者都只能丢。
            if !supertraits.is_empty() {
                report.loss(
                    "trait-supertraits",
                    format!(
                        "{}: {}",
                        name.data,
                        supertraits.iter().map(|s| s.data.as_str()).collect::<Vec<_>>().join(",")
                    ),
                );
            }
            if !assoc_defaults.is_empty() {
                report.loss(
                    "trait-assoc-defaults",
                    format!(
                        "{}: {}",
                        name.data,
                        assoc_defaults.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>().join(",")
                    ),
                );
            }
            let params = bridge_params(report, params)?;
            let mut out_methods = Vec::with_capacity(methods.len());
            for (mname, mparams, mret, mbody) in methods {
                // 默认体随签名一起带给 elab_impl（impl 缺方法时填充；2026-12-09）。
                let mbody = match mbody {
                    Some(b) => Some(raw(report, b)?),
                    None => None,
                };
                let mparams = bridge_params(report, mparams)?;
                let mret = raw(report, mret)?;
                out_methods.push((mname, mparams, mret, mbody));
            }
            Some(ast::Decl::TraitDecl { name, params, methods: out_methods })
        }
        s13::Decl::ImplDecl { name, params, trait_name, trait_params, methods, inherent, from_class } => {
            if from_class {
                report.loss("impl-from-class", trait_name.data.to_string());
            }
            let name = raw(report, name)?;
            let params = bridge_params(report, params)?;
            let mut out_tparams = Vec::with_capacity(trait_params.len());
            for tp in trait_params {
                out_tparams.push(raw(report, tp)?);
            }
            let mut out_methods = Vec::with_capacity(methods.len());
            for (m, is_static) in methods {
                if is_static {
                    // `static def` 的 L13 语义是「不挂 this、挂类型名空间」；
                    // L12 的 impl 方法一律按 this 接收者登记。
                    report.loss("impl-static-method", ast_decl_name(&m));
                }
                if let Some(bm) = decl(report, m) {
                    out_methods.push(bm);
                }
            }
            Some(ast::Decl::ImplDecl {
                name,
                params,
                trait_name,
                trait_params: out_tparams,
                methods: out_methods,
                // L13 的 inherent impl（`impl Foo { ... }`）在 L12 侧对应
                // `need_create=true`：先补建一个合成 trait，再把方法登记为实例。
                need_create: inherent,
            })
        }
    }
}

fn ast_decl_name(d: &s13::Decl) -> String {
    match d {
        s13::Decl::Def { name, .. }
        | s13::Decl::Enum { name, .. }
        | s13::Decl::TraitDecl { name, .. }
        | s13::Decl::Class { name, .. } => name.data.to_string(),
        _ => "<decl>".to_owned(),
    }
}

fn decl_kind(d: &s13::Decl) -> String {
    match d {
        s13::Decl::Package { .. } => "package",
        s13::Decl::Import { .. } => "import",
        s13::Decl::Def { .. } => "def",
        s13::Decl::Println(_) => "println",
        s13::Decl::Enum { is_trait: true, .. } => "trait-enum",
        s13::Decl::Enum { .. } => "enum",
        s13::Decl::TraitDecl { .. } => "trait",
        s13::Decl::ImplDecl { .. } => "impl",
        s13::Decl::Derive { .. } => "derive",
        s13::Decl::Class { .. } => "class",
    }
    .to_owned()
}

fn decl_span(d: &s13::Decl) -> Span<()> {
    match d {
        s13::Decl::Package { path } => path
            .first()
            .map(|s| s.to_span())
            .unwrap_or(Span { data: (), start_offset: 0, end_offset: 0, path_id: 0 }),
        s13::Decl::Def { name, .. }
        | s13::Decl::Enum { name, .. }
        | s13::Decl::TraitDecl { name, .. }
        | s13::Decl::Class { name, .. } => name.to_span(),
        s13::Decl::Println(r) => r.to_span(),
        s13::Decl::ImplDecl { name, .. } => name.to_span(),
        s13::Decl::Import { .. } | s13::Decl::Derive { .. } => {
            Span { data: (), start_offset: 0, end_offset: 0, path_id: 0 }
        }
    }
}

fn bridge_params(
    report: &mut BridgeReport,
    params: Vec<(Span<SmolStr>, s13::Raw, s13::Icit)>,
) -> Option<Vec<(Span<SmolStr>, ast::Raw, ast::Icit)>> {
    let mut out = Vec::with_capacity(params.len());
    for (n, ty, ic) in params {
        out.push((
            n,
            raw(report, ty)?,
            match ic {
                s13::Icit::Impl => ast::Icit::Impl,
                s13::Icit::Expl => ast::Icit::Expl,
            },
        ));
    }
    Some(out)
}

/// L13 `Raw` → L12 `Raw`。`None` = 该子树无法表示（原因已记账）。
pub fn raw(report: &mut BridgeReport, r: s13::Raw) -> Option<ast::Raw> {
    Some(match r {
        s13::Raw::Var(s) => ast::Raw::Var(s),
        s13::Raw::Obj(e, field) => {
            let e = Box::new(raw(report, *e)?);
            match field {
                Some(f) => ast::Raw::Obj(e, f),
                None => {
                    // parser 的 Cut 恢复产物（`x.` 后跟非法成员名）：L12 的 Obj
                    // 必须带字段名。空名 span 保留结构，但诊断位置丢失。
                    report.loss("obj-empty-field", "Obj(e, None) → Obj(e, \"\")");
                    ast::Raw::Obj(e, empty_smol_span())
                }
            }
        }
        s13::Raw::Lam(n, e, b) => {
            ast::Raw::Lam(n, either_to_l12(e), Box::new(raw(report, *b)?))
        }
        s13::Raw::App(f, a, e) => {
            let f = Box::new(raw(report, *f)?);
            let a = Box::new(raw(report, *a)?);
            ast::Raw::App(f, a, either_to_l12(e))
        }
        // 宇宙层级：L12 的 U 不带 span（只影响诊断定位）。
        s13::Raw::U(n, _) => ast::Raw::U(n),
        s13::Raw::Pi(n, ic, a, b) => ast::Raw::Pi(
            n,
            match ic {
                s13::Icit::Impl => ast::Icit::Impl,
                s13::Icit::Expl => ast::Icit::Expl,
            },
            Box::new(raw(report, *a)?),
            Box::new(raw(report, *b)?),
        ),
        s13::Raw::Let(n, ty, v, b) => ast::Raw::Let(
            n,
            Box::new(raw(report, *ty)?),
            Box::new(raw(report, *v)?),
            Box::new(raw(report, *b)?),
        ),
        s13::Raw::Hole(_) => ast::Raw::Hole,
        s13::Raw::LiteralIntro(s) => ast::Raw::LiteralIntro(s),
        s13::Raw::Nat(n) => {
            // **数字字面量：展开为限定名 `Nat.zero` / `Nat.succ`**。
            //
            // 早期实现把 `3` 在 parser 期展开成裸名 `succ (succ (succ zero))`，
            // 会被局部绑定捕获：`def bad(zero: Foo, succ: Foo -> Foo): Foo = 1`
            // 在 L13 里 `1 : Nat` 应被拒绝，裸名版却把两个参数当成构造子，
            // 结果类型恰为 `Foo` ⇒ 假接受。
            //
            // 限定名 `Nat.zero` / `Nat.succ` 走 `Raw::Obj` 的全限定构造子解析
            // （elaboration.rs 的 `Raw::Obj` 臂在**局部遮蔽优先**规则下查找
            // decl 表键），局部 binder 不会占用该键，因此与 L13 的
            // "`n : Nat` 是全局类型"语义一致；若作用域里根本没有 `Nat`，
            // 查找失败会变成正常的 "name not in scope" 错误而不是静默丢弃。
            let q = |ctor: &str| {
                ast::Raw::Obj(
                    Box::new(ast::Raw::Var(empty_smol_span().map(|_| SmolStr::new(NAT_ENUM)))),
                    empty_smol_span().map(|_| SmolStr::new(ctor)),
                )
            };
            let mut acc = q(super::parser::NAT_ZERO_CTOR);
            for _ in 0..n.data {
                acc = ast::Raw::App(
                    Box::new(q(super::parser::NAT_SUCC_CTOR)),
                    Box::new(acc),
                    ast::Either::Icit(ast::Icit::Expl),
                );
            }
            acc
        }
        s13::Raw::Match(scrut, arms) => {
            let scrut = Box::new(raw(report, *scrut)?);
            let mut out_arms = Vec::with_capacity(arms.len());
            for (p, b) in arms {
                out_arms.push((pattern(report, p)?, raw(report, b)?));
            }
            ast::Raw::Match(scrut, out_arms)
        }
        s13::Raw::Sum(name, params, ctors, level, is_inductive) => {
            // L13 的 bool 只区分 `struct` / `enum` 的显示；L12 Sum 无此位。
            if !is_inductive {
                report.loss("sum-struct-flag", name.data.to_string());
            }
            let mut out_params = Vec::with_capacity(params.len());
            for (n, ic, ty) in params {
                out_params.push((
                    n,
                    match ic {
                        s13::Icit::Impl => ast::Icit::Impl,
                        s13::Icit::Expl => ast::Icit::Expl,
                    },
                    raw(report, ty)?,
                ));
            }
            ast::Raw::Sum(name, out_params, ctors, level)
        }
        s13::Raw::SumCase { is_trait, typ, case_name, datas } => {
            if is_trait {
                report.loss("sumcase-is-trait", case_name.data.to_string());
            }
            let typ = Box::new(raw(report, *typ)?);
            let mut out_datas = Vec::with_capacity(datas.len());
            for (n, ty, ic) in datas {
                out_datas.push((
                    n,
                    raw(report, ty)?,
                    match ic {
                        s13::Icit::Impl => ast::Icit::Impl,
                        s13::Icit::Expl => ast::Icit::Expl,
                    },
                ));
            }
            ast::Raw::SumCase { typ, case_name, datas: out_datas }
        }
        s13::Raw::Tm(_, _) => {
            // class Phase-B 的预检查项（parser 只在 derive-class 的 legacy
            // 展开里造）。L12 没有对应节点。
            report.loss("prechecked-tm", "Raw::Tm");
            return report.unsupported("ast-loss:prechecked-tm");
        }
    })
}

/// L13 `Pattern` → L12 `Pattern`。
pub fn pattern(report: &mut BridgeReport, p: s13::Pattern) -> Option<ast::Pattern> {
    Some(match p {
        s13::Pattern::Any(span, e) => {
            // L13 的 bool 位只用于 span 载体（解析期恒 true），语义上无用。
            let _ = span.data;
            let ic = icit(report, e);
            ast::Pattern::Any(span.map(|_| ()), ic)
        }
        s13::Pattern::Con(name, subs, e) => {
            let mut out_subs = Vec::with_capacity(subs.len());
            for s in subs {
                out_subs.push(pattern(report, s)?);
            }
            let ic = icit(report, e);
            ast::Pattern::Con(name, out_subs, ic)
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::L13a_hybrid::parser::syntax as s13;

    fn span<T>(data: T) -> Span<T> {
        Span { data, start_offset: 0, end_offset: 1, path_id: 7 }
    }

    fn var(n: &str) -> s13::Raw {
        s13::Raw::Var(span(SmolStr::new(n)))
    }

    #[test]
    fn def_maps_without_loss() {
        let mut rep = BridgeReport::default();
        let d = s13::Decl::Def {
            name: span(SmolStr::new("x")),
            params: vec![(span(SmolStr::new("a")), var("A"), s13::Icit::Expl)],
            ret_type: var("A"),
            body: s13::Raw::Lam(
                span(SmolStr::new("a")),
                s13::Either::Icit(s13::Icit::Expl),
                Box::new(var("a")),
            ),
        };
        let out = decl(&mut rep, d).expect("def must bridge");
        assert!(matches!(out, ast::Decl::Def { .. }));
        assert!(rep.dropped.is_empty());
        assert!(rep.loss_counts.is_empty(), "{:?}", rep.loss_counts);
    }

    /// N13a 口径（2026-12-05 修正）：数字字面量**不再丢弃声明**，而是展开成
    /// 限定名构造子链 `Nat.zero` / `Nat.succ (Nat.zero) …`。
    ///
    /// 旧测试断言 `decl() == None` 且 `loss_counts["nat"] == 1`——那是「桥丢弃
    /// 整条 decl」的实现的行为。该实现已改为限定名展开（见 `raw()` 的
    /// `Raw::Nat` 臂：避免裸 `zero`/`succ` 被局部 binder 捕获），于是这条测试
    /// 断言的是一个已经不存在的路径（桥里也没有任何 `loss("nat", ..)` 调用）。
    /// 本测试随之改为钉住**当前**契约：能桥过、不记 loss、形状是 succ 链。
    #[test]
    fn nat_literal_bridges_as_qualified_succ_chain() {
        let mut rep = BridgeReport::default();
        let d = s13::Decl::Def {
            name: span(SmolStr::new("n")),
            params: vec![],
            ret_type: var("Nat"),
            body: s13::Raw::Nat(span(3u64)),
        };
        let out = decl(&mut rep, d).expect("def 必须桥过（数字不再丢 decl）");
        assert!(rep.dropped.is_empty(), "dropped: {:?}", rep.dropped);
        assert!(
            !rep.loss_counts.contains_key("nat"),
            "数字字面量不再是 loss 通道: {:?}",
            rep.loss_counts
        );
        // 形状：succ (succ (succ zero))，且两个名字都是限定 `Obj(Var(Nat), ctor)`。
        let ast::Decl::Def { body, .. } = out else {
            panic!("expected Def");
        };
        fn peel(r: &ast::Raw, n: usize) -> usize {
            match r {
                ast::Raw::App(f, a, _) => {
                    let _ = f;
                    peel(a, n + 1)
                }
                _ => n,
            }
        }
        assert_eq!(peel(&body, 0), 3, "3 应展开成三层 succ 应用");
    }

    #[test]
    fn obj_without_field_gets_empty_span() {
        let mut rep = BridgeReport::default();
        let r = s13::Raw::Obj(Box::new(var("x")), None);
        let out = raw(&mut rep, r).expect("obj must bridge");
        match out {
            ast::Raw::Obj(_, f) => assert_eq!(f.data.as_str(), ""),
            _ => panic!("expected Obj"),
        }
        assert_eq!(rep.loss_counts.get("obj-empty-field"), Some(&1));
    }

    #[test]
    fn enum_is_trait_flag_is_lost() {
        let mut rep = BridgeReport::default();
        let d = s13::Decl::Enum {
            is_trait: true,
            name: span(SmolStr::new("T")),
            params: vec![],
            cases: vec![],
        };
        assert!(matches!(decl(&mut rep, d), Some(ast::Decl::Enum { .. })));
        assert_eq!(rep.loss_counts.get("enum-is-trait"), Some(&1));
    }

    /// 2026-12-09：trait 默认方法体**不再丢**（bridge 带进 `ast::TraitDecl`，
    /// elab_impl 在 impl 缺方法时填充）；supertrait / 关联类型默认值仍丢。
    #[test]
    fn trait_supertraits_and_assoc_defaults_are_lost_but_bodies_kept() {
        let mut rep = BridgeReport::default();
        let d = s13::Decl::TraitDecl {
            name: span(SmolStr::new("A")),
            params: vec![],
            supertraits: vec![span(SmolStr::new("B"))],
            methods: vec![(
                span(SmolStr::new("m")),
                vec![],
                var("Nat"),
                Some(s13::Raw::Hole(span(()))),
            )],
            assoc_defaults: vec![(SmolStr::new("Out"), None)],
        };
        let out = decl(&mut rep, d).expect("trait must bridge");
        match out {
            ast::Decl::TraitDecl { methods, .. } => {
                assert_eq!(methods.len(), 1);
                assert_eq!(methods[0].2, ast::Raw::Var(span(SmolStr::new("Nat"))));
                assert_eq!(methods[0].3, Some(ast::Raw::Hole));
            }
            _ => panic!("expected TraitDecl"),
        }
        assert_eq!(rep.loss_counts.get("trait-supertraits"), Some(&1));
        assert_eq!(rep.loss_counts.get("trait-default-body"), None);
        assert_eq!(rep.loss_counts.get("trait-assoc-defaults"), Some(&1));
    }


    /// 回归钉（2026-12-06）：**语义级损失**必须单独记账，且进 verdict。
    ///
    /// 此前 `loss_counts` 混着两类东西——`sum-struct-flag`（只影响渲染）与
    /// `impl-static-method`（static 退化成实例方法 ⇒ 错误的函数体实现 trait
    /// 方法）。混在一起时任何「把 loss 纳入 verdict」的做法都会误伤前者，于是
    /// 谁也没纳入，后者一直是**静默通道**（坏程序报 Ok）。
    ///
    /// 本钉断言两件事：① 语义类进 `semantic_losses`；② display 类不进。
    #[test]
    fn semantic_losses_are_classified_separately() {
        // ① impl 里的 static 方法：语义级。
        let mut rep = BridgeReport::default();
        let d = s13::Decl::ImplDecl {
            name: var("Foo"),
            params: vec![],
            trait_name: span(SmolStr::new("T")),
            trait_params: vec![],
            methods: vec![(
                s13::Decl::Def {
                    name: span(SmolStr::new("helper")),
                    params: vec![],
                    ret_type: var("Nat"),
                    body: s13::Raw::Hole(span(())),
                },
                true,
            )],
            inherent: false,
            from_class: false,
        };
        let _ = decl(&mut rep, d);
        assert_eq!(rep.loss_counts.get("impl-static-method"), Some(&1));
        assert_eq!(
            rep.semantic_losses.len(),
            1,
            "static 方法必须进语义损失表: {:?}",
            rep.semantic_losses
        );
        assert_eq!(rep.semantic_losses[0].0, "impl-static-method");

        // ② 只影响显示的损失（enum-is-trait）：不进语义表。
        let mut rep2 = BridgeReport::default();
        let d2 = s13::Decl::Enum {
            is_trait: true,
            name: span(SmolStr::new("Tr")),
            params: vec![],
            cases: vec![],
        };
        let _ = decl(&mut rep2, d2);
        assert_eq!(rep2.loss_counts.get("enum-is-trait"), Some(&1));
        assert!(
            rep2.semantic_losses.is_empty(),
            "display 级损失不得进语义表: {:?}",
            rep2.semantic_losses
        );
    }
    #[test]
    fn inherent_impl_becomes_need_create() {
        let mut rep = BridgeReport::default();
        let d = s13::Decl::ImplDecl {
            name: var("Foo"),
            params: vec![],
            trait_name: span(SmolStr::new("$trait_name$Foo")),
            trait_params: vec![],
            methods: vec![],
            inherent: true,
            from_class: false,
        };
        let out = decl(&mut rep, d).expect("impl must bridge");
        match out {
            ast::Decl::ImplDecl { need_create, .. } => assert!(need_create),
            _ => panic!("expected ImplDecl"),
        }
    }

    #[test]
    fn static_impl_method_flag_is_lost() {
        let mut rep = BridgeReport::default();
        let m = s13::Decl::Def {
            name: span(SmolStr::new("f")),
            params: vec![],
            ret_type: var("Nat"),
            body: s13::Raw::Hole(span(())),
        };
        let d = s13::Decl::ImplDecl {
            name: var("Foo"),
            params: vec![],
            trait_name: span(SmolStr::new("T")),
            trait_params: vec![],
            methods: vec![(m, true)],
            inherent: false,
            from_class: true,
        };
        assert!(matches!(decl(&mut rep, d), Some(ast::Decl::ImplDecl { .. })));
        assert_eq!(rep.loss_counts.get("impl-static-method"), Some(&1));
        assert_eq!(rep.loss_counts.get("impl-from-class"), Some(&1));
    }

    #[test]
    fn package_and_import_are_dropped() {
        let mut rep = BridgeReport::default();
        assert!(decl(&mut rep, s13::Decl::Package { path: vec![span(SmolStr::new("p"))] }).is_none());
        assert!(
            decl(
                &mut rep,
                s13::Decl::Import {
                    prefix: vec![SmolStr::new("p")],
                    names: vec![SmolStr::new("x")],
                    wildcard: false,
                }
            )
            .is_none()
        );
        assert_eq!(rep.dropped.len(), 2);
        assert!(rep.dropped.iter().all(|d| d.why == "ast-loss:package-import"));
        assert!(rep.summary().contains("ast-loss:package-import=2"));
    }

    #[test]
    fn named_pattern_icit_degrades_to_impl() {
        let mut rep = BridgeReport::default();
        let p = s13::Pattern::Con(
            span(SmolStr::new("c")),
            vec![],
            s13::Either::Name(span(SmolStr::new("A"))),
        );
        match pattern(&mut rep, p).expect("pattern must bridge") {
            ast::Pattern::Con(_, _, ic) => assert_eq!(ic, ast::Icit::Impl),
            _ => panic!("expected Con"),
        }
        assert_eq!(rep.loss_counts.get("named-arg"), Some(&1));
    }

    #[test]
    fn prechecked_tm_is_unsupported() {
        let mut rep = BridgeReport::default();
        let r = s13::Raw::Tm(
            super::super::Rc::new(dummy_tm()),
            super::super::Rc::new(dummy_val()),
        );
        assert!(raw(&mut rep, r).is_none());
        assert_eq!(rep.loss_counts.get("prechecked-tm"), Some(&1));
    }

    // 这两个 dummy 只用于构造 `Raw::Tm`（该变体在 L13a 里永远不可达）。
    fn dummy_tm() -> super::super::Tm {
        super::super::Tm::U(0)
    }
    fn dummy_val() -> super::super::Val {
        super::super::Val::U(0)
    }
}
