use smol_str::SmolStr;
use crate::parser_lib::Span;

#[derive(Clone, Debug, Copy, PartialEq, Eq, Hash)]
pub enum Icit {
    Impl,
    Expl,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Either {
    Name(Span<SmolStr>),
    Icit(Icit),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Pattern {
    Any(Span<()>, Icit),
    Con(Span<SmolStr>, Vec<Pattern>, Icit),
    /// **模式名参**（缺口特性 #15）：`[name = p]`。
    ///
    /// 语义 = 「把 p 作为构造子隐式参数 name 的实参」。绑定按**名字**解析，
    /// 所以 `[B=q, A=p]` 这种乱序写法与 `[A=p, B=q]` 等价；找不到同名
    /// 隐式参数时判错（不静默按位置绑定）。
    Named(Span<SmolStr>, Box<Pattern>),
}

impl Pattern {
    pub fn to_impl(self) -> Self {
        match self {
            Pattern::Any(span, _) => Pattern::Any(span, Icit::Impl),
            Pattern::Con(name, pats, _) => Pattern::Con(name, pats, Icit::Impl),
            // 名参本身就是隐式实参，内层也按隐式处理
            Pattern::Named(n, p) => Pattern::Named(n, Box::new(p.to_impl())),
        }
    }

    /// 错误文案用的模式渲染：`Con` 递归成 `name(sub, ...)`，`Any` 成 `_`。
    ///
    /// 诊断里**不要**用 `{:?}`——它会泄漏内部表示（`Con("refl" @ 166,170, …)`），
    /// 对 IDE / 终端用户都不可读。
    pub fn pretty(&self) -> String {
        match self {
            Pattern::Any(..) => "_".to_owned(),
            Pattern::Named(n, p) => format!("[{}={}]", n.data, p.pretty()),
            Pattern::Con(name, subs, _) => {
                let mut s = name.data.to_string();
                if !subs.is_empty() {
                    s.push('(');
                    for (i, sub) in subs.iter().enumerate() {
                        if i > 0 {
                            s.push_str(", ");
                        }
                        s.push_str(&sub.pretty());
                    }
                    s.push(')');
                }
                s
            }
        }
    }

    pub fn get_icit(&self) -> Icit {
        match self {
            Pattern::Any(_, icit) | Pattern::Con(_, _, icit) => *icit,
            Pattern::Named(..) => Icit::Impl,
        }
    }
}

impl Raw {
    /// 显式应用（L13 `Raw::app` 同款；derive 展开器与后续代码直接用它）。
    pub fn app(lhs: Raw, rhs: Raw) -> Self {
        Raw::App(Box::new(lhs), Box::new(rhs), Either::Icit(Icit::Expl))
    }

    /// 隐式应用（L13 `Raw::app_impl` 同款）。
    pub fn app_impl(lhs: Raw, rhs: Raw) -> Self {
        Raw::App(Box::new(lhs), Box::new(rhs), Either::Icit(Icit::Impl))
    }
}

impl Pattern {
    pub fn to_raw(&self) -> Raw {
        match self {
            Pattern::Any(s, _) => Raw::Hole(*s),
            Pattern::Named(_, p) => p.to_raw(),
            Pattern::Con(name, pats, _) => pats.iter()
                .fold(Raw::Var(name.clone()), |ret, p| Raw::App(
                    Box::new(ret),
                    Box::new(p.to_raw()),
                    Either::Icit(p.get_icit()),
                )),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Raw {
    /// 预检查项索引（缺口特性 #5 的 Phase A 载体）：**只由 elaborator 构造**，
    /// parser 从不产生。它指向 `Infer` 上的 `(项, 类型)` 表——用来把「已经检查过、
    /// 但表示成值而不是语法」的东西回写成 `Raw`（class 的无标注字段靠它拿到字段类型）。
    /// 用索引而不是内联 `Tm`/`Val` 是为了保留本 enum 的 `PartialEq/Eq/Hash` 派生。
    Quoted(u32),
    Var(Span<SmolStr>),
    Obj(Box<Raw>, Span<SmolStr>),
    Lam(Span<SmolStr>, Either, Box<Raw>),
    App(Box<Raw>, Box<Raw>, Either),
    U(u32),
    Pi(Span<SmolStr>, Icit, Box<Raw>, Box<Raw>),
    Let(Span<SmolStr>, Box<Raw>, Box<Raw>, Box<Raw>),
    /// 源码 `_` 的 span（`empty_span` = 合成/省略的洞，没有对应 token）。
    /// 诊断/`meta_spans` 靠它把「未解 hole」钉在 `_` 上（L13 `Raw::Hole(Span)` 同款）。
    Hole(Span<()>),
    LiteralIntro(Span<String>),
    Match(Box<Raw>, Vec<(Pattern, Raw)>),
    Sum(Span<SmolStr>, Vec<(Span<SmolStr>, Icit, Raw)>, Vec<Span<SmolStr>>, u32),
    SumCase {
        typ: Box<Raw>,
        case_name: Span<SmolStr>,
        datas: Vec<(Span<SmolStr>, Raw, Icit)>,
    },
}

#[derive(Clone, Debug)]
pub enum Decl {
    Def {
        name: Span<SmolStr>,
        params: Vec<(Span<SmolStr>, Raw, Icit)>,
        ret_type: Raw,
        body: Raw,
        /// 显式 `//#[trusted]` 注释指令（L13a 预处理器转成属性）或引擎合成
        /// 的 trait 字典记录 def：跳过终止性检查。仅用于无法用结构 SCT 证明的
        /// 声明（理由写在指令后）；用户普通 def 恒为 false。
        trusted: bool,
    },
    Println(Raw),
    Enum {
        name: Span<SmolStr>,
        params: Vec<(Span<SmolStr>, Raw, Icit)>,
        cases: Vec<(Span<SmolStr>, Vec<(Span<SmolStr>, Raw, Icit)>, Option<Raw>)>,
    },
    /// trait 声明：方法签名 + **可选默认体**（`def m(x: A): B = body`）。
    ///
    /// 默认体是缺口特性 #11 的载体：`impl` 没提供某个方法时由它补齐
    /// （补齐位置在 elaborator 的 impl 臂，按 trait 声明序——记录是按位置应用的）。
    /// 补齐逻辑见 `elaboration.rs` 的 ImplDecl 臂。
    TraitDecl {
        name: Span<SmolStr>,
        /// supertrait 名（`trait Sub: Base + Other { … }`；特性 #13）。
        /// 方法在 elaborator 里合并（own 在前、继承在后），并做继承环检测。
        supertraits: Vec<Span<SmolStr>>,
        /// 关联类型声明（特性 #12）：`type Elem [= 默认类型]`。
        /// 解析期脱糖成尾部隐式参数 `[Elem : outParam(Type 0)]`；
        /// impl 里 `type Elem = X` 赋具体值，缺省时用这里的默认值。
        assoc_defaults: Vec<(SmolStr, Option<Raw>)>,
        params: Vec<(Span<SmolStr>, Raw, Icit)>,
        methods: Vec<(Span<SmolStr>, Vec<(Span<SmolStr>, Raw, Icit)>, Raw, Option<Raw>)>,
    },
    /// impl 声明：`impl Trait for T { ... }` 或 inherent `impl T { ... }`。
    /// `name` 是实例类型（可带泛型应用），`trait_params` 是 trait 的显式
    /// 类型实参（不含 `for` 后的实例类型本身），`need_create` 标记需先补建
    /// trait 声明（inherent impl 路径）。
    /// `#[derive(T1, T2, …)] <decl>`（缺口特性 #10）。
    /// 解析期只做**吸收**：属性从 token 流里吃掉、结构化存进这里；
    /// 真正的展开（生成 trait impl 等）需要展开器，`elaboration` 侧目前
    /// **明确报「尚未支持」**而不是静默忽略（静默忽略会让坏程序通过）。
    Derive {
        traits: Vec<Span<SmolStr>>,
        decl: Box<Decl>,
    },
    /// class 声明（缺口特性 #5）：Phase A 精化字段/方法，Phase B 展开成
    /// struct（单构造子 enum）+ `create` + inherent impl。
    Class {
        name: Span<SmolStr>,
        params: Vec<(Span<SmolStr>, Raw, Icit)>,
        /// 头部 `impl Trait[T], …`：每个 trait 生成一个 trait impl（特性 #5b）。
        traits: Vec<(Span<SmolStr>, Vec<Raw>)>,
        items: Vec<ClassItem>,
    },
    ImplDecl {
        name: Raw,
        params: Vec<(Span<SmolStr>, Raw, Icit)>,
        trait_name: Span<SmolStr>,
        trait_params: Vec<Raw>,
        methods: Vec<Decl>,
        /// impl 里的关联类型赋值（特性 #12）：`type Elem = X`。
        /// 按 trait 的声明序补进实例的隐式参数；缺省时用 trait 的默认值。
        assoc: Vec<(Span<SmolStr>, Option<Raw>)>,
        /// `static def`（特性 #14）：**不挂 `this`**，按限定名 `Type.method`
        /// 登记成顶层 def（实例方法走记录 + trait_wrap，静态方法走字典名）。
        statics: Vec<Decl>,
        /// 由 `class` 的 `impl Trait` 头派生（特性 #5b）。
        /// `true` 时方法表要先**丢弃 trait 未声明的方法**（那些归 inherent impl），
        /// 再按 trait 声明序补齐/排序——否则记录会按位置绑错字段。
        from_class: bool,
        need_create: bool,
    },
}

/// class 体里的一项（缺口特性 #5）。
#[derive(Clone, Debug)]
pub enum ClassItem {
    /// 字段：`let 名字 [: 类型] = 值`。类型可省（由精化器推断）。
    Field(Span<SmolStr>, Option<Raw>, Raw),
    /// 方法：`def …` / `static def …`（`true` = static，不挂 this）。
    Method(Decl, bool),
    /// 类体里的**语句**（缺口特性 #5c）：在 `create` 时求值、结果丢弃
    /// （HDL 里典型的 `result := a + b` 这类驱动语句）。
    Stmt(Raw),
}

/// 带属性的声明（缺口特性 #10）：目前只承载 `#[derive(...)]`。
///
/// 属性在解析期被吸收进这个包装，**不**改变被包裹的声明；展开交给 elaborator。
impl Decl {
    /// 声明名（调试用）
    pub fn name(&self) -> String {
        match self {
            Decl::Def { name, .. } | Decl::Enum { name, .. } => name.data.to_string(),
            Decl::TraitDecl { name, .. } => name.data.to_string(),
            Decl::ImplDecl { name, .. } => match name {
                Raw::Var(n) => n.data.to_string(),
                _ => "<impl>".to_owned(),
            },
            Decl::Class { name, .. } => name.data.to_string(),
            Decl::Derive { decl, .. } => decl.name(),
            Decl::Println(_) => "<println>".to_owned(),
        }
    }
}
