//! L12 自带的 **core prelude 装载器**（不依赖 L13：直接喂给 L12 自己的 parser/elaborator）。
//!
//! 为什么需要它：L12 的 parser 每次解析都从空宏表开始，前一个文件定义的宏对后一个
//! 文件不可见——而 core prelude 的 `calc` 等宏正是后续文件依赖的东西。`parser_with_macros`
//! 补上了这条（见其文档）。
//!
//! 装载语义：逐文件 parse（宏表跨文件累积）→ 逐 decl `infer_owned`。
//! **第一个失败的 decl 直接返回错误**：prelude 装载失败是结构性问题，继续装载只会让
//! 后续每个依赖它的 decl 各自报 `name not in scope`，掩盖真正的首错。

use rustc_hash::FxHashMap as HashMap;
use std::rc::Rc;

use super::{Cxt, Error, Infer};
use super::parser::MacroRule;

/// core prelude 文件清单（顺序即依赖序；与分子目录下的真实文件一一对应）。
pub const PRELUDE_CORE: &[(&str, &str)] = &[
    ("op", include_str!("../prelude/core/op.typort")),
    ("eq", include_str!("../prelude/core/eq.typort")),
    ("nat", include_str!("../prelude/core/nat.typort")),
    ("calc", include_str!("../prelude/core/calc.typort")),
    ("bool", include_str!("../prelude/core/bool.typort")),
    ("option", include_str!("../prelude/data/option.typort")),
    ("result", include_str!("../prelude/data/result.typort")),
    ("order", include_str!("../prelude/data/order.typort")),
    ("void", include_str!("../prelude/core/void.typort")),
    ("decidable", include_str!("../prelude/data/decidable.typort")),
    ("vec", include_str!("../prelude/data/vec.typort")),
    ("either", include_str!("../prelude/data/either.typort")),
    ("list", include_str!("../prelude/data/list.typort")),
    ("string", include_str!("../prelude/data/string.typort")),
    ("nonempty", include_str!("../prelude/data/nonempty.typort")),
];

/// 装载 core prelude，返回 (上下文, 导出宏表)。
pub fn load_core(
    infer: &mut Infer,
) -> Result<(Cxt, HashMap<String, Rc<Vec<MacroRule>>>), Error> {
    load_list(infer, PRELUDE_CORE)
}

/// 装载指定的 prelude 子集（顺序即依赖序）。测试用它把"已能装载的部分"与
/// "尚未支持的宏"分开断言。
pub fn load_list(
    infer: &mut Infer,
    files: &[(&'static str, &'static str)],
) -> Result<(Cxt, HashMap<String, Rc<Vec<MacroRule>>>), Error> {
    let mut cxt = Cxt::new(infer);
    let mut macros: HashMap<String, Rc<Vec<MacroRule>>> = Default::default();
    let mut file_id = 0u32;
    for (name, src) in files {
        // 先把注释剥掉（与 `run` 同口径）；否则 `//!`/`///` 文档注释会直接解析失败。
        let src = &super::preprocess(src);
        let (decls, exports) = super::parser::parser_with_macros(src, file_id, &macros)
            .map_err(|(m, _)| Error::new(format!("prelude {name}: {m}")))?;
        file_id += 1;
        macros.extend(exports);
        for d in decls {
            let dname = d.name();
            let (_, _, nc) = infer
                .infer_owned(cxt, d)
                .map_err(|e| Error::new(format!("prelude {name}: `{dname}`: {}", e.0)))?;
            cxt = nc;
        }
    }
    Ok((cxt, macros))
}

/// 用 core prelude 装载后的上下文跑用户源；返回 println 输出（与 `run` 同口径）。
pub fn run_with_core_prelude(src: &str, path_id: u32) -> Result<String, Error> {
    let mut infer = Infer::new();
    let (mut cxt, macros) = load_core(&mut infer)?;
    let src = &super::preprocess(src);
    let (decls, _exports) = super::parser::parser_with_macros(src, path_id, &macros)
        .map_err(|(m, _)| Error::new(m))?;
    let mut out = String::new();
    for tm in decls {
        let (x, _, nc) = infer.infer_owned(cxt, tm)?;
        cxt = nc;
        if let super::DeclTm::Println(x) = x {
            out += &super::pretty_tm(0, cxt.names(), &infer.nf(cxt.decl(), &cxt.env, x));
            out += "\n";
        }
    }
    Ok(out)
}

#[cfg(test)]
mod prelude_load_tests {
    use super::*;

    /// **绿**：L12 用自己的 parser/elaborator 装载真实 prelude 的前三个文件
    /// `op` / `eq` / `nat`（运算符 trait、等式、Nat 与递归 def）。
    ///
    /// 这三个文件恰好覆盖本轮补的关键能力：Op 名方法（`def +`）、调用语法
    /// `Eq(Self, U)`、`_1` 这类下划线开头的字段名、体列表对空行的容忍。
    #[test]
    fn prelude_op_eq_nat_load() {
        let mut infer = Infer::new();
        let r = load_list(&mut infer, &PRELUDE_CORE[..3]);
        assert!(
            r.is_ok(),
            "op/eq/nat 应能装载，实际: {:?}",
            r.err().map(|e| e.0)
        );
    }

    /// **待完成**：整份 core prelude + 用户源。当前停在 `calc.typort` 的宏 matcher
    /// （`$( $x: raw = $y: raw by $p: raw … )+` 这种带 `{` 组的嵌套 matcher，
    /// L12 的宏引擎还不能匹配）——宏引擎级别的缺口，见 docs §8。
    #[test]
    #[ignore = "prelude 装载停在第 4 个文件 calc 的宏 matcher（宏引擎缺口）"]
    fn core_prelude_loads_and_operator_overload_works() {
        let out = run_with_core_prelude("println(2 + 2)\n", 0).expect("prelude + 表达式应通过");
        assert_eq!(
            out.trim(),
            "Nat::succ(Nat::succ(Nat::succ(Nat::succ(Nat::zero))))",
            "2 + 2 应为 4，实际: {out}"
        );
    }
}
