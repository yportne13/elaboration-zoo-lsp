//! 链继承门禁（P7）：把"第 N 章 = 第 N-1 章完整继承 + 本章新特性"钉成可复跑的断言。
//!
//! 数据来源：docs/inheritance/ 下的账本 TSV（tools/inherit_audit.py 生成）。
//! 判定：
//! 1. 每个转换的 line_keep 不低于阈值；
//! 2. 账本里每一条非 identical 条目，都必须在同名 allow 白名单里有一行登记
//!    （文件 / 条目 / 结论 / 理由）。没登记 = 继承面私自退化 = 红灯。
//!
//! 维护规则：
//! - 代码改动让某条目从 identical 变成 changed/missing ⇒ 要么改回去，要么在
//!   allow 文件里补一行并写清"为什么这是本章允许的差异"。
//! - 阈值只许升不许降（改阈值等于改验收口径，必须在评审里说明）。

use std::collections::HashMap;

/// (上一章, 本章, 账本文件, keep 下限, allow 文件)
const CHAPTERS: &[(&str, &str, &str, f64, &str)] = &[
    ("L07_sum_type", "L08_product_type", "L07_sum_type-to-L08_product_type.tsv", 0.94, "allow-L08.tsv"),
    ("L08_product_type", "L09_mltt", "L08_product_type-to-L09_mltt.tsv", 0.98, "allow-L09.tsv"),
    ("L09_mltt", "L10_typeclass", "L09_mltt-to-L10_typeclass.tsv", 0.99, "allow-L10.tsv"),
    ("L10_typeclass", "L11_macro", "L10_typeclass-to-L11_macro.tsv", 0.99, "allow-L11.tsv"),
    ("L11_macro", "L12_canonical", "L11_macro-to-L12_canonical.tsv", 0.99, "allow-L12.tsv"),
    (("L12_canonical", "L13_namespace", "L12_canonical-to-L13_namespace.tsv", 0.52, "allow-L13.tsv")),
];

fn ledger_dir() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/inheritance")
}

/// 账本行：(file, kind, item, prev_lines, deleted, status, keep)
struct Row {
    file: String,
    item: String,
    status: String,
}

fn parse_ledger(text: &str) -> Vec<Row> {
    let mut rows = Vec::new();
    for line in text.lines().skip(1) {
        let c: Vec<&str> = line.split('\t').collect();
        if c.len() < 7 {
            continue;
        }
        rows.push(Row {
            file: c[0].to_owned(),
            item: c[2].to_owned(),
            status: c[5].to_owned(),
        });
    }
    rows
}

/// allow 白名单行：(file, item) -> 理由
fn parse_allow(text: &str) -> HashMap<(String, String), String> {
    let mut map = HashMap::new();
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let c: Vec<&str> = line.split('\t').collect();
        if c.len() < 4 {
            continue;
        }
        // 文件 / 条目 / 结论 / 理由
        let key = (c[0].trim().to_owned(), c[1].trim().to_owned());
        map.insert(key, format!("[{}] {}", c[2].trim(), c[3].trim()));
    }
    map
}

fn audit_one(prev: &str, next: &str, ledger: &str, min_keep: f64, allow_file: &str) {
    let dir = ledger_dir();
    let path = dir.join(ledger);
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("读不到账本 {}: {}", path.display(), e));
    assert!(
        text.starts_with("file\tkind\titem\tprev_lines\tdeleted\tstatus\tkeep"),
        "{} 表头不对（重跑 tools/inherit_audit.py）",
        ledger
    );

    let rows = parse_ledger(&text);
    assert!(!rows.is_empty(), "{} 是空账本", ledger);

    // 1) keep 阈值：用账本里的 keep 列直接算总 keep（item_lines 加权）
    let mut item_lines = 0u64;
    let mut deleted = 0u64;
    for line in text.lines().skip(1) {
        let c: Vec<&str> = line.split('\t').collect();
        if c.len() < 7 {
            continue;
        }
        item_lines += c[3].parse::<u64>().unwrap_or(0);
        deleted += c[4].parse::<u64>().unwrap_or(0);
    }
    let keep = 1.0 - (deleted as f64) / (item_lines.max(1) as f64);
    assert!(
        keep >= min_keep,
        "{}: line_keep {:.4} 低于下限 {:.2}（{} -> {}），继承面退化了",
        ledger,
        keep,
        min_keep,
        prev,
        next
    );

    // 2) 每一条非 identical 都要有登记
    let allow_path = dir.join(allow_file);
    let allow_text = std::fs::read_to_string(&allow_path)
        .unwrap_or_else(|e| panic!("读不到白名单 {}: {}", allow_path.display(), e));
    let allow = parse_allow(&allow_text);

    let mut unregistered = Vec::new();
    for row in rows.iter().filter(|r| r.status != "identical") {
        if !allow.contains_key(&(row.file.clone(), row.item.clone())) {
            unregistered.push(format!("{}:{} [{}]", row.file, row.item, row.status));
        }
    }
    assert!(
        unregistered.is_empty(),
        "{}: {} 条非 identical 未登记（补 {} 或在 allow 里写清理由）：\n  {}",
        ledger,
        unregistered.len(),
        allow_file,
        unregistered.join("\n  ")
    );
}

#[test]
fn chain_inheritance_ledgers_hold() {
    for (prev, next, ledger, min_keep, allow) in CHAPTERS {
        audit_one(prev, next, ledger, *min_keep, allow);
    }
}

/// 白名单本身要有意义：每行必须带理由、且必须真对应账本里的一行
/// （防止 allow 文件留着一堆已消失的过期条目）。
#[test]
fn allow_lists_are_live_and_justified() {
    for (prev, next, ledger, _keep, allow_file) in CHAPTERS {
        let dir = ledger_dir();
        let text = std::fs::read_to_string(dir.join(ledger)).unwrap();
        let rows = parse_ledger(&text);
        let allow_text = std::fs::read_to_string(dir.join(allow_file)).unwrap();
        let allow = parse_allow(&allow_text);
        assert!(!allow.is_empty(), "{} 是空白名单", allow_file);

        for ((file, item), reason) in allow.iter() {
            let live = rows.iter().any(|r| &r.file == file && &r.item == item && r.status != "identical");
            assert!(
                live,
                "{} 的登记 {}/{} 在账本里已不存在或已 identical（过期条目，请删掉）",
                allow_file, file, item
            );
            assert!(
                reason.len() > 8,
                "{} 的登记 {}/{} 理由太短（写清为什么这是本章允许的差异）",
                allow_file, file, item
            );
        }
        let _ = (prev, next);
    }
}
/// 分类口径的回归钉（2026-11-27，R4）：**L13 的孪生不是封印镜像**，它的条目
/// 不允许一律打 `FROZEN`。`src/L13_namespace/mod.rs` 的 `pub(crate) mod bump_spine_iter;`
/// 没有 `#[cfg]`：L13 孪生仍随默认构建编译，`twin_engine_tests` 直接以 `Engine::Twin`
/// 跑它（2026-12-18 前它还是 `Engine::lsp_default()` 的默认引擎，现在是显式选项）。
///
/// 这条钉的是 `tools/gen_allow.py` 的口径 bug：它曾把下一章路径
/// （`src/L13_namespace`）用 `split("_")[0]` 取章号，得到 `"src/L13"` 永不匹配，
/// 于是 L13 的孪生条目全部退回 `FROZEN`（202 条缺口被当免死金牌放行）。
#[test]
fn l13_twin_is_not_blanket_frozen() {
    let path = ledger_dir().join("allow-L13.tsv");
    let text = std::fs::read_to_string(&path).unwrap();
    let mut frozen = 0usize;
    let mut other = 0usize;
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let c: Vec<&str> = line.split('\t').collect();
        if c.len() < 4 {
            continue;
        }
        let is_twin = c[0].starts_with("bump_spine_iter");
        match (is_twin, c[2]) {
            (true, "FROZEN") => frozen += 1,
            (true, _) => other += 1,
            _ => {}
        }
    }
    assert!(
        other > 0,
        "allow-L13.tsv 把所有 {} 条孪生条目都标成 FROZEN —— L13 孪生未封印\
         （默认编译，twin_engine_tests 直接选 Engine::Twin；2026-12-18 前是 LSP 默认引擎），\
         不是 L07–L12 那种 feature-gated 实验镜子。\
         重跑 tools/gen_allow.py（它按层判断活性，L13 应产出 MORPHOSIS/ARCH-DIVERGED/REPLACED）",
        frozen
    );
    assert!(
        frozen == 0,
        "allow-L13.tsv 还有 {} 条孪生条目被标 FROZEN；L13 的孪生条目必须先按\
         「换文件 / 形态改写 / L12 独有机制 / 真缺口」四档分类",
        frozen
    );
}
/// 条目覆盖率（**下行保护**，2026-11-27 R9 新增）。
///
/// 为什么不用 `line_keep` 做这件事：实测 [l13-line-keep-ceiling-2026-11-27.md](../docs/l13-line-keep-ceiling-2026-11-27.md)
/// 给出结构上限 0.78（即使把全部 missing 完美回填）。原因是 `keep` 只算**删除行**、
/// 不看新增行：L13 的共享文件从 20,587 行长到 42,941 行，而新增行几乎都落在已有条目内部，
/// 于是「删 3 行 + 加 200 行」与「删 3 行」在账本里一样。本章越加产品面，keep 越低——
/// 用它与「继承做得好不好」挂钩是错的。
///
/// `coverage` 只问「上一章的条目**还在不在**」，与新增量无关：
///   coverage = (items - missing) / items
/// 阈值取实测下限（现状 0.620，钉在 0.62 只许升）。
#[test]
fn l13_item_coverage_is_not_regressing() {
    let path = ledger_dir().join("L12_canonical-to-L13_namespace.tsv");
    let text = std::fs::read_to_string(&path).unwrap();
    let mut total = 0usize;
    let mut missing = 0usize;
    for line in text.lines().skip(1) {
        let c: Vec<&str> = line.split('\t').collect();
        if c.len() < 7 {
            continue;
        }
        total += 1;
        if c[5].starts_with("missing") {
            missing += 1;
        }
    }
    assert!(total > 0, "账本是空的");
    let coverage = (total - missing) as f64 / total as f64;
    assert!(
        coverage >= 0.62,
        "L13 条目覆盖率 {:.4} 低于下限 0.62（{}/{} 条被判 missing）——\
         要么真的丢了条目，要么账本没重跑。结构与上限说明见 \
         docs/l13-line-keep-ceiling-2026-11-27.md",
        coverage,
        missing,
        total
    );
}
