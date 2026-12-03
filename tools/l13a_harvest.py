#!/usr/bin/env python3
"""L13a 语料收割：把 L13 现成测试里的内联程序抽成独立 .typort，并生成矩阵清单。

产出（默认）：
  tools/l13a_corpus/b/<id>.typort      B 组：src/L13_namespace/*_tests.rs + tests/l13_*.rs
  的 r#"..."# 字面量（仅保留“看起来是程序”的）
  tools/l13a_manifest.tsv              三组清单：group<TAB>case_id<TAB>path

A 组（examples/**.typort）与 C 组（src/prelude/**/*.typort）直接引用原文件，
不复制。过滤计数会打印到 stderr 供报告引用。

用法：
  python tools/l13a_harvest.py [--out-dir tools/l13a_corpus]
                               [--manifest tools/l13a_manifest.tsv]
                               [--max-b N]
"""

from __future__ import annotations

import argparse
import os
import re
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# 判定“这段 raw string 是程序而不是期望输出/片段”的启发式：行首出现声明关键字。
DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:def|enum|trait|impl|println|macro_rules|package|import|class|module|struct|#\[)"
    r"(?:[ \t(]|$)"
)
# `module` 也可能出现在行首以外（HDL 程序一般行首，但宏体里会缩进）。
MODULE_RE = re.compile(r"(?m)^[ \t]*module\s+[A-Za-z_]")
# 明显是期望输出 / 错误文案的：没有声明关键字但含这些词。
NOISE_RE = re.compile(r"(?i)expected|verilog output|error:|panic")

RAW_RE = re.compile(r'r(?P<h>#*)"(?P<body>.*?)"(?P=h)', re.DOTALL)
FN_RE = re.compile(r"\bfn\s+([A-Za-z_][A-Za-z0-9_]*)")


def sanitize(name: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "_", name).strip("_") or "case"


def strip_hash(body: str) -> str:
    # 字面量内容原样保留；只去掉 Rust 的 `\` 续行风格不存在于 raw string。
    return body


def harvest_file(path: str, src_label: str):
    """返回 (usable, skipped, total) 三个列表；每项 = (case_id, program)。"""
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        text = f.read()
    fn_positions = [(m.start(), m.group(1)) for m in FN_RE.finditer(text)]

    def enclosing_fn(pos: int) -> str:
        name = "toplevel"
        for at, n in fn_positions:
            if at <= pos:
                name = n
            else:
                break
        return name

    usable, skipped = [], []
    idx = 0
    for m in RAW_RE.finditer(text):
        body = strip_hash(m.group("body"))
        fn = enclosing_fn(m.start())
        case_id = sanitize(f"{src_label}__{fn}__{idx}")
        idx += 1
        if not body.strip():
            skipped.append((case_id, "empty"))
            continue
        if DECL_RE.search(body) or MODULE_RE.search(body):
            usable.append((case_id, body))
        else:
            reason = "noise" if NOISE_RE.search(body) else "not-a-program"
            skipped.append((case_id, reason))
    return usable, skipped, idx


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", default=os.path.join("tools", "l13a_corpus"))
    ap.add_argument("--manifest", default=os.path.join("tools", "l13a_manifest.tsv"))
    ap.add_argument("--max-b", type=int, default=0, help="B 组最多保留多少条（0 = 不限）")
    args = ap.parse_args()

    out_root = os.path.join(REPO, args.out_dir) if not os.path.isabs(args.out_dir) else args.out_dir
    b_dir = os.path.join(out_root, "b")
    os.makedirs(b_dir, exist_ok=True)
    manifest_path = os.path.join(REPO, args.manifest) if not os.path.isabs(args.manifest) else args.manifest

    rows = []

    # ── A：examples ────────────────────────────────────────────────────────
    a_cases = []
    ex = os.path.join(REPO, "examples")
    for name in sorted(os.listdir(ex)):
        p = os.path.join(ex, name)
        if os.path.isfile(p) and name.endswith(".typort"):
            a_cases.append((f"examples/{name}", p))
    hdl = os.path.join(ex, "hdl")
    if os.path.isdir(hdl):
        for name in sorted(os.listdir(hdl)):
            p = os.path.join(hdl, name)
            if os.path.isfile(p) and name.endswith(".typort"):
                a_cases.append((f"examples/hdl/{name}", p))
    for case_id, p in a_cases:
        rows.append(("A", case_id, os.path.relpath(p, REPO).replace("\\", "/")))
    print(f"[A] examples: {len(a_cases)}", file=sys.stderr)

    # ── B：测试内联程序 ────────────────────────────────────────────────────
    b_sources = []
    l13dir = os.path.join(REPO, "src", "L13_namespace")
    for name in sorted(os.listdir(l13dir)):
        if name.endswith("_tests.rs") or name in ("debug_test.rs", "legacy_tests.rs"):
            b_sources.append((os.path.join(l13dir, name), "L13ns_" + name[:-3]))
    testsdir = os.path.join(REPO, "tests")
    if os.path.isdir(testsdir):
        for name in sorted(os.listdir(testsdir)):
            if name.startswith("l13_") and name.endswith(".rs"):
                b_sources.append((os.path.join(testsdir, name), "tests_" + name[:-3]))

    total_lits = 0
    usable_all = []
    skip_reasons = {}
    for path, label in b_sources:
        if not os.path.isfile(path):
            continue
        usable, skipped, total = harvest_file(path, label)
        total_lits += total
        usable_all.extend(usable)
        for _, why in skipped:
            skip_reasons[why] = skip_reasons.get(why, 0) + 1
    if args.max_b > 0:
        usable_all = usable_all[: args.max_b]

    written = set()
    for case_id, body in usable_all:
        fn = case_id + ".typort"
        with open(os.path.join(b_dir, fn), "w", encoding="utf-8", newline="\n") as f:
            f.write(body)
        rows.append(("B", case_id, os.path.relpath(os.path.join(b_dir, fn), REPO).replace("\\", "/")))
        written.add(case_id)
    print(
        f"[B] raw literals={total_lits} usable={len(usable_all)} "
        f"skipped={ {k: v for k, v in sorted(skip_reasons.items())} }",
        file=sys.stderr,
    )

    # ── C：prelude 语言源码 ────────────────────────────────────────────────
    c_cases = []
    predir = os.path.join(REPO, "src", "prelude")
    for root, dirs, names in os.walk(predir):
        dirs.sort()
        for name in sorted(names):
            if name.endswith(".typort"):
                p = os.path.join(root, name)
                c_cases.append((os.path.relpath(p, REPO).replace("\\", "/"), p))
    c_cases.sort()
    for rel, p in c_cases:
        rows.append(("C", rel, rel))
    print(f"[C] prelude files: {len(c_cases)}", file=sys.stderr)

    with open(manifest_path, "w", encoding="utf-8", newline="\n") as f:
        f.write("# group\tcase_id\tpath\n")
        for g, cid, p in rows:
            f.write(f"{g}\t{cid}\t{p}\n")
    print(f"[manifest] {manifest_path}: {len(rows)} rows", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
