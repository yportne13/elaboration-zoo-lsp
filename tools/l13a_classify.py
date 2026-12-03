#!/usr/bin/env python3
"""L13a 判定矩阵的分组统计与失败归因。

读 `tools/l13a_matrix.csv`（`l13a matrix` 的产物），输出：
  - 三组（A/B/C）各自：总数、双边 Ok（跑通）、判定分歧、双边 Err；
  - 失败归因分类计数（prelude-missing / ast-loss:* / parser-error / ...）；
  - “纯语法面子集”（无 prelude 基线 np=Ok）的单独读数；
  - 分歧清单（一边 Ok 一边 Err）与 Ok-with-drops 清单。

用法：python tools/l13a_classify.py [--csv tools/l13a_matrix.csv] [--md tools/l13a_summary.md]
"""

from __future__ import annotations

import argparse
import os
import re
import sys
from collections import Counter, defaultdict

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

ROW_RE = re.compile(r'^(?P<group>[ABC]),(?P<file>[^,]*),(?P<case>[^,]*),(?P<l13>[^,]*),(?P<l13a>[^,]*),"(?P<reason>.*)"\s*$')
KV_RE = re.compile(r"(?P<k>[a-z_0-9]+)=(?P<v>[^;]*)")


def parse_reason(reason: str) -> dict:
    out = {}
    for part in reason.split("; "):
        m = KV_RE.match(part)
        if m:
            out[m.group("k")] = m.group("v").strip()
    # bridge 摘要形如 dropped[a=1;b=2] loss[c=3]
    bridge = out.get("bridge", "")
    drops = []
    m = re.search(r"dropped\[([^\]]*)\]", bridge)
    if m and m.group(1):
        for item in m.group(1).split(";"):
            if "=" in item:
                drops.append(item.rsplit("=", 1)[0])
    out["_drops"] = drops
    m = re.search(r"parse_errs=(\d+)", reason)
    out["_parse_errs"] = int(m.group(1)) if m else 0
    return out


def classify(row: dict) -> str:
    """给一条 L13a=Err 的记录归因（优先级：桥丢弃 > 解析错误 > 名字/精化）。"""
    info = row["info"]
    if info["_drops"]:
        return info["_drops"][0]
    la = info.get("l13a", "")
    if info["_parse_errs"] > 0:
        return "parser-error"
    if "name not in scope" in la:
        return "prelude-missing:name-not-in-scope"
    if "not declared" in la or "unknown" in la:
        return "prelude-missing:unknown"
    return "elaborator-error"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--csv", default=os.path.join("tools", "l13a_matrix.csv"))
    ap.add_argument("--md", default=os.path.join("tools", "l13a_summary.md"))
    args = ap.parse_args()
    csv_path = os.path.join(REPO, args.csv) if not os.path.isabs(args.csv) else args.csv
    md_path = os.path.join(REPO, args.md) if not os.path.isabs(args.md) else args.md

    rows = []
    with open(csv_path, "r", encoding="utf-8") as f:
        next(f, None)
        for line in f:
            m = ROW_RE.match(line.rstrip("\n"))
            if not m:
                continue
            d = m.groupdict()
            d["info"] = parse_reason(d["reason"])
            rows.append(d)

    by_group = defaultdict(list)
    for r in rows:
        by_group[r["group"]].append(r)

    lines = []
    lines.append("# L13a 判定矩阵汇总\n")
    lines.append(f"总行数：{len(rows)}\n")
    lines.append("| 组 | 总数 | 双边 Ok（跑通） | L13 Ok / L13a Err | L13 Err / L13a Ok | 双边 Err |")
    lines.append("|---|---|---|---|---|---|")

    verdicts = {}
    for g in ("A", "B", "C"):
        rs = by_group.get(g, [])
        ok = sum(1 for r in rs if r["l13"] == "Ok" and r["l13a"] == "Ok")
        l_ok_a_err = sum(1 for r in rs if r["l13"] == "Ok" and r["l13a"] == "Err")
        l_err_a_ok = sum(1 for r in rs if r["l13"] == "Err" and r["l13a"] == "Ok")
        both_err = sum(1 for r in rs if r["l13"] == "Err" and r["l13a"] == "Err")
        verdicts[g] = dict(total=len(rs), ok=ok, l_ok_a_err=l_ok_a_err, l_err_a_ok=l_err_a_ok, both_err=both_err)
        lines.append(f"| {g} | {len(rs)} | {ok} | {l_ok_a_err} | {l_err_a_ok} | {both_err} |")
    lines.append("")

    # 纯语法面子集：无 prelude 参考版也 Ok 的程序 —— 「L12 编译器吃 L13 语法」的干净读数。
    lines.append("## 纯语法面子集（无 prelude 参考版 `np=Ok`）\n")
    lines.append("| 组 | np=Ok 总数 | L13a Ok | L13a Err |")
    lines.append("|---|---|---|---|")
    pure_all = []
    for g in ("A", "B", "C"):
        rs = [r for r in by_group.get(g, []) if r["info"].get("np") == "ok"]
        pure_all.extend(rs)
        ok = sum(1 for r in rs if r["l13a"] == "Ok")
        lines.append(f"| {g} | {len(rs)} | {ok} | {len(rs) - ok} |")
    lines.append("")
    pure_ok = sum(1 for r in pure_all if r["l13a"] == "Ok")
    lines.append(f"合计：{len(pure_all)} 条，L13a Ok {pure_ok} 条（{pct(pure_ok, len(pure_all))}）。\n")

    # 失败归因
    lines.append("## L13a 失败归因（按类别）\n")
    lines.append("| 组 | 类别 | 条数 |")
    lines.append("|---|---|---|")
    for g in ("A", "B", "C"):
        c = Counter(classify(r) for r in by_group.get(g, []) if r["l13a"] == "Err")
        for k, v in c.most_common():
            lines.append(f"| {g} | `{k}` | {v} |")
    lines.append("")

    # 纯语法面子集的失败归因
    lines.append("## 纯语法面子集失败归因\n")
    lines.append("| 类别 | 条数 |")
    lines.append("|---|---|")
    c = Counter(classify(r) for r in pure_all if r["l13a"] == "Err")
    for k, v in c.most_common():
        lines.append(f"| `{k}` | {v} |")
    lines.append("")

    # 分歧清单
    lines.append("## 判定分歧（一边 Ok 一边 Err）\n")
    div = [r for r in rows if (r["l13"] == "Ok") != (r["l13a"] == "Ok")]
    lines.append(f"共 {len(div)} 条。\n")
    lines.append("| 组 | case | L13 | L13a | 原因摘要 |")
    lines.append("|---|---|---|---|---|")
    for r in div[:60]:
        lines.append(f"| {r['group']} | {r['case']} | {r['l13']} | {r['l13a']} | {short(r['info'].get('l13a',''))} |")
    lines.append("")

    # Ok 但丢了声明（语义上不可靠的“通过”）
    lines.append("## L13a Ok 但桥丢弃过声明（不可靠通过）\n")
    suspicious = [r for r in rows if r["l13a"] == "Ok" and r["info"]["_drops"]]
    lines.append(f"共 {len(suspicious)} 条。\n")
    for r in suspicious[:40]:
        lines.append(f"- `{r['case']}`：{r['info'].get('bridge','')}")
    lines.append("")

    text = "\n".join(lines)
    with open(md_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    print(text)
    return 0


def pct(a: int, b: int) -> str:
    return f"{100.0 * a / b:.1f}%" if b else "n/a"


def short(s: str, n: int = 70) -> str:
    s = s.replace("|", "\\|").replace("\n", " ")
    return s[:n] + ("…" if len(s) > n else "")


if __name__ == "__main__":
    sys.exit(main())
