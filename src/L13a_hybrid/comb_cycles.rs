//! 组合环检测的**纯核**（从 L13 `cxt.rs` 原样移植）：
//! 解析边表 → Tarjan SCC → 简单环重建 → 逐环互斥条件豁免，
//! 产出 `(code, module, signal, message)` 报告元组。
//!
//! 与 L13 相同：纯 Rust 字符串处理，不依赖 `Val`/`Nat` 表示，因此可整段搬运；
//! 基元 `check_comb_cycles`（`Cxt::new` 注册）在 `prim_reduce` 里调用它并把报告
//! 追加进 `CheckIssues` 通道（HDL030 同模块 / HDL031 经实例）。

/// "eq:<exprKey>:<digits>" -> (exprKey, digits); anything else -> None.
fn parse_eq_leaf(s: &str) -> Option<(&str, &str)> {
    let r = s.strip_prefix("eq:")?;
    let (sel, v) = r.rsplit_once(':')?;
    if !v.is_empty() && v.bytes().all(|c| c.is_ascii_digit()) { Some((sel, v)) } else { None }
}

/// Condition-leaf mutual exclusion (design §3.3, string form):
///   1. `c` vs `!c` (a leading '!' marks the negated leaf); or
///   2. eq:s:v1 vs eq:s:v2 over the same selector with different values
///      (distinct switch arms of one selector).
fn leaf_contradx(a: &str, b: &str) -> bool {
    if a == b { return false; }
    if a.strip_prefix('!') == Some(b) || b.strip_prefix('!') == Some(a) { return true; }
    match (parse_eq_leaf(a), parse_eq_leaf(b)) {
        (Some((s1, v1)), Some((s2, v2))) => s1 == s2 && v1 != v2,
        _ => false,
    }
}

/// Any pair of leaves from the two sets mutually exclusive?
fn leaves_contradict(l1: &[String], l2: &[String]) -> bool {
    l1.iter().any(|a| l2.iter().any(|b| leaf_contradx(a, b)))
}

/// Pure core of `check_comb_cycles`, SHARED with the twin engine's
/// `PrimId::CheckCombCycles` arm (bump_spine_iter/prim.rs): parse + Tarjan
/// SCC + simple-cycle reconstruction + PER-CYCLE mutual-exclusion exemption.
/// Returns (code, module, signal, message) report tuples.
pub(crate) fn comb_cycle_reports(module: &str, blob: &str) -> Vec<(String, String, String, String)> {
    let mut out: Vec<(String, String, String, String)> = Vec::new();
    if module.is_empty() || blob.is_empty() { return out; }

    // ---- parse edges, intern nodes (linear intern: module-scale node counts)
    let mut nodes: Vec<String> = Vec::new();
    let mut intern = |s: &str, nodes: &mut Vec<String>| -> usize {
        if let Some(i) = nodes.iter().position(|n| n == s) { return i; }
        nodes.push(s.to_string());
        nodes.len() - 1
    };
    struct Edge { dst: usize, src: usize, cross: String, leaves: Vec<String> }
    let mut edges: Vec<Edge> = Vec::new();
    for line in blob.split('\n') {
        if line.is_empty() { continue; }
        let parts: Vec<&str> = line.splitn(4, '|').collect();
        if parts.len() < 4 { continue; }
        let leaves: Vec<String> = parts[3].split(';').filter(|s| !s.is_empty()).map(|s| s.to_string()).collect();
        edges.push(Edge {
            dst: intern(parts[0], &mut nodes),
            src: intern(parts[1], &mut nodes),
            cross: parts[2].to_string(),
            leaves,
        });
    }
    if edges.is_empty() { return out; }

    // ---- adjacency by source (data-flow direction: src -> dst)
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    for (ei, e) in edges.iter().enumerate() {
        adj[e.src].push(ei);
    }

    // ---- iterative Tarjan SCC
    const NIL: usize = usize::MAX;
    let mut index = vec![NIL; nodes.len()];
    let mut lowlink = vec![0usize; nodes.len()];
    let mut on_stack = vec![false; nodes.len()];
    let mut stack: Vec<usize> = Vec::new();
    let mut next_index = 0usize;
    let mut scc_of = vec![NIL; nodes.len()];
    let mut sccs: Vec<Vec<usize>> = Vec::new();
    for start in 0..nodes.len() {
        if index[start] != NIL { continue; }
        index[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        stack.push(start);
        on_stack[start] = true;
        // frames: (node, edge cursor into adj[node])
        let mut frames: Vec<(usize, usize)> = vec![(start, 0)];
        while let Some(frame) = frames.last_mut() {
            let (v, ci) = *frame;
            if ci < adj[v].len() {
                frame.1 += 1;
                let w = edges[adj[v][ci]].dst;
                if index[w] == NIL {
                    index[w] = next_index;
                    lowlink[w] = next_index;
                    next_index += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    frames.push((w, 0));
                } else if on_stack[w] && index[w] < lowlink[v] {
                    lowlink[v] = index[w];
                }
            } else {
                frames.pop();
                if let Some(parent) = frames.last_mut() {
                    if lowlink[v] < lowlink[parent.0] {
                        lowlink[parent.0] = lowlink[v];
                    }
                }
                if lowlink[v] == index[v] {
                    let id = sccs.len();
                    let mut scc = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        scc_of[w] = id;
                        scc.push(w);
                        if w == v { break; }
                    }
                    sccs.push(scc);
                }
            }
        }
    }

    // ---- per-SCC: candidate rings (|SCC| >= 2, or a single self-edge),
    // simple-cycle reconstruction, PER-CYCLE mutual-exclusion exemption,
    // report.
    for scc in sccs.iter() {
        let id = scc_of[scc[0]];
        let internal: Vec<usize> = (0..edges.len())
            .filter(|&ei| scc_of[edges[ei].src] == id && scc_of[edges[ei].dst] == id)
            .collect();
        let self_loop = internal.iter().any(|&ei| edges[ei].src == edges[ei].dst);
        if scc.len() < 2 && !self_loop { continue; }
        // Fast pre-filter ONLY (§3.3): if no pair of internal edges carries
        // mutually exclusive conditions, no simple cycle in this SCC can be
        // exempt and the per-cycle check below is skipped outright. The
        // pre-filter never exempts anything by itself — a contradiction
        // between two edges that do not share a ring must not silence the
        // rings they do belong to (the old SCC-level shortcut exempted the
        // whole SCC on exactly such a pair and went silent on real rings).
        let scc_contra = (0..internal.len()).any(|i| {
            (i + 1..internal.len()).any(|j| {
                leaves_contradict(&edges[internal[i]].leaves, &edges[internal[j]].leaves)
            })
        });
        // Simple cycles: enumerate simple cycles across the SCC (bounded: 100_000 DFS
        // steps, 4096 recorded rings), then judge the exemption on each cycle's OWN edge set.
        // Enumerating only cycles through the minimum-index node misses a real non-exempt ring
        // when a DIFFERENT (exempt) ring happens to touch that node. Enumerate from every start
        // node in SCC order, restricted to nodes >= start in SCC-min-order so each simple cycle
        // is enumerated ONCE (anchored at its minimum node) and still covers cycles that avoid
        // the SCC's global min node.
        let mut scc_sorted = scc.clone();
        scc_sorted.sort_unstable();
        let mut cycles: Vec<(Vec<usize>, Vec<usize>)> = Vec::new(); // (node path, edge path)
        let mut on_path = vec![false; nodes.len()];
        let mut path: Vec<usize> = Vec::new();
        let mut path_edges: Vec<usize> = Vec::new();
        let mut steps = 0usize;
        {
            fn dfs(
                cur: usize,
                start: usize,
                adj: &[Vec<usize>],
                edges: &[Edge],
                scc_of: &[usize],
                id: usize,
                on_path: &mut [bool],
                path: &mut Vec<usize>,
                path_edges: &mut Vec<usize>,
                cycles: &mut Vec<(Vec<usize>, Vec<usize>)>,
                steps: &mut usize,
            ) {
                *steps += 1;
                if *steps > 100_000 || cycles.len() >= 4096 { return; } // bounded
                for &ei in adj[cur].iter() {
                    if *steps > 100_000 || cycles.len() >= 4096 { return; }
                    let w = edges[ei].dst;
                    if scc_of[w] != id || w < start { continue; }
                    if w == start {
                        let mut np = path.clone();
                        np.push(start);
                        let mut ep = path_edges.clone();
                        ep.push(ei);
                        cycles.push((np, ep));
                        continue;
                    }
                    if !on_path[w] {
                        on_path[w] = true;
                        path.push(w);
                        path_edges.push(ei);
                        dfs(w, start, adj, edges, scc_of, id, on_path, path, path_edges, cycles, steps);
                        path_edges.pop();
                        path.pop();
                        on_path[w] = false;
                    }
                }
            }
            for &start in scc_sorted.iter() {
                if steps > 100_000 || cycles.len() >= 4096 { break; }
                on_path[start] = true;
                path.clear();
                path.push(start);
                path_edges.clear();
                dfs(start, start, &adj, &edges, &scc_of, id, &mut on_path, &mut path, &mut path_edges, &mut cycles, &mut steps);
                on_path[start] = false;
            }
        }
        let _cut_short = steps > 100_000 || cycles.len() >= 4096;
        // Per-cycle exemption + report; parallel-edge twins (same node
        // sequence) dedup to the first report.
        let mut reported: Vec<(String, String)> = Vec::new(); // (sig, path)
        for (npath, epath) in cycles.iter() {
            let exempt = scc_contra
                && (0..epath.len()).any(|i| {
                    (i + 1..epath.len()).any(|j| {
                        leaves_contradict(&edges[epath[i]].leaves, &edges[epath[j]].leaves)
                    })
                });
            if exempt { continue; }
            let names: Vec<&str> = npath.iter().map(|&i| nodes[i].as_str()).collect();
            let sig = nodes[npath[0]].clone();
            let path_str = names.join(" -> ");
            if reported.iter().any(|(s, p)| s == &sig && p == &path_str) { continue; }
            let cross = epath.iter().map(|&ei| edges[ei].cross.as_str()).find(|c| !c.is_empty());
            match cross {
                Some(inst) => out.push((
                    "HDL031".to_string(),
                    module.to_string(),
                    sig.clone(),
                    format!("combinational loop through instance '{}': {}", inst, path_str),
                )),
                None => out.push((
                    "HDL030".to_string(),
                    module.to_string(),
                    sig.clone(),
                    format!("combinational loop: {}", path_str),
                )),
            }
            reported.push((sig, path_str));
        }
        if reported.is_empty() {
            // The bounded search completed no ring (or was cut short with
            // every enumerated ring exempt): report "exists" via the first
            // internal edge, no full path — never stay silent on a candidate
            // SCC we could not finish examining.
            let e = &edges[internal[0]];
            let cross = internal.iter().map(|&ei| edges[ei].cross.as_str()).find(|c| !c.is_empty());
            let sig = nodes[e.src].clone();
            let path_str = format!("{} -> {}", nodes[e.src], nodes[e.dst]);
            match cross {
                Some(inst) => out.push((
                    "HDL031".to_string(),
                    module.to_string(),
                    sig,
                    format!("combinational loop through instance '{}': {}", inst, path_str),
                )),
                None => out.push((
                    "HDL030".to_string(),
                    module.to_string(),
                    sig,
                    format!("combinational loop: {}", path_str),
                )),
            }
        }
    }
    out
}
