//! Worktree-only microbenchmark for L13a LSP per-keystroke kick latency.
// Build: cargo build --release --bin l13a-lsp-bench
// Usage: l13a-lsp-bench <typort-file> <repeats>

use elaboration_zoo_lsp::{Backend, Engine};
use elaboration_zoo_lsp::client::ClientLike;
use lsp_types::*;

#[derive(Default)]
struct NoopClient;
impl ClientLike for NoopClient {
    fn publish_diagnostics(&self, _u: lsp_types::Url, _d: Vec<Diagnostic>, _v: Option<i32>) {}
    fn show_message(&self, _t: MessageType, _m: String) {}
    fn log_message(&self, _t: MessageType, _m: String) {}
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let path = args.get(1).map(|s| s.as_str()).unwrap_or("examples/hdl/07-registers.typort");
    let n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(20);
    let src = std::fs::read_to_string(path).unwrap();
    let b = Backend::new_with_engine(NoopClient, Engine::L13a);
    let t0 = std::time::Instant::now();
    b.load_prelude();
    let t_load = t0.elapsed().as_secs_f64();
    let uri = lsp_types::Url::parse("file:///bench_kick.typort").unwrap();
    let mut times = Vec::new();
    for i in 0..n {
        // Slightly vary trailing whitespace to simulate edits without semantic change.
        let mut s = src.clone();
        for _ in 0..(i % 5) { s.push('\n'); }
        let ts = std::time::Instant::now();
        b.process_file(&uri, &s, Some(i as i32));
        times.push(ts.elapsed().as_secs_f64() * 1000.0);
    }
    times.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let min = times[0];
    let med = times[times.len() / 2];
    println!("load_prelude={:.1}ms per_kick_min={:.2}ms per_kick_med={:.2}ms", t_load * 1000.0, min, med);
}