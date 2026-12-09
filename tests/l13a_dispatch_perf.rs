#![cfg(feature = "l13a")]
//! 派发不得重新精化接收者的性能钉（2026-12-10）。
//!
//! 背景：`trait_wrap` 过去把接收者的 `Raw` 塞回合成项 `let $m = …; $m <args> x`，
//! 于是合成项精化时接收者子树被**再精化一次**；而接收者本身又是上一次派发的结果
//! （`(("a" + "b") + "c") + "d"`），长链因此 2^depth 爆炸：修复前 200 项 `+` 链
//! 是**分钟级**（探针跑 9 个用例 10 分钟超时）。
//!
//! 现在合成项只产「派发 shim」，接收者经 `insert` 后按项层 `Tm::App` 应用一次。
//! 本文件的预算取得很松（30s），只拦「回到指数」这种量级的退化，不卡常数因子。
//!
//! **大栈**：链式精化本身是深的（与 `l13a` bin 的 1 GiB worker 同理），release 下
//! 默认 2 MiB 测试线程栈会溢出，因此每个用例在 512 MiB 栈线程里跑（仓内既有写法）。

use elaboration_zoo_lsp::L13a_hybrid;
use std::time::Instant;

fn on_big_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(f)
        .expect("spawn big-stack worker")
        .join()
        .expect("worker panicked");
}

/// 300 项字符串拼接链：`"a" + "b" + …`。
#[test]
fn long_concat_chain_is_not_exponential() {
    on_big_stack(|| {
        let n = 300usize;
        let mut body = String::from("\"a\"");
        for _ in 0..n {
            body.push_str(" + \"b\"");
        }
        let src = format!("def chain: String = {body}\n");
        let t0 = Instant::now();
        let r = L13a_hybrid::check_with_prelude(&src, 0, false);
        let ms = t0.elapsed().as_millis();
        assert!(r.error.is_none(), "{:?}", r.error);
        // 新实现：debug 下 300 项约 1.5s（含 core prelude ~0.2s）。
        assert!(ms < 30_000, "300 项 + 链耗时 {ms}ms —— 派发又退回重精化接收者？");
    });
}

/// 200 项结构体字段投影 + 拼接链（投影路径同样不得重精化接收者）。
#[test]
fn long_projection_chain_is_not_exponential() {
    on_big_stack(|| {
        let n = 200usize;
        let mut sum = String::from("p.a");
        for _ in 0..n {
            sum.push_str(" + p.b");
        }
        let src = format!(
            "struct Pair {{\n    a: Nat\n    b: Nat\n}}\n\ndef proj[p: Pair]: Nat = {sum}\n"
        );
        let t0 = Instant::now();
        let r = L13a_hybrid::check_with_prelude(&src, 0, false);
        let ms = t0.elapsed().as_millis();
        assert!(r.error.is_none(), "{:?}", r.error);
        assert!(ms < 30_000, "200 项投影链耗时 {ms}ms —— 派发又退回重精化接收者？");
    });
}
