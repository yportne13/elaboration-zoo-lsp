#!/usr/bin/env bash
# tools/gate_l13.sh — L13 提交前门禁（lib + hdl042）。
#
# 2026-12-22：L13 twin（bump_spine_iter 孪生引擎）不再维护。
#   - twin 测试用 `l13-twin` feature 门封存（默认不编译）：tests/twin_engine_tests.rs、
#     tests/l13_twin_examples_gate.rs 首行 `#![cfg(feature = "l13-twin")]`；
#     bump_spine_iter 的 in-crate test module 改为 cfg(all(test, feature="l13-twin"))。
#   - 原 parity（l13_fast_parity --features l13-twin）与 twin_lsp（twin_engine_tests）
#     两件套已从本门禁删除；门禁只剩 lib + hdl042。
#
# 用法：
#   bash tools/gate_l13.sh                                  # 快速口径（日常改 L13 后跑这个）
#   CARGO_TARGET_DIR="$PWD/target_gate" bash tools/gate_l13.sh
#   bash tools/gate_l13.sh --release --quiet                # 其余位置参数原样追加到每次 cargo test
#
# 小写过滤器陷阱：`cargo test --lib l13`（小写）静默跑 0 个测试——测试
#   过滤器区分大小写，lib 测试路径全部形如 `L13_namespace::...`。手敲命令
#   务必写 `L13_namespace`；本脚本统一用大写。
#
# 慢测试说明：`module_probe_tests::probe_timing`（3.9-5.3s，且向工作目录写
#   probe-out.txt）已按 docs §3.4 加 `#[ignore]`，不进任何口径；显式跑法：
#   cargo test --lib probe_timing -- --ignored --nocapture
set -u
cd "$(dirname "$0")/.." || exit 1

EXTRA_ARGS=("$@")   # 透传给每次 cargo test 的附加 cargo 层 flag（如 --release --quiet，位于 `--` 之前）
if [ ${#EXTRA_ARGS[@]} -gt 0 ]; then
    echo "== 额外 cargo 参数: ${EXTRA_ARGS[*]}"
fi

LOGDIR="${CARGO_TARGET_DIR:-$PWD/target}"
LOGDIR="$LOGDIR/gate_l13_logs"
mkdir -p "$LOGDIR"

fail=0
t_all=$SECONDS

# 每套件例数下限（与 tools/gate_l13.ps1 的 -MinLib/-MinHdl042 对齐）。被 feature 门关掉的套件会编译成**空 crate**，
# 此时 `test result: ok. 0 passed` 依旧 exit 0，所以每个套件都设下限。
MIN_LIB="${GATE_MIN_LIB:-500}"
MIN_HDL042="${GATE_MIN_HDL042:-2}"

run_suite() {
    local name="$1" min="$2" t0 line passed; shift 2
    t0=$SECONDS
    echo "==> [$name] $*"
    if "$@" >"$LOGDIR/$name.log" 2>&1; then
        line=$(grep "^test result" "$LOGDIR/$name.log" | head -1)
        echo "    $line"
        passed=$(printf '%s' "$line" | sed -n 's/.* \([0-9][0-9]*\) passed.*/\1/p')
        if [ -z "$passed" ]; then
            echo "    [$name FAILED — 日志里找不到 'test result' 行: $LOGDIR/$name.log]"
            fail=1
        elif [ "$passed" -lt "$min" ]; then
            echo "    [$name TOO FEW — $passed < $min（套件被 feature 门关成空 crate 了？）]"
            fail=1
        else
            echo "    [$name ok: $((SECONDS - t0))s]"
        fi
    else
        echo "    [$name FAILED — 完整输出: $LOGDIR/$name.log]"
        grep -E "^error|FAILED|panicked at" "$LOGDIR/$name.log" | head -20 | sed 's/^/    /'
        fail=1
    fi
}

run_suite lib        "$MIN_LIB"    cargo test --lib L13_namespace:: "${EXTRA_ARGS[@]+"${EXTRA_ARGS[@]}"}"
# HDL042 的**双引擎**钉子（hdl042_engine_tests）。它在集成 target 里跑。
run_suite hdl042     "$MIN_HDL042" cargo test --test hdl042_engine_tests "${EXTRA_ARGS[@]+"${EXTRA_ARGS[@]}"}"

echo "== gate_l13: total $((SECONDS - t_all))s, fail=$fail, logs: $LOGDIR"
exit "$fail"
