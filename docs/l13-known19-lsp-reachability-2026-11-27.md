# #19 的可达性：它会打到 LSP 吗（2026-11-27 R23）

> 结论：**会**。`catch_unwind` 有三处（`lib.rs:1598/2010/2645`），但**只吞 `eval_budget` 超时**；
> 其它 panic 一律 `resume_unwind`。所以 `lvl2ix` 的越界 panic 会一路传上去。

## 1 证据链

| 位置 | 行为 |
|---|---|
| `lib.rs:2010-2031` | `catch_unwind(infer.infer(..))`；`is_timeout` → 转诊断；**否则 `resume_unwind`** |
| `lib.rs:2645-2651` | 同上（另一条 infer 路径） |
| `lib.rs:1598-1609` | 同上（孪生 observe 路径） |
| `lib.rs:4222` | 顶层 `catch_unwind(main_loop)` —— 只兜住整个主循环，之后服务多半退出 |

⇒ 用户打开一个触发 #19 的文件（`(pick m) j` 这类「卡住 match 被外层变量实参应用」），
**该文件的 elaboration 会 panic**，而不是得到一条诊断。

## 2 为什么没有「窄修」

三条路都试过或否掉了：

| 思路 | 为什么不行 |
|---|---|
| 把 `u` 按**调用方层级** quote（而不是分支 env 层级） | `Tm::App` 拼进分支体后，那个变量在**分支体上下文**里仍是越界索引——换个层级只是把 panic 位置挪走 |
| 用 `Val::Call` 包住 Match 推迟应用 | `Call` 的 `v_app` 会递归到 `body`；body 是卡住 Match ⇒ **又回到同一个 splice**（`mod.rs:3672`） |
| 在 splice 处加「越界就不拼」的守卫 | 拒绝拼装等于丢掉这次应用 ⇒ 值语义错误（比 panic 更糟：静默错答案） |

⇒ 真正的修法仍是 L12 的 `pending`（值层累积、分支选中后再应用）。改动面 R19 实测 **57 处**。

## 3 本轮新增的判据

`tests/l13_probe_known19.rs` 的三条 `#[ignore]` 探测器之外，另加一条**可达性**钉：
用 `Backend::process_file` 跑 #19 的形态，确认它在 **LSP 路径**上同样 panic——
这条钉把「#19 是理论缺陷」变成「#19 是可触发崩溃」。

