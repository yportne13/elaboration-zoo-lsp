# Reference `DanglingLevel` on typed values inside defs（诊断，2026-12-23）

> 状态：**未修**。本轮修引擎的实验在共享树上曾把编译打断约 20 分钟，已回退；
> 诊断本身是有效的，记在这里供后续切片。

## 最小复现

```typort
def incT[w: Nat](v: UInt[w]): UInt[w] = v + 1
def mkV(): UInt[8] = UInt.mk(None, createWidth("v", 8))
println(incT[8](mkV()))
```

- **L13a**：Ok。
- **Reference**：`DanglingLevel` panic（`src/L13_namespace/mod.rs:1703` 的 `lvl2ix` 护栏），
  栈为 `lvl2ix → Infer::quote_inner (mod.rs:4476/4477) → quote_dec → nf`。

## 根因（已被现场打印确认）

- 崩的时候 quote 的上下文是 `l = 0`，被 quote 的值里含 **`HType::hBits(w)` 且 `w = Rigid(0)`**。
- 也就是说：`def incT[w]` 体内由 `tcoreUBin` 构造的 `CoreBox`（`TExpr` 索引里的宽度）捕获的是
  **定义声明上下文的刚性宽度**，而不是应用点的 8。`tcore` 是**语法载荷**（不会被求值），
  所以它带着一个 `Rigid(0)` 一路进到 `nf`/quote，越界。
- 这类「求解出来的 meta 被冻结成绝对 `Val`」和 `docs/l13-typeclass-instance-nat-param-bug.md` 是同一族：
  `MetaEntry::Solved(Rc<Val>)` 无法表达**随上下文参数化**的解，于是隐式宽度在应用点没有被代入。
- 固定宽度的用法（`w` 就是具体 8）不受影响——`Nat(8)` 是闭值。

## 试过的修法（未完成、已回退）

- 在 **def 泛化边界**把已解的开放 meta 重化成定义自身层级的 de Bruijn 变量（zonk/reify），
  让应用点通过替换拿到正确宽度。实现上需要重构三处 iterator map（改为显式循环 + `zonk_rebuild_list`），
  编译修好后**未跑完门禁**（被回退以解锁其它 agent），因此**不能声称有效**。

## 后续最小诚实边界

1. 先落地**不 panic**：在 def 边界检测越界层级，转成 **ERROR 诊断**（`eval_budget::DanglingLevel` 已经是
   类型化 payload，三处 LSP catch_unwind 边界也认得），而不是 `panic_any`。这是编译器健壮性要求，
   与「修不修泛化」解耦。
2. 再评估 zonk/reify 的通用修法；验收标准是：上面的最小复现在 Reference 上 Ok，
   且 `--lib L13_namespace::` 保持 602/0/13、Reference sanity 绿。
3. 修好之后才能把 `hdl-signals.typort` 的 `counter` 改成 typed surface 运算符（`16-counter` 才能真正进 core）。

## 为什么值得修

- 任何「带 Nat 参数的 def 里用 typed 算子」都会撞上它（不只是 counter）；
- 它让 Reference 与 L13a 在**同一份 prelude**上分叉（L13a Ok、Reference panic），而 lib 门禁用 Reference。
