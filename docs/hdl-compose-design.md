# HDL typed core S4：层次实例契约组合（compose）设计与落地

日期：2026-12-21。范围：只新增 `examples/hdl_compose_proof.typort`、
`tests/hdl_compose_proof_tests.rs` 与本文件；不改 `src/prelude/**`、gate、共享设计文档。

## 1. 目标

S3 已有 `CoreEnv` / `CoreSpec` / `Satisfies` / `Verified`（S3-A）以及
`CombCore.insts` / `CoreConn` / `eInstOut` / `coreInstEnvByName` / `coreInstOut`（S3-B）。
`examples/hdl_hierarchy_builder.typort` 的 `topSatisfies` 仍是手写的一条
`childSatisfies (coreInstEnvByName topCore env "u")`。
本切片把它抬成**可复用的泛型组合规则**，并在真实 builder 层级上跑通
leaf → mid → top 两层实例，另加两个上下文（`when` 分支 / typed 算子输入）。

## 2. 组合规则（generic helpers）

核心观察：`Satisfies core spec` 就是 `(env: CoreEnv) -> spec core env`，所以
「已验证子模块 → 父模块」的组合证明就是**函数应用**，不需要重证子模块、也没有新公理。

```typort
def verifiedUse[spec: CoreSpec](v: Verified[spec], env: CoreEnv): spec v.core env =
    v.proof env

def instLiftSpec(spec: CoreSpec, child: CombCore, inst: String): CoreSpec =
    parent => env => spec child (coreInstEnvByName parent env inst)

def composeProof[spec: CoreSpec](v: Verified[spec], parent: CombCore, inst: String, env: CoreEnv)
    : instLiftSpec spec v.core inst parent env =
    verifiedUse v (coreInstEnvByName parent env inst)

def composeVerified[spec: CoreSpec](v: Verified[spec], parent: CombCore, inst: String)
    : Verified[instLiftSpec spec v.core inst] =
    Verified.mk[instLiftSpec spec v.core inst] parent (composeProof v parent inst)
```

- `instLiftSpec` 是父合同：**子合同在父模块为该实例派生的子 env 上成立**。
- `composeVerified` 对任意 `spec` / `parent` / `inst` 成立，返回 `core = parent`、
  `proof = composeProof ...` 的 `Verified`；组合没有引入任何 `axiom` / `//#[trusted]`。
- `verifiedUse` 只是 `v.proof` 的命名投影。

### 2.1 从 lifted spec 到父模块自身输出合同：definitional bridge

`instLiftSpec` 本身只谈派生 env；要把 `composeVerified` 的结果当成父模块输出的具体
行为合同，需要下面的 `rfl`（**type-valued**）桥：

```typort
def midLiftBridge(env: CoreEnv):
    Eq (instLiftSpec LeafMuxContract composeLeafCore "u" composeMidCore env)
       (LeafMuxContract composeMidCore env) = rfl
```

左边展开 = `LeafMuxContract composeLeafCore (coreInstEnvByName composeMidCore env "u")`；
右边展开 = `Eq (coreOut[hBits 8] composeMidCore env "y") (Some (leafMuxVal env))`。
归约链：

1. 父 def `y := eInstOut u y` → `coreEvalQuery` 的 `eInstOut` arm →
   `coreInstOut` / `coreOut` 在 `coreInstEnvByName … "u"` 下取子模块输出；
2. 子 `coreOut` 的 def 类型匹配走 `hTypeDecEq` + `castHVal`（都是可归约的具体宽度）；
3. 连接表是恒等接线（`u.a := a` 等），所以 `coreInstEnvByName … "u"` 在 `sel/a/b` 上
   归约回父 env 的同名投影；
4. 于是两边定义相等，`rfl` 成立。`topLiftBridge` 对两层嵌套同理。

这就是 S3 手写 `topSatisfies` 能 `rfl` 的定义相等性，只是现在显式命名为桥引理。

## 3. 具体层级（真实 builder：leaf → mid → top）

`composeLeaf` 是 UInt[8] mux2（`when sel { y := a } otherwise { y := b }`）。

`composeMid` 实例化 `composeLeaf` 为 `u`，`u.a := a / u.b := b / u.sel := sel`，
`y := u.y`；`composeTop` 再实例化 `composeMid` 为 `m` 并同样接线。三个 `lowerTopTree`
都是 `Some`，`composeLeaf_lowers` / `composeMid_lowers` / `composeTop_lowers` 均为 `rfl`。

- `leafSatisfies(env): LeafMuxContract composeLeafCore env = rfl`；
- `leafVerified : Verified[LeafMuxContract]`；
- `midComposed : Verified[instLiftSpec LeafMuxContract composeLeafCore "u"]`
  `= composeVerified leafVerified composeMidCore "u"`；
- `midSatisfies(env): LeafMuxContract composeMidCore env = midComposed.proof env`
  （只靠定义相等转换，不写新 rfl）；
- `midVerified : Verified[LeafMuxContract] = Verified.mk[…] composeMidCore midSatisfies`；
- `topComposed = composeVerified midComposed composeTopCore "m"`，
  `topSatisfies = topComposed.proof env`，`topVerified` 同上。

因此两层嵌套的 `Verified` 父合同完全复用 leaf 的那一份 `rfl`；没有任何一层重证。

## 4. 加分上下文

### 4.1 子在 `when` 分支里被读（`composeWhen`）

```typort
when gate { y := u.y } otherwise { y := b }
```

lowering 成功（`composeWhen_lowers = rfl`）；`coreOut … "y"` 归约到 `eMux` 的 HVal 层
`whenMuxVal env = hvalMuxBool[hBits 8] (env hBool "gate") (leafMuxVal env) (env (hBits 8) "b")`。
- 直接契约：`whenSatisfiesRfl(env): WhenContract composeWhenCore env = rfl`；
- 组合契约：`whenInstOutEq` 用 `optionPickEq` 把 `leafSatisfies (coreInstEnvByName … "u")`
  的 `coreOut = Some …` 等式转成 `coreInstOut` 的值等式，再用 `cong` 代进 `eMux`
  的 `hvalMuxBool` 上下文，得 `whenSatisfiesViaChild`；`whenVerified` 打包。

### 4.2 子输出作为 typed 算子输入（`composeOp`，S3-D）

```typort
sum := u.y + b
```

lowering 成功（`composeOp_lowers = rfl`）；输出归约到
`opSumVal env = ubinVal[8] ubAdd (leafMuxVal env) (env (hBits 8) "b")`。
同样有 `opSatisfiesRfl`（直接 rfl）与 `opSatisfiesViaChild`
（`opInstOutEq` + `cong (x => Some (ubinVal[8] ubAdd x (env (hBits 8) "b")))`），
以及 `opVerified : Verified[OpContract]`。

`optionPick` / `optionPickEq` 是这两个上下文共用的 helper：

```typort
def optionPick[t: HType](o: Option[HVal t]): HVal t = match o {
    case None => zeroVal t
    case Some(v) => v
}
def optionPickEq[t: HType](o: Option[HVal t], v: HVal t, h: Eq o (Some v)): Eq (optionPick o) v =
    match h { case refl(a) => rfl }
```

这是 `Eq` 的归纳消去（`refl` 分支），不碰任何不可靠手段。

## 5. 测试与证据

- 新增 `tests/hdl_compose_proof_tests.rs`：L13a full-prelude `run_with_full_prelude` 返回 `Ok`，
  输出含 `compose proof ok` 且至少 5 个 `Eq[Boolean]::refl(Boolean::true)`
  （leaf/mid/top/when/op 五个 lowering proof）；`Backend::new_with_engine(…, Engine::L13a)`
  + `load_prelude` + `process_file` 无 `DiagnosticSeverity::ERROR`。
- 命令：`cargo test --features l13a --test hdl_compose_proof_tests` → 1 passed。
- CLI 冒烟：`target/debug/l13a.exe check examples\hdl_compose_proof.typort --full-prelude --json`
  → `verdict: Ok`，输出 5 个 true refl + `compose proof ok`。

## 6. 已知限制 / 诚实记录

1. `instLiftSpec` 自身只陈述「子合同在派生 env 成立」，并不直接谈父模块输出；
   对具体父模块把它认作输出合同靠的是显式 `rfl` 桥（`midLiftBridge` / `topLiftBridge`）以及
   `midSatisfies` / `topSatisfies` 的类型转换。对**任意**父表达式上下文的通用同余定理没有做。
2. `coreInstEnvByName` 在找不到实例名时退回 `env`（prelude 现状），所以 `composeVerified`
   对不存在的实例名也「成立」；这只是 lifted spec 的定义，不代表任何关于父输出的断言。
   真正使用时要配合具体父模块的桥（本文件只在真实存在实例的 mid/top/when/op 上写桥）。
3. 只覆盖具体宽度 8、builder 产生的具体 `CombCore`；没有 `∀w` 的参数化组合定理或时序核心。
4. `composeOp` 仍有 legacy HDL 检查器的两条 warning（HDL001 `u_y` 未驱动 / HDL022 `u.y`
   实例端口未连接，因旧 codegen 不识别 typed operator 里的实例输出；既有 `hdl_hierarchy_builder.typort`
   的 `builderOpTop` 同样有这两条）。L13a 无 ERROR，不影响 typed core lowering/契约。
5. 按任务约定没有改 `tests/hdl_l13a_examples_gate.rs`；若要入 gate，需由 lead 统一添加示例并更新计数。
