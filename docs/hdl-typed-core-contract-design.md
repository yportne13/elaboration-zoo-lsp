# HDL typed core S3：契约层（Satisfies / Verified）与层次实例复合 —— 最小可行设计

> 状态：**设计 + 可执行 probe 验证**（2026-12-20）。本轮只写本文件与 §6 列出的 target 探针，不改 src / examples / tests。
> 基线：master `404fddf2`；写作时共享工作树里有并行 agent 的 shift 切片改动（`hdl-core*.typort` 新增 eShl/eShr 等）。下文以**符号名**为准，行号可能漂移。
> 配套阅读：`hdl-typed-core-design.md` §1–§19、`hdl-typed-core-engine-issues.md`。本稿只回答 S3 的两件事：契约类型怎么编码、层次实例怎么进核心并复合。

---

## 0. 决策摘要（lead 可以直接照此拆分任务）

1. **契约层**（已双引擎验证，§2.1）：在 `hdl-core-sem.typort` 末尾追加四个声明——`CoreEnv`、`CoreSpec`、`Satisfies`、`Verified`：

   `CoreEnv` 沿用 `coreEvalExpr` 的 `ext` 形状 `(t: HType) -> String -> HVal t`（`Type 0`）；
   `CoreSpec := CombCore -> CoreEnv -> Type 0`（`Type 1`）；
   `Satisfies core spec := (env: CoreEnv) -> spec core env`（`Type 0`）；
   `struct Verified[spec: CoreSpec] { core: CombCore; proof: Satisfies core spec }`。

   **用法必须方括号**：`Verified[Mux2Spec]`、`Verified.mk[Mux2Spec] core proof`。直接用圆括号给 spec 会报 `can't unify expected: (x: ?) -> ? x, find: Type 0`。
2. **输入量化先取 env-level**（对 `env: CoreEnv` 全称量化）；`HVals (coreInputSigs core.sigs)` 的端口级版本也已编译通过（probe3），但工作量更大，列为可选 refinement（§2.3）。
3. **层次实例最小表示**（§3.1）：`CoreConn { port: String; value: CoreBox }`；`CombCore` 末尾加 `insts`，形式是**自递归元组** `List[Tuple3[String, CombCore, List[CoreConn]]]`（= 实例名, 子 core 值快照, 输入连接表）。Typort 不支持互递归 struct（§1.4 实证），所以不能另写互相引用 `CombCore`/`CoreInst` 两个 struct。
4. **一个必须先做的机械移动**：`CoreCtl` 在 `hdl-core.typort`，`CoreDef`/`CombCore` 现在在 `hdl-core-sem.typort`（后加载）。`CoreCtl.insts` 要引用 `CombCore`，必须把 `CoreDef`、`CombCore` 两个 struct **上移到 `hdl-core.typort`**（`CoreBox`/`CoreSig` 附近）；`hdl-core-sem.typort` 只留校验/denotation 算法。不移动就过不了名字解析（Typort 无前向引用）。
5. **新 TExpr 构造子** `eInstOut[t: HType](inst: String, port: String) -> TExpr t`。`coreEvalExpr` 的 eInstOut arm 把实例输出求值成 `coreOut[t] child (coreInstEnv parent env inst) port`；`coreInstEnv` 用父 env 求连接表达式（`CoreBox` + `hTypeDecEq` + `castHVal`，probe4 已验）。
6. **builder 钩子**（§3.2）：只改 `module` macro 的两个 typort arm（带/不带 `[cd]` 的两个），把子模块的 `_res` 传给新 `mkInstanceIfParentCore(bn.name, name, _res)`；blackbox / Verilog-compat arm 继续用旧 `mkInstanceIfParent`。父的 `u.port := rhs` 经现有 `createSignalExpr("", assign(subSignal(...), rhs))` 走到 `coreRecordStmt`，在那里记录 `CoreConn`；读子输出在 assignment 的 `toCore` 结果为 None 时按 `subSignal` 查 `hTypeDecEq` 后造 `eInstOut`（最小切片 RHS 直接是 `subSignal`，见 §4）。
7. **三步独立可交**：S3-A 契约（只改 `hdl-core-sem.typort` + 例子/测试）→ S3-B 层次 core 数据/denotation/校验（手写 core 测试，不碰 builder）→ S3-C builder 端到端（macro 钩子）。另有一个可选 S3-D：让 `u.y` 还能进 typed 算子（`toCoreBitsOp` 等加 `subSignal` arm + eInstOut 的 validation 遍历）。

---

## 1. 现状快照（设计依赖的事实）

### 1.1 契约要用的既有类型与函数（按当前 prelude 符号）

| 符号 | 形状 / 行为 | 所在 |
|---|---|---|
| `HType` | `hBool \| hBits w \| hUInt w \| hSInt w` | hdl-core.typort |
| `TExpr(t: HType)` | GADT；`eMux`、`eUBin`、`eSlice`、`eConcat`、`eResize`、shift 族…（S3d 后） | hdl-core.typort |
| `HVal(t: HType)` | `vBool` / `vBits` / `vUInt` / `vSInt` | hdl-core.typort |
| `CoreSig { name; ty; dir }` | `dir` 是 `dIn/dOut/dInternal` | hdl-core.typort |
| `CoreDef { target; ty; rhs: TExpr ty }` | dependent field | hdl-core-sem.typort |
| `CombCore { name; sigs: List[CoreSig]; defs: List[CoreDef] }` | GADT-indexed def 列表 | hdl-core-sem.typort |
| `CoreCtl { supported; sigs; cur: List[CoreBind]; frames }` | `ModuleDef.core`；builder 期的符号映射/分支栈 | hdl-core.typort |
| `coreEvalExpr[t](core, e, ext: (t:HType) -> String -> HVal t): HVal t` | eVar 先 `coreFindDef`，命中则 `hTypeDecEq`+`castHVal`+递归求 rhs，否则 `ext t name` | hdl-core-sem.typort；`//#[trusted]` |
| `coreOut[t](core, env, name): Option[HVal t]` | `coreFindDef` → 类型核对 → `Some` / `None` | hdl-core-sem.typort |
| `coreOutBool` / `coreOutBits[w]` / `coreOutBits8` | 上面函数的薄投影（None → false / zeros） | hdl-core-sem.typort |
| `lowerValidatedCore(name, sigs, defs)` | 校验 sig 良构、def 目标良构、def 类型对齐、无环 | hdl-core-sem.typort |
| `lowerCombCore` / `lowerTopTree` | `supported && frames == nil`，然后 `coreDefsOfMap md.core.cur` | hdl-core-sem.typort |
| `coreReaches` / `coreAcyclic` | 按 `cirReads(d.rhs)` 查可达性（fuel = def 数 + 1） | hdl-core-sem.typort |

现有证明（`examples/hdl_module_proof.typort`）全是**为某个具体模块手写 env 函数**再对输入变量分情况 `rfl`；**没有** `Satisfies`/`Verified`，也没有从 `lowerTopTree` 结果通用量化的定理。S3 的第一个增量就是补这个统一形状。

### 1.2 module 实例的现状（builder）

- `module ...` 的展开（`hdl-macros.typort` 的 `module` macro）会在 create 期间：保存 `_prev`；推一个新 `ModuleTree`（`ModuleDef.mk(name, cd, 0, nil, emptyCoreCtl)`）；建端口/执行 body；`let _res: ModuleTree = checkModuleTreeAll(get_global("ModuleTree"))`；恢复 `_prev`；`mkInstanceIfParent(bn.name, stringify $name)` —— 这个函数通过 `addExprToModuleHelper` 往**父** `ModuleDef.expr` 追加 `instance(instName, moduleName)`；最后把子模块每个端口绑定成 `subSignal(bn.name, stringify $port)` 的句柄。
- 父里 `u.a := a` / `y := u.y` 走 `hdl-types.typort` 的 `:=`：`pickAssign` → `createSignalExpr("", assign(...))` → `coreRecord(e)` → `coreRecordStmt`。
- `coreRecordStmt` 的 `assign` 分支用 `coreAssignLhsName lhs`：`subSignal` 不是声明的 signal → 返回 None → `coreUnsupported`（粘性 false）。`toCore[ty] rhs` 也不认识 `subSignal` → None。
- `instance(...)` 节点是 `addInstanceIfParent` 直接经 `addExprToModuleHelper` 加进 `md.expr` 的，**没有经过 `createSignalExpr/coreRecord`**。所以「创建了实例但一个 port 都没连/读」的模块今天不会被 `coreRecordStmt` 的 `_ => coreUnsupported` 抓到。

### 1.3 当前 lowering 在实例上的实测行为（probe5）

`target/agent-contract-probe5.typort` 用三个小模块实测（Reference + L13a 一致）：

| 模块 | 形状 | `builtIsSome` |
|---|---|---|
| AT0 | `let u = AC1.create`，无任何连接 | **true**（core 是空 sig/def 的 Some，实例被忽略） |
| AT1 | `let u = AC1.create`；`u.a := a`；`y := u.y` | **false**（走 `coreRecordStmt` → unsupported） |
| AT2 | `let u = AC1.create`；`y := a`（实例没被读） | **true**（实例被忽略） |

说明：
- 今天「实例存在但没被读」不进 core 的 supported 判定（实例没有 hook）。
- 只要用到一个 `subSignal` 就变 false。这就是 S3-C 要替换的现状：实例记录后，**所有**实例都必须有合法连接表（所有 `dIn` 恰好一次连接），AT0/AT1/AT2 都会变 None。更严格、语义更诚实（「可证核」不能无视实例）。
- probe5 还打出一堆 legacy `hdl-check` warning（HDL022/023/030）；那是 checker 对探针里的怪模样的输出，不影响本条结论，也与 typed-core 无关。

### 1.4 Typort 声明层面的实测约束（影响结构设计）

| 试验（probe 文件） | 结果 |
|---|---|
| `struct RecA { xs: List[RecA] }`（自递归 struct） | **接受** |
| `struct MutA { bs: List[MutB] }` 后声明 `MutB`（互递归） | **拒绝**：`error name not in scope: MutB` |
| `struct HCore { name; sigs; defs; insts: List[Tuple3[String, HCore, List[HConn]]] }` | **接受**（probe-hcore；`HCore` 值也能构造/投影） |
| 对 `List[...]` 结构递归的 helper | 接受；非结构递归的 helper（自调同参）被 size-change 检查拒绝：`cannot prove termination of recursive call to 'f'` |
| `def u: Type 1 = AgentEnv`、`def s: Type 2 = AgentSpec` 等 | 按 `Type N` 报对层级（见 §2.4） |
| `castHVal[h] v` | 不行，要 `castHVal[sig.ty, t] h v`（两个 HType 显参） |
| 对 `Tuple3` 类型要 `Tuple3[A,B,C]`（不许 `Tuple3 A B C`） | 见 probe2 初次失败；类型当值用是 `Tuple3[...]` |

因此 `CombCore.insts` 只能用自递归元组（`CoreInst` 若定义为独立 struct 就要求先声明 `CoreDef→CombCore→CoreInst→CombCore`，互递归不允许）。

### 1.5 Typort 侧已知限制（会决定 S3 能走到哪）

- **没有 proof irrelevance / 证明擦除**：`Verified` 的 `proof` 字段是普通的数据；两个同 `core` 不同证明的 `Verified` 值不相等，也没有「`Verified` 上 Eq 无意义」的自动擦除。不要把 `Verified` 塞进运行期硬件数据或做相等比较；证明项会被 normalize/打印（大 proof 会膨胀）。
- **终止检查**：L13a 有 size-change 终止检查（`//#[trusted]` 注释标记跳过）；Reference 用 `src/L13_namespace/elaboration.rs` 的 `TERMINATION_ALLOWLIST`（`coreEvalExpr` 已在 145 行）。`coreEvalExpr` 沿 `defs` 递归不是结构递归，已经 `//#[trusted]` + allowlist；新增沿 defs/实例的递归同理需要信任；纯 `List`/`TExpr` 结构递归不用。
- **两引擎 Nat 归一化不同**：Reference 的 `nat_add/mul/...` 是 prim，L13a 保持递归定义（`docs/hdl-typed-core-engine-issues.md` 问题 A）。证明目标不要写展开的 Nat 公式（`natToBits (bitsToNat x + ...)`）；对 `ubinBits`/`ucmpBits` 这种**语义表**（或 `ubinVal/ucmpVal`）下 `rfl`，两边都过。`ubMul` 仍走 Nat 乘，未进双引擎 rfl 验证。
- **参数化 Nat 冻结 / neutral width**：`module m[w: Nat]` 类体里的 `w` 可能是 `Rigid` 冻结值；对它做 `natDecEq` 会卡住并（Reference）在 quote 时 `dangling elaboration-time variable`（issue B）。`toCoreBitsOp` 靠 wrapper-width 不变量避免判宽；S3 的 `hTypeDecEq` 检查也应该只在 concrete width（create[8] 后）上跑。对「∀w」的参数化定理 S3 不做（需要纯构造子，S4）。
- **L13a parser quirk**：`def f(...): Eq (...)` 的类型若跨行、第二行以 `(` 开头会报 `leftover token def`（`docs/hdl-typed-core-design.md` §10）；把长类型的 `Eq (...)` 写一行，或先命名 `Spec` helper。`Verified[spec]`/`Verified.mk[spec]` 必须方括号。
- **没有 funext / 自动证明**：`Spec` 要按 `coreEvalExpr` 的 match 形状写；Boolean 语义的 `if_then_else` 写法对于 symbol `env` 不是 definitionally 相等的（probe-naive 实测 `rfl` 失败）。
- **eVar 未声明名字的漏洞**（probe-ghost 实测）：`lowerValidatedCore "g" [y:dOut] [y := eVar "ghost"]` 返回 `Some`，`coreOutBool g genv "y"` 读 `genv` 的 `true`。即 `eVar` 读到的是隐式外部输入。这会削弱「env-level 的 ∀env 就等于 ∀输入」的论证；建议在 S3-B 顺手加一条校验：`cirReads` 的每个名字必须是声明的 sig（dIn）或某个 def 的 target。修了这条之后，env 里只有输入名会被读。

---

## 2. 契约层设计

### 2.1 推荐编码（probe1，Reference 与 L13a 都过）

```typort
// 追加在 hdl-core-sem.typort（CombCore 之后；名称冲突已 grep 确认无）
def CoreEnv: Type 0 = (t: HType) -> String -> HVal t
def CoreSpec: Type 1 = CombCore -> CoreEnv -> Type 0
def Satisfies(core: CombCore, spec: CoreSpec): Type 0 =
    (env: CoreEnv) -> spec core env

struct Verified[spec: CoreSpec] {
    core: CombCore
    proof: Satisfies core spec
}
```

以下 probe 临时名字（`AgentEnv`/`AgentSpec`/`AgentSatisfies`/`AgentVerified`）落地时建议改名 `CoreEnv`/`CoreSpec`/`Satisfies`/`Verified`，语义不变。

probe1 用真实 `module ProbeMux2 { ... when sel { y := a } otherwise { y := b } }` 经 `lowerTopTree` 的 core，证明：

```typort
def hvalMuxBool[t: HType](c: HVal hBool, a: HVal t, b: HVal t): HVal t =
    match c {
        case vBool(cc) => match cc {
            case true => a
            case false => b
        }
    }

def ProbeMux2Spec(core: CombCore, env: AgentEnv): Type 0 =
    Eq (coreOut[hBits 8] core env "y")
       (Some (hvalMuxBool[hBits 8] (env hBool "sel") (env (hBits 8) "a") (env (hBits 8) "b")))

def probeMux2Satisfies(env: AgentEnv): ProbeMux2Spec probeMux2Core env = rfl

def ProbeMux2Verified: AgentVerified[ProbeMux2Spec] =
    AgentVerified.mk[ProbeMux2Spec] probeMux2Core probeMux2Satisfies
```

要点：
- 证的是 **∀ env**（`probeMux2Satisfies` 的 `env` 是自由变量），不是枚举某个常量；proof term 就是 `rfl`，不依赖输入常量。
- **Spec 必须写成 evaluator 的 match 形状**（`hvalMuxBool` 的 `match c { vBool(cc) => match cc { ... } }` 与 `coreEvalExpr` 的 `eMux` arm 同形）；下游展开 `coreOut`→`coreEvalExpr` 后直接就是同一个项。
  - 反例实测（`target/agent-contract-probe-naive.typort`）：写成 Boolean-first 的 `if_then_else (envBool env "sel") (envBits8 env "a") ...`，`rfl` 报 `can't unify ... coreEvalExpr ... match vBits(..., bits) => bits ... if_then_else ...` —— `match` 的嵌套顺序不一样；再在 `env hBool "sel"` 上分情况也补不回来（non-variable scrutinee 的 match 不重写目标）⇒ 不要在这上面浪费时间，照 evaluator 的 `HVal` 层 helper 写。
- arith8 的 Spec 用语义表 `ubinVal`/`ucmpVal`（probe2）：`Eq (coreOut[hBits 8] core env "y") (Some (ubinVal[8] ubAdd ...))`（`an` 用 `ubAnd`，`lt` 用 `vBool (ucmpVal[8] ucLt ...)`），三个 `Eq` 用 `Tuple3[....,....,....]` 拼，proof 是 `(rfl, rfl, rfl)`。同样双引擎通过。**不要**把 `Y` 写成 `natToBits 8 (bitsToNat a + bitsToNat b)`（L13a rfl 挂，见 issues A）。

### 2.2 输入量化：env 级（推荐先落）

- `Satisfies` 是 `(env: CoreEnv) -> spec core env`。对验证过的 core，`coreEvalExpr` 只在 `eVar` 既非本地 def 时查 `ext`；良构的 core 的这些名字就是 `dIn` 端口（前提：把 §2.5 的「未声明 eVar」校验补上）。因此 `∀env` 与「∀ 各输入端口按声明类型的取值」在这个意义下等价——多出来的 env 槽位永远不会被读。
- 代价/收益：实现极小（4 个声明，无端口 telescope），直接复用现有每篇证明里手写的 `env` 函数（`envMux2`、`envArith` 等的形状）；现存 `mux2_ok(a,b,sel)` 的证明几乎不用重写，只是外面加一个 `env` 参数就是 `Satisfies` 的证明。
- 语义弱点：`spec` 的入参名义上可以问「输出名」的环境值（但 `coreOut` 对输出读的是 def，不用 ext）；也可以问任意 `name`（会把「无关 env 槽位」带进命题）。因为证的是∀env，不造成「只对某些 env 成立」的假契约，只是接口不精确。
- 组合上的好处：`coreInstEnv` 就是一个 `CoreEnv -> CoreEnv` 的函数，直接当 `Satisfies` 的输入；`childVerified.proof (coreInstEnv parent env "u")` 这一句就是复合证明（probe4 已验）。

### 2.3 端口级 HVals（可选 refinement，probe3 已编译通过）

形状（probe3 实际通过 Reference 和 L13a）：

```typort
enum HVals(xs: List[CoreSig]) {
    hvNil -> HVals lnil
    hvCons(s: CoreSig, rest: List[CoreSig], v: HVal s.ty, vs: HVals rest) -> HVals (lcons s rest)
}
def coreInputSigs(sigs: List[CoreSig]): List[CoreSig] =   // filter dIn
    ...
def hvalsLookup[sigs: List[CoreSig], t: HType](xs: HVals sigs, name: String): HVal t = ...
def hvalsToEnv[sigs: List[CoreSig]](xs: HVals sigs): AgentEnv = t => name => hvalsLookup[sigs, t] xs name
def AgentSatisfiesPorts(core: CombCore, spec: AgentSpec): Type 0 =
    (iv: HVals (coreInputSigs core.sigs)) -> spec core (hvalsToEnv iv)
```

- 实测：`probeMux2PSatisfies(iv)` 用 3 层 `hvCons` 解构（sel → b → a）再 `match vsel { vBool bsel => match bsel { true => rfl ... } }`，双引擎通过。
- 优点：量化**正好**覆盖声明的 `dIn` 端口（HList 的索引按 sig 类型携带，不可能出现「env 里多塞一个槽位」）；适合以后做「接口即签名」的契约。
- 代价：`HVals (coreInputSigs core.sigs)` 的索引是**计算出来的 List**；对具体 core 没问题（probe 的 `coreInputSigs probeCore.sigs` 归一化到 `lcons sel (lcons b (lcons a lnil))`），但一旦 core 是变量（泛化定理/组合引理），这个索引是 neutral，`match iv` 会卡住。还多了一套查找/转 env 的 cast 代码。
- **建议**：S3 先发 env-level 那 4 个声明并证 mux2/arith8；HVals 作为 §2.3 的可选第二步，不要阻塞 S3-C。两者并不冲突（`SatisfiesPorts` 可以在 env-level 之上另立一个 `def`）。

### 2.4 宇宙层级 / 高阶依赖（有探针实测）

| 试图 / 检查 | 结果 |
|---|---|
| `def CoreEnv: Type 0 = ...` | 接受 |
| `def CoreSpec: Type 1 = ...` | 接受；写成 `Type 2` 报 `expected Type 2, find Type 1` |
| `AgentSatisfies core spec : Type 0` | 接受（`(c: CombCore) -> (s: AgentSpec) -> AgentSatisfies c s : Type 1` 也接受） |
| `AgentVerified[AgentSpec 的具体值] : Type 0` | **接受**（`u_check_ver0`） |
| `(s: AgentSpec) -> AgentVerified[s] : Type 1` | 接受（这等于「∀ spec」的层级） |
| `Verified` 的 `spec` 参数 | 必须 `[spec: CoreSpec]`；它让 Verified 的实例对固定 spec 是 Type 0。若想全称 `(s: CoreSpec) -> Verified[s]`，那是 Type 1 的命题，S3 不需要。 |

- 无 `Type : Type` 问题：`CoreSpec` 的 codomain 是 `Type 0`，它本身落在 `Type 1`；`Satisfies` 对**固定的** spec 返回 `Type 0`——这是有谓词的 predication，不是 impredicative 量化。
- 没有量化「所有 spec」的需求；S3 的每个契约用具体的 `Mux2Spec`/`Arith8Spec` 实例化。若以后要做「任何满足 P 的 spec」的泛化，才会进 `Type 1` 的量化，仍然只用 `Type 1`（见上表最后一行）。
- 结论：**把 `spec` 当 `Type 1` 的类型参数；不要试图把 `CombCore -> ... -> Type 0` 塞进 `Type 0` 字段**。Typort 的 struct 参数支持这种 `Type 1` 类型（`struct Verified[spec: CoreSpec]` 已通过）。
- 另外：`Verified` 的构造器是 `.mk`；`Verified.mk[spec] core proof` 的方括号必填（probe1 一开始用圆括号报错）。对 struct 的「含类型参数的类型」也要 `Verified[spec]`（不是 `Verified spec`）。

### 2.5 证明 ergonomics / 踩过的坑

1. **把 `rfl` 证明包成有显式 `env` 参数的命名 `def`**，再传给 `Verified.mk`。我们试过直接 `AgentVerified.mk[Spec] core (env => rfl)` 时 elaborator 报 `can't unify for unsolved meta ... (env: AgentEnv) → ?spec ... env vs Eq ...`；改成
   `def probeMux2Satisfies(env: AgentEnv): ProbeMux2Spec probeMux2Core env = rfl`
   （再 `AgentVerified.mk[ProbeMux2Spec] probeMux2Core probeMux2Satisfies`）就过。这是 expected-type 传播的 practical quirk，不涉及语义。
2. **`castHVal` 要两个显式 HType**：`castHVal[sig.ty, t] h v`；写 `castHVal[h]` 报 `expected HType, find Eq[HType](sig.ty, t)`（probe4 初版）。
3. **L13a 长类型的跨行 quirk**（`docs/hdl-typed-core-design.md` §10）：`def Spec(...): Type 0 = Eq (coreOut...)` 的第二行若以 `(` 开头，L13a 报 `leftover token def`。把 `Eq` 全部写一行即可（probe1 改完 L13a Ok）。命名 `ProbeArith8Y/An/Lt` 再 `Tuple3` 也是办法。
4. **match 形状**：见 §2.1 的 `hvalMuxBool`。Boolean 级 `if_then_else` 写法和 evaluator 的 `match` 嵌套不同（`match (match E with vBool c ... ) with vBits ... => bits` vs `match E with ... `），`rfl` 不过；对 `env hBool "sel"` 做 `match` 也救不了。
5. **`Tuple3` 拼 Spec**：直接 `Tuple3 Eq1 Eq2 Eq3` 不行（`Tuple3` 参数在方括号）；写 `Tuple3[ProbeArith8Y core env, ProbeArith8An core env, ProbeArith8Lt core env]`，proof 写 `(rfl, rfl, rfl)`。
6. **`AgentVerified` 投影**：probe4 实测 `def probeVerifiedUse(v: AgentVerified[Spec]) (env) : Spec v.core env = v.proof env` 过（依赖字段可以这样用）。
7. **`Verified` 无 proof irrelevance**：不能要求两个 `Verified` 相等（无 proof irrelevance/无 proof erasure）；证明项不会自动擦掉，也不要对它做 `Eq`。

---

## 3. 层次实例核心设计

### 3.1 数据模型（含声明顺序的硬约束）

```typort
// 放在 hdl-core.typort 的 CoreBox 之后（CoreBox 已有：{ ty: HType; expr: TExpr ty }）
struct CoreConn {
    port: String        // 子模块的输入端口名（子 CoreSig.name）
    value: CoreBox      // 父环境里的 TExpr；其 ty 必须 == 子端口 ty
}

struct CombCore {
    name: String
    sigs: List[CoreSig]
    defs: List[CoreDef]
    // (实例名, 子 core 值快照, 输入连接表)
    insts: List[Tuple3[String, CombCore, List[CoreConn]]]
}

// TExpr 新增一个构造子（hdl-core.typort TExpr enum 末尾）
eInstOut[t: HType](inst: String, port: String) -> TExpr t
```

- `insts` 的元组约定：`._1` 实例名（父内唯一）、`._2` 子 core 的**按值快照**、`._3` 仅列子 `dIn` 的连接（按 port 名）。子 `dOut` 不需要连接条目（用 `eInstOut` 取）。
- **为什么是 tuple 而不是 `CoreInst` struct**：Typort 不接受互递归（§1.4）且前置声明顺序严格；`CombCore` 引用 `CoreInst`、`CoreInst` 又引用 `CombCore` 会报 `error name not in scope`。自递归 `List[Tuple3[String, CombCore, List[CoreConn]]]` 已 probe-hcore 验过（`HCore` 同形接受，值能构造）。代价是字段读的是 `._1`/`._2`/`._3`；加注释/封装 `def coreInstName` 等 helper 缓解。
- **必须先做的移动**：`CoreDef` 与 `CombCore` 从 `hdl-core-sem.typort` 上移到 `hdl-core.typort`（`CoreBox` 之后，**`CoreSig` 之后**，`CoreBind/CoreFrame/CoreCtl` 之前）。因为 `CoreCtl.insts`（在 `hdl-core.typort` 的 `CoreCtl`）要引用 `CombCore`，而 `hdl-core-sem` 加载在各 HDL 文件末尾（docs §13.1）。移动后 `hdl-core-sem` 只留 `lowerValidatedCore`、`coreEvalExpr` 等算法。这是纯搬运，不改语义。
- **`CoreCtl` 新字段**：`insts: List[Tuple3[String, CombCore, List[CoreConn]]]`（放最后）。`CoreCtl.mk` 当前有 **11 处**调用（hdl-core.typort：816,1686,1717,1729,1737,1772,1787,1797,1807,1816,1817 —— 行号是写作时快照，改了 shift 后会漂），全部补尾参；`emptyCoreCtl` 里给 `lnil`。`coreUnsupported` 也要保留 `c.insts`。
- **`CombCore.mk` 调用点**：`hdl-core-sem.typort` 的 `lowerValidatedCore` 里一处；`examples/hdl_typed_core.typort` 里手搭 `fullAdder1Core` 的一处（`CombCore.mk(...)` 补 `lnil` 第四参）。后者属于 examples，但为了 S3-B 能编过必须一起改（lead 负责）。

### 3.2 builder 钩子与记录（S3-C）

**新增的两个（建议）函数**（放 hdl-core.typort，`CoreCtl` 附近）：

```typort
// 子模块 create 结束、父树恢复之后调用；_res 是子模块自己的 ModuleTree 快照
def mkInstanceIfParentCore(instName: String, moduleName: String, t: ModuleTree): Unit =
    let d = change_mutable("ModuleTree", x => addInstanceIfParent(x.data, instName, moduleName));
    let _ = coreRecordInstance instName t;
    unit
```

- `coreRecordInstance`：`updateCoreCtl(c => ...)` 的模式（必须经由带参 `updateCoreCtl`，不能写零参 `def` 直接 `get_global`：§14.3 的「零参 def 读全局被求值缓存」坑）；在 lambda **外**算好 `newc`（§14.3 的「lambda 里捕获函数值 → Reference dangling」坑）。逻辑：
  1. `match lowerTopTree t` → `None` ⇒ `coreUnsupported`（子 core 不可证 ⇒ 父也不可证）；
  2. 实例名已在 `c.insts` 里 → `coreUnsupported`（同名重复）；
  3. 否则 `insts` 追加 `Tuple3.mk instName childCore lnil`（`childCore` 取 `lowerTopTree` 的 `Some` 值）。
  4. top-level 的 create（没有父树）`updateCoreCtl` 读到空树时 len 为 nil，`setHeadModuleCore` 对 nil 是 no-op，无害；也可以先判是否 parent。
- **macro 改动**（`hdl-macros.typort`）：只改 `module` 的两个 typort arm（无 cd arm 在 `857` 附近 `let _ = mkInstanceIfParent(bn.name, stringify $name)` → `let _ = mkInstanceIfParentCore(bn.name, stringify $name, _res)`；带 `[cd]` arm 同理）。**不要**改 blackbox 的 `mkInstanceIfParent` 调用，也不要改 `instanceWithPorts` 的路径（它们保持不可证）。Verilog-compat arm 也不改。
- **记录连接**：在 `coreRecordStmt` 的 `match e` 里，`assign(lhs, rhs)` 先判 `lhs`：
  - `subSignal(inst, port)`：这是「父驱动子输入」。要求 `c.frames == lnil`（**when 里的连接 → `coreUnsupported`**，第一切片不做条件连接）；`coreInstFind c.insts inst`；`coreFindSig child.sigs port` 存在且 `dir == dIn`；`toCore[sig.ty] rhs` 为 `Some x`（沿用现成宽度检查）；把 `CoreConn.mk(port, corePack[sig.ty] x)` 加进该实例的 conns（同 port 已有连接 ⇒ unsupported，而不是 last-wins）。
  - 其他 `lhs`：原有逻辑不动。
  - `regAssign*` / 非 assign：照旧 `_ => coreUnsupported`。
- **读子输出（最小切片，直接 RHS）**：`coreRecordStmt` 的 assignment 分支里 `toCore[sig.ty] rhs` 返回 `None` 时，再检查 `rhs` 是否为 `subSignal(inst, port)`：
  - `coreInstFind c.insts inst` → 子 `coreFindSig` `port` 必须 `dir == dOut`；
  - `hTypeDecEq childSig.ty sig.ty` 必须 `yes`（关闭输出时的期望类型对齐）；
  - 成功则 `coreBindSet c.cur name sig.ty (eInstOut[childSig.ty] inst port)`（`eInstOut` 的 index 在 hTypeDecEq yes 后 cast 过去）。
  - 这条只在 assignment 层面兜底，**不动** `toCore` 系列；所以第一切片里 `u.y + 1` 之类走 `toCoreBitsOp` 的表达式仍是 `None` → unsupported（详见 S3-D）。
- **为何要把「`instance` 计数」当安全网**：`instance` 节点（`addInstanceIfParent` → `addExprToModuleHelper`）不进 `coreRecordStmt`；用旧 `mkInstanceIfParent` 的 blackbox/compat 或 `instanceWithPorts` 也只留下 `Expr` 里的 `instance` 而不会加 `CoreCtl.insts`。在 `lowerCombCore` 可加：`md.expr` 里 `instance(_,_)` 的个数 == `md.core.insts` 的长度，否则 `None`（否则「实例没 hook 上 + 没被读」会像今天一样漏成 Some）。这条同时防 blackbox / 兼容路径意外落进可证子集。实现：对 `Vec[Expr]` 线性 fold 计 `instance`；别忘 `md.expr_num`。
- **when 里读子输出**可以（`c.frames` 非空不拦 `toCore` 兜底）；只是 `when` 里做**连接**不支持。

### 3.3 lowering 校验（新增）

在 `lowerValidatedCore`（签名加 `insts`，`lowerCombCore` 传 `md.core.insts`）现有四条之后加：

1. **`coreInstsWellFormed(core)` / 连接完整性**：
   - 每个实例的内核（`._2`）是 `lowerTopTree` 来的 Some（= 已经过校验；若测试手搭 core 就也调一遍 `lowerValidatedCore` 的递归；对来自 builder 的可直接信）。
   - 实例名在 `insts` 内唯一；
   - 对每个子 `dIn` 端口，**恰好一条** `CoreConn`；每个 conn 的 `port` 必须是子的 `dIn`；`conn.value.ty` 与子端口 `ty` 的 `hTypeDecEq` 为 `yes`（用匹配：`case yes(h) => ...`）；
   - 每个 conn 的表达式**不含 `eInstOut`**（第一切片：不允许把子输出接到另一个子输入；若允许则 `coreHasInstOut` walker 需要另写）；
   - 不要求子 `dOut` 都被连接/使用（未用输出允许）。
2. **`coreInstRefsOK`**：对 `defs` 里每个 `TExpr` 递归（普通 `match` 就能结构递归，无需 trusted）：遇到 `eInstOut(inst, port)` 时 `coreInstFind` → 子 `coreFindSig` 的 `port` 存在且 `dir == dOut`，`hTypeDecEq sig.ty t` 必须 `yes`（t 是遍历函数的 index 参数）；其余构造子递归。否则 `None`。
   - 第一切片在 `coreRecordStmt` 已对直接 `subSignal` 做过 `hTypeDecEq` 检查，但加这个遍历是防御性的（也能支撑 S3-D 的算子上下文）。
3. **`coreAcyclicInst`（把实例也算进无环）**：现有 `coreAcyclic` 只见 `cirReads` 的名字，`eInstOut` 若只返回空/名字，会**漏掉** `u.a := y; y := u.y` 这样的环。第一切片用保守超近似：
   - `coreInstReads(core, inst)` = 所有该 inst 的 `conn.value.expr` 的 `cirReads` 的并（连接 expr 不含 eInstOut，已禁）；
   - 对 def `d`，`pending = cirReads(d.rhs) ∪⋃_{eInstOut(inst,..) in d.rhs} coreInstReads(core, inst)`；
   - 用现有 `coreReaches(defs, pending, d.target, fuel)` 判；fuel 仍 `succ (coreDefCount defs)` 即可（算的是本地 def 名字图）。
   - 语义：**把「子任一输出可能依赖子的所有输入」**当依赖（保守：不知道实际读了哪些输入，就用全部）。合法电路若因「实际没用到的 input」被误判环，属于可接受的假阴性（返回 None 而不是错证）。
4. （建议同轮）**`coreRefsDeclared`**：`cirReads(d.rhs)` 里每个名字必须是声明的 `CoreSig` 或某个 `def` target（`probe-ghost` 证明今天缺这条）。补后 `eVar` 只剩输入/本地定义两类，§2.2 的 ∀env≡∀输入 才真的有保证。

### 3.4 denotation：如何 eval 子实例

在 `hdl-core-sem.typort`（现在 `CombCore` 已上移到 core 文件）：

```typort
def coreInstFind(insts: List[Tuple3[String, CombCore, List[CoreConn]]], name: String)
    : Option[Tuple3[String, CombCore, List[CoreConn]]] = ... // 结构递归

def coreConnFind(conns: List[CoreConn], port: String): Option[CoreConn] = ... // 结构递归

// 父 env → 子在「只含输入连接」语义下应拿到的 ext 环境
def coreInstEnv(parent: CombCore, env: CoreEnv, ci: Tuple3[String, CombCore, List[CoreConn]]): CoreEnv =
    t => name => match coreFindSig(ci._2.sigs, name) {
        case None => env t name
        case Some(sig) => match sig.dir {
            case dIn => match coreConnFind(ci._3, name) {
                case None => zeroVal t
                case Some(conn) => match hTypeDecEq sig.ty t {
                    case yes(h) => castHVal[sig.ty, t] h
                        (match coreBoxAt[sig.ty] conn.value {
                            case Some(e) => coreEvalExpr parent e env
                            case None => zeroVal sig.ty
                        })
                    case no(_) => zeroVal t
                }
            }
            case _ => env t name
        }
    }

// 用户证组合时也可用：按名字找 ci，再 coreInstEnv
def coreInstEnvByName(parent: CombCore, env: CoreEnv, inst: String): CoreEnv = ...

def coreInstOut[t: HType](parent: CombCore, env: CoreEnv, inst: String, port: String): HVal t =
    match coreInstFind parent.insts inst {
        case None => zeroVal t
        case Some(ci) => match coreOut[t] ci._2 (coreInstEnv parent env ci) port {
            case Some(v) => v
            case None => zeroVal t
        }
    }
```

`coreEvalExpr` 加一条：

```typort
case eInstOut(inst, port) => coreInstOut[t] core ext inst port
```

- 这个 arm 让 `coreOut` 对父输出定义式地展开成「子 `coreOut` 在 `coreInstEnv` 下的值」。类型正确性来自 `hTypeDecEq`/`castHVal`（`probe4` 的 `instEnv` 就是同一段代码，双引擎已过）。
- `zeroVal` 兜底（`None`）只会出现在**校验失败**的 core 上：`coreInstsWellFormed`/`coreInstRefsOK` 已经把这种 core 拒掉。不会对 Some 的合法 core 静默返回 0。
- `coreEvalExpr` 仍是 `//#[trusted]`（沿 `defs` 递归）；新增 `coreInstOut`/`coreInstEnv` 自身没有直接自调用（不新增 trusted/allowlist 项）。**若**把延展写成沿 core/defs 递归的新 def（e.g. 展开实例的 walker），就要 `//#[trusted]` 并在 `src/L13_namespace/elaboration.rs` 的 `TERMINATION_ALLOWLIST` 加名字与理由（同 `coreEvalExpr` 的 145 行）。
- `cirEval` 的 eInstOut 处理：`cirEval` 只有 `env`，没有 core/实例表（全仓无调用者，grep 确认）。**不要**给 eInstOut 静默返回 0；建议给 `cirEval` 增加第三参数（`instOut` resolver），或直接删掉/降为内部 helper。若以最小改动为原则，加 arm 并写清「只对无实例的表达式有效；带实例的记法是 `coreEvalExpr`」即可，但不要把它当权威语义。
- 其它必须同步的 TExpr 消费者（`case eResize` 那一组；搜 `case eMux`/`case eResize` 可全找到）：`cirEval`、`cirVL`（打印 `inst + "." + port`，对齐旧 Verilog 对 `subSignal` 的文本形状）、`cirCondVL`（默认走 cirVL，无需 arm）、`cirKey`（如 `"IO(" + inst + "," + port + ")"` 防撞）、`cirReads`（返回一个合成名或 `inst.port`；对 `coreReaches` 要换用 `coreAcyclicInst`）。**加 TExpr 构造子后所有非穷尽 match 会报错**，编译器会指出漏的。`cirReads` 还被 `hdl-check`/`hdl-check-graph` 的 read-set 用（`coreBoxReads` → `cirReads`）：eInstOut 的名字不能跟已有信号冲突，用 `inst + "." + port` 正好（Typort 标识符里不能有 `.`）。HDL002 等只把它当名字，没有真实 signal 表项，应无妨；跑既有 gate 验证。

**组合证明怎么用**（probe4 的 `probeInstStep/probeInstConcl` 就是这件事的 micro 版）：

```typort
// 顶层实例化 mux2，u.a/u.b/u.sel 分别接 a/b/sel，y := u.y
def hierTopSpec(core: CombCore, env: CoreEnv): Type 0 =
    Eq (coreOut[hBits 8] core env "y")
       (Some (hvalMuxBool[hBits 8] (env hBool "sel") (env (hBits 8) "a") (env (hBits 8) "b")))

def hierTopSatisfies(env: CoreEnv): hierTopSpec hierTopCore env =
    mux2Verified.proof (coreInstEnv hierTopCore env <the u ci>)
```

展开链：`coreOut hierTopCore env "y"` → `coreEvalExpr` 的 `eInstOut` → `coreInstOut` → `coreOut child (coreInstEnv …) "y"`；`mux2Verified.proof` 的类型恰是 `mux2Spec child (coreInstEnv …)` → 归一化到同一个 `Eq`。于是**不用重证子模块**，只是把子合同在派生 env 上应用。对自己写的 spec（`hierTopSpec`）还可以直接 `rfl`（definitional）——两种证法都可以，验收建议用前者以便展示「复合」。

两 child 的复合（可选验收集）：顶层 `when swap { y := u.y } otherwise { y := v.y }` → 父 core 的 def 是 `eMux(swap, eInstOut u y, eInstOut v y)`；证明对两个子各用一次 `mux2Verified.proof (coreInstEnv … "u" / "v")`。这条会顺带验证 eInstOut 出现在 `eMux` 子表达式里（`coreInstRefsOK` 的 walker）。

### 3.5 与现有机制的兼容性

| 机制 | 影响 / 处理 |
|---|---|
| 无实例的既有模块 | 只多一个 `insts` 字段（`lnil`）与一个 enum 构造子；所有既有 `coreOut`/`Satisfies` 证明不变（加字段后 `CombCore.mk` 两处补 `lnil`）。 |
| 参数化 module（`myAdder[w]`） | `create[8]` 时 `_res` 里的 core 是**该次 create 的宽度实例**；用 `_res` 快照，**不查 `ModuleRegistry`**（那里 first-wins by name，`myAdder[8]` 与 `myAdder[16]` 会撞名，`docs` §15 有记录）。所以每个实例各自孩子 core，无冲突；但 `∀w` 定理、neutral width 的 `hTypeDecEq` 仍不做（§1.5）。 |
| blackbox | 不动 `mkInstanceIfParent` 调用；blackbox 构造 `_res` `lowerTopTree` 本就 None（输出无 def），父也变成 unsupported。为防「blackbox 实例没 hook 也没被读」漏进 Some，§3.3 的 instance 计数安全网把它挡了。 |
| `instanceWithPorts` / `mkInstancePorts` | `createSignalExpr("", instanceWithPorts(...))` → `coreRecordStmt` `_ => coreUnsupported`（现状），不进入可证核。 |
| Verilog-compat arm | 不挂钩子、不支持；`instance` 计数安全网兜底。 |
| `when`/`switch` | 读子输出在 when 里 OK；**when 里的连接**第一切片 unsupported；`switch` 是 `eEq` + eMux，读输出同理。 |
| `for` 展开出的实例 | `loopName` 给的名字应去重；hook 按 `bn.name` 记录；若名字冲突→unsupported。应加一个 for 测试（可选）。 |
| `ModuleDef.expr` / 旧 Verilog codegen | **完全不动**；`md.core` 新增信息仅用于 typed-core。旧 codegen 仍按 `instance`/`subSignal` 出 Verilog。旧 `hdl-check` 对 `tcore` 里 `eInstOut` 不知道（cirReads 的名字含点，不碰已有 signal 表）。需跑既有 examples gate。 |
| `ModuleRegistry` | 不用；它只按 name first-wins。 |
| `ModuleDef` 形状 | 不变（`core: CoreCtl` 的 `CoreCtl` 多了字段而已）；`ModuleDef.mk` 调用点无需改。 |
| `lowerTopTree` 的 `Option` | 实例缺连接/子 core 无/有环 → `None`；不要拿 `None` 的 core 证东西。 |

---

## 4. 分步实施路线（建议 commit 切片）

### S3-A 契约层（最小、可独立提交）

**文件**：`src/prelude/hdl/hdl-core-sem.typort`（`CombCore` 之后追加 `CoreEnv/CoreSpec/Satisfies/Verified`）；新增 `examples/hdl_contract_proof.typort`；新增 `tests/hdl_contract_proof_tests.rs`（照 `tests/hdl_typed_core_tests.rs` 的 CapturingClient/Backend 模板：L13a `run_with_full_prelude` Ok + 两 engine 无 error）。

**测试例**：从 `target/agent-contract-probe1.typort`（mux2）与 probe2（arith8）搬到例子：需要模块 `mux2`/`arith8` 的定义（或复用 `examples/hdl_module_proof.typort` 的模块，但该文件已有许多定义，新增文件更干净）。
- `mux2Satisfies(env: CoreEnv): Mux2Spec mux2Core env = rfl`；
- `mux2Verified : Verified[Mux2Spec] = Verified.mk[Mux2Spec] mux2Core mux2Satisfies`；
- arith8 同（`Tuple3` 三个 `Eq`，`(rfl, rfl, rfl)`）。
- 断言：两 engine 无 error；L13a 输出仍是 `Ok`（测试可断言输出含 `probe1 ok` 之类 println，或直接判断 Ok）。

**验收**：`cargo test --test hdl_contract_proof_tests`；再跑现有 `cargo test --test hdl_typed_core_tests` 不回归。**不碰 builder，也不需要 `eInstOut`**。

### S3-B 层次 core 数据 / denotation（手工 core 测试，不碰 builder）

**文件**：`src/prelude/hdl/hdl-core.typort`、`src/prelude/hdl/hdl-core-sem.typort`、`examples/hdl_typed_core.typort`（`CombCore.mk` 补 `lnil`）、新例子+测试（`examples/hdl_hierarchy_core.typort` 或内联文本）。
**改动顺序（机械）**：
1. `CoreDef`/`CombCore` 从 `hdl-core-sem.typort` 上移到 `hdl-core.typort`（`CoreSig` 之后，`CoreBind` 之前），加 `insts` 字段；`CoreConn`、`eInstOut` 定义。
2. 更新 `lowerValidatedCore`/`lowerCombCore` 签名（传 `insts`）、`CombCore.mk` 调用点（sem 1 处 + `examples/hdl_typed_core.typort` 1 处）。
3. TExpr 的 4 个消费者必须加 arm：`cirEval`、`cirVL`、`cirKey`、`cirReads`（`cirCondVL` 有 `_ => cirVL e` 默认分支，无需）；再在 `hdl-core-sem` 的 `coreEvalExpr` 里加 eInstOut arm。建议 `cirEval` 加第三参数或者删（当前无 caller），千万别 `zeroVal` 静默。
4. `coreInstFind/coreConnFind/coreInstEnv/coreInstOut` + `coreEvalExpr` arm；`coreInstsWellFormed` / `coreInstRefsOK` / `coreAcyclicInst`（§3.3）。
5. 建议顺带 `coreRefsDeclared` 校验。

**测试例（不经过 builder）**：用 `lowerTopTree mux2.create.tree` 取 `mux2Core`，手写 `CombCore.mk("top", sigs, defs, insts)`：`defs = [y ↦ eInstOut[hBits 8] "u" "y"]`；`insts = [("u", mux2Core, [a↦eVar a, b↦eVar b, sel↦eVar sel])]`；证 `Satisfies`（用 `mux2Verified.proof (coreInstEnv … "u")` 或直接 `rfl`）；再写反例：缺一个 input 连接 ⇒ `lowerValidatedCore` None；连接类型不符 ⇒ None；`u.a := y; y := u.y` 环 ⇒ None；`eInstOut` 指 non-dout ⇒ None。均为 `Eq (builtIsSome …) false = rfl` 这类定义式断言。
**验收**：`cargo test --test hdl_contract_proof_tests`（可把新测并入）+ `hdl_typed_core_tests` 不回归；两 engine 无 error。

### S3-C builder 端到端（层次实例真的进 core）

**文件**：`src/prelude/hdl/hdl-core.typort`（`CoreCtl.insts` + 11 处 mk + `coreRecordStmt` + helpers）、`src/prelude/hdl/hdl-macros.typort`（两个 module arm 的 `_res`）、`src/prelude/hdl/hdl-core-sem.typort`（若 lowered 校验 / 计数在这里）、新 `examples/hdl_hierarchy_proof.typort` + `tests/hdl_hierarchy_tests.rs`。
**步骤**：
1. `CoreCtl` 加 `insts`（11 处 `CoreCtl.mk` 补 `c.insts`；`emptyCoreCtl` → `lnil`；`coreUnsupported` 保留）。
2. `mkInstanceIfParentCore` + `coreRecordInstance`；module macro 两个 typort arm 传 `_res`；**blackbox/compat 不动**。
3. `coreRecordStmt`：`assign(subSignal(inst,port), rhs)` 记录 `CoreConn`（frames 必须空）；`toCore` 失败时对 `rhs=subSignal` 查 `hTypeDecEq` 后造 `eInstOut`。
4. `lowerCombCore` 加 instance 计数安全网 / 校验。
5. 例子：

```typort
module hierTop {
    input a = UInt[8]
    input b = UInt[8]
    input sel = Bool
    output y = UInt[8]
    let u = mux2.create
    u.a := a
    u.b := b
    u.sel := sel
    y := u.y
}
def hierTopBuilt: Option[CombCore] = lowerTopTree(hierTop.create.tree)
def hierTop_lowers: Eq (builtIsSome hierTopBuilt) true = rfl
def hierTopSatisfies(env: CoreEnv): hierTopSpec hierTopCore env =
    mux2Verified.proof (coreInstEnv hierTopCore env "u")   // 需要按 §3.4 暴露：coreInstEnv 的参数取 ci 或导出ByName
```
（`coreInstEnv` 若按 ci 参数暴露，就在证明里先 `match coreInstFind hierTopCore.insts "u" { ... }`；为 ergonomics 建议再提供 `coreInstEnvByName`。`coreInstOut` 里用 `ci` 版本。）
6. 负例：`u.a` 没连 → `builtIsSome = false`（`rfl`）；重复连接 → false；连接类型错（`u.a := Bool`）→ false；`u.a := y` + `y := u.y` → false；`y := u.y + 1` 在 S3-C 仍 false（到 S3-D 才支持）。
7. 2-child 验收（可选必须）：`when swap { y := u.y } otherwise { y := v.y }`。

**验收**：`cargo test --test hdl_hierarchy_tests`；两 engine 无 error；原有 `hdl_typed_core_tests`、`hdl_shift_proof_tests` 等不变；**不要**跑 `l13_twin_examples_gate`（lead 统一跑）。

### S3-D（可选，把实例输出放进 typed 算子）

- `toCoreBitsOp` / `toCoreSIntOp` / `toCoreBool` 加 `case subSignal(inst, port) => Some (eInstOut inst port)`（按 wrapper 宽度，同 §17.5 的 wrapper-width 不变量）。这会造出未经即时宽度核对 `eInstOut` → 必须启用 `coreInstRefsOK` 的类型遍历（§3.3 第 2 条），否则 `u.y + 1` 的宽度错了也能走通。
- 测试：`y := u.y + 1`、`y := (u.y & u.y)`、`lt := u.y < u.x` 等。
- 这一步会改 `toCore*` 的三个函数（它们被 50 处 caller 经 `tcore...` 调用），保持「失败回 legacy」的行为：`subSignal` 的 case 只返回 `Some`，不影响其它 Expr。
- 不做也不影响 S3-A/B/C 的验收。

---

## 5. 残余限制 / 风险（诚实清单）

1. **`Verified` 无 proof irrelevance / 证明擦除**：不能把 `Verified` 当可计算值或比较两个 proof；大 proof 会在 normalization 里被展开（`rfl` 短但 `Satisfies` 的 λ 项会带 `env` 参数和展开的 `coreOut`；proof 大时耗时可观）。建议 `Verified` 只做「归档+投影」，不要进 `CombCore`/硬件数据；S3 不做 `Verified` 的 `Eq`。
2. **终止性靠信任**：`coreEvalExpr` 已 `//#[trusted]` + Reference allowlist。S3 的 `eInstOut` 使 `coreEvalExpr` 的递归图经 `coreInstOut → coreOut → coreEvalExpr` 返回自身（跨 def 的自递归，L13a 的 size-change 只查单个 def 自调用，看不到）；对 `coreEvalExpr` 的 `//#[trusted]` 已经覆盖，**正确性依赖 `coreAcyclicInst` 把实例环拒掉**。如果 `coreAcyclicInst` 保守超近似漏了（例如误以为 `eInstOut` 没依赖），`coreEvalExpr` 可能不终止——所以 §3.3 的 acyclicity 一定要写测试。
3. **`coreAcyclicInst` 是保守超近似**（任何 eInstOut 都依赖该实例全部输入），可能拒绝本来无环的电路（false negative 返回 None）；这是 soundness 优先的取舍，不是错误。
4. **两引擎 Nat 归一化差异**（issue A）：Spec 写表（`ubinVal/ucmpVal`）、别写展开 `Nat` 公式。`ubMul` 的 `natToBits` 仍只在 Reference 通过，不能作为双引擎 `rfl` 契约。`ucmp` 的 `nat_lt` 表形式双引擎过，但直接 `nat_lt (...)` 在 L13a 没验。
5. **neutral width / 参数化 Nat 冻结**（issue B）：S3 不证 `∀w`；`create[8]` 具体实例可试（应在测试里 include `myAdder[8]`/`[16]` 各一个，确认没有名字冲突/不 dangling）；`hTypeDecEq` 对 neutral 会卡住 → 保持 only concrete widths；`eConcat` 的 `l+r` vs `r+1` 不定义性统一（§19.4）。
6. **`UInt` vs `Bits` 的 kind 缺口**（§15.2/§16.1/§17）：UInt 声明在 core 仍是 raw `hBits w`（UInt 算子语义也在 hBits 上）。所以 `Mux2Spec`/`Arith8Spec` 用 `hBits` 不用 `hUInt`；不要写 `hUInt 8` 的 `coreOut`（会 None→默认然后误导）。
7. **`eVar` 未声明名的现有校验缺口**（probe-ghost）：`lowerValidatedCore` 今天接受 `eVar "ghost"` 并从 `env` 读它。这个不修，「env 级 Satisfaction ≡ 对输入量化」不严格；建议随 S3-B 加 `coreRefsDeclared`。这是现有缺口，不是 S3 新引入。
8. **`instance` 漏网**：今天「有实例但没读/没连」的模块可以 `lowerTopTree = Some`（probe5 AT0/AT2）；S3-C 的 hook+计数安全网会收紧成 None。可能让一些曾「无实例语义」的示例变成不可证（无既有证明依赖它；跑 gate 时会看到）。这是有意的语义收紧（不再把没建模的实例当空气）。
9. **`cirEval`/`cirReads` 等消费面**：新增 TExpr 构造子强制所有 match 补 arm（编译器会报 non-exhaustive）。`cirEval` 没有实例上下文：不能随便 `zeroVal`；建议删/加参数。`cirReads` 给 `hdl-check` 的 read-set 会多出 `u.y` 型合成名（不是已声明 signal）；需跑既有 gate 确认 warning 不回退。
10. **不能做 funext**：`Satisfies` 的证明是 λ `env` + 归一化；不能把两个不同形态的 spec 说成「等价」除非证 `Eq`（没有函外延）；对「把 `if_then_else` 形式的 spec 改写成 `hvalMuxBool` 形式」这种桥接，S3 不保证。
11. **验证范围**：仅 `Reference` （`target/debug/typort.exe check`）与 `L13a` full-prelude（`l13a check ... --full-prelude`）两引擎跑过；未跑 `l13_twin_examples_gate`（lead 统一跑，任务要求）。`typort check` 的退出码不 gate（有 error 也 0），所以判通过必须 scan 输出 `error:` 文本；本文证据用 `l13a` 的 `Ok` 与 Reference 无 `error:` 行为准。
12. **没做**：参数化核心生成器（∀w 的 `CombCore` 族）、`Satisfies` 的 `∀w` 归纳、`Verified` 的通用组合定理（只给了直接 `coreInstEnv` 应用）、时序；这些属于 S4/S5。
13. **`instance` 计数安全网的实现**依赖 `md.expr` 的 `instance` 节点是否因并行 shift 改动移位；以 `instance` 构造函数名为准。若不想加这个网，至少要把 blackbox/compat 路径显式 `coreUnsupported`，否则会有「实例被忽略」的 Some。

---

## 6. 验证记录（本轮 target 探针）

所有探针都在 `target/agent-contract-*.typort`（`target` 被 git 忽略）。

### 6.1 绿色（Reference 与 L13a 均过）

| 文件 | 内容 | Reference | L13a full-prelude |
|---|---|---|---|
| `agent-contract-probe1.typort` | env-level `Satisfies` + `Verified`，真实 UInt[8] `mux2`（`when`→eMux），`rfl` 全称证明 | 无 error；`Eq[Boolean]::refl(Boolean::true)` + `probe1 ok` | `Ok`；`probe1 ok` |
| `agent-contract-probe2.typort` | env-level `arith8`（`Tuple3` 三个 `Eq`；`ubinVal/ucmpVal`）`(rfl,rfl,rfl)` | 无 error；`probe2 ok` | `Ok`；`probe2 ok` |
| `agent-contract-probe3.typort` | `HVals` 索引异构输入列表 + `AgentSatisfiesPorts`（`hvalsToEnv`），mux2 按 `hvCons` 嵌套分情况 | 无 error；`probe3 ok` | `Ok`；`probe3 ok` |
| `agent-contract-probe4.typort` | `CoreConn`/`CoreInst` + `instEnv` + `probeInstStep`（在派生 env 上直接用子 `Verified.proof`）+ `v.proof` 投影 | 无 error；`probe4 ok` | `Ok`；`probe4 ok` |
| `agent-contract-probe5.typort` | 当前实例 lowering 行为（AT0/1/2） | `true/false/true` | `Ok`（有 legacy warnings） |
| `agent-contract-probe-hcore.typort` | 自递归 `HCore` + `Tuple3` insts 字段接受、结构递归 helper | 通过，输出 `u` 列表 | `Ok` |
| `agent-contract-probe3a.typort` | `HVals` 定义与一次构造的 mini 例 | 通过 | 同型（未单独跑） |
| `agent-contract-probe0.typort` | 四个 carrier 声明的载体形状 | 通过（`probe0 ok`） | 同型（未单独跑） |

### 6.2 预期失败/负向证据（为了记录坑，**不要**当回归去当绿）

| 文件 | 现象 | 说明 |
|---|---|---|
| `agent-contract-probe-naive.typort` | Reference 报 `can't unify … coreOutBits8 … if_then_else(envBool …)`（即使对 sel 分情况也不行） | Boolean-level `Spec` 与 evaluator 的 match 形状不同；证明要用 `hvalMuxBool` 形状 |
| `agent-contract-probe-universe.typort` | 故意保留 2 个 `Type N` 层级错误（`Type 1 = AgentEnv`、`Type 2 = AgentSpec`） | 其余行通过：`AgentVerified[trivial] : Type 0`、`(s: AgentSpec) -> AgentVerified[s] : Type 1` |
| `agent-contract-probe-rec.typort` | 互递归 struct `MutA/MutB` → `error name not in scope: MutB` | 所以 `CombCore.insts` 用自递归 tuple |
| `agent-contract-probe-ghost.typort` | `lowerValidatedCore` 接受 `eVar "ghost"`；`coreOutBool … "y"` = `true` | 现有 validation 缺口（§3.3 建议补 `coreRefsDeclared`） |

### 6.3 命令

```powershell
# L13a 需要本 feature（本次已 build 出 target/debug/l13a.exe）
cargo build --features l13a --bin l13a
# Reference（typort check 退出码不 gate；请扫描 error: 文本）
target/debug/typort.exe check target/agent-contract-probe1.typort
# L13a full prelude（会打印 Ok；错误是 Err(...)）
target/debug/l13a.exe check target/agent-contract-probe1.typort --full-prelude
# 本轮 1..4 已各跑：Reference 无 error；L13a 均 Ok 并打印 probeN ok
```

参照基准（同轮跑过）：`target/debug/typort.exe check examples/hdl_module_proof.typort` 无 error；`target/debug/l13a.exe check examples/hdl_module_proof.typort --full-prelude` Ok（未跑慢的 twin examples gate）。

---

## 7. 一句话给 lead

**先落 S3-A（4 个声明 + mux2/arith8 的 `Satisfies` 全称 rfl + `Verified` 打包，双引擎已测）；然后 S3-B 把 `CoreDef/CombCore` 搬进 `hdl-core.typort`、加 `CoreConn`/`insts`/`eInstOut` 和 `coreEvalExpr` 的 `coreInstOut` arm + 校验，用手工 core 验；最后 S3-C 改 module macro 的 `_res` 钩子与 `coreRecordStmt`，端到端证 `hierTop`（子 `Verified.proof (coreInstEnv … "u")` 一句话复合）。** 所有关键坑（`[spec]` 方括号、`rfl` 的 `env` 命名 helper、`hvalMuxBool` match 形状、`castHVal` 两显参、非互递归 tuple、`CoreCtl` 顺序）都已在 target 探针里有可复现的证据。
