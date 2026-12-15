//! L10 trait/typeclass 求解器（`Typ` 世界 + 表驱动 Prolog `Synth`）。
//!
//! 2026-11-17 重建：从旧 L10 原样承接求解算法（`Assertion`/`Instance`/
//! `Synth`/`match_typ` 与单向一阶匹配语义），只把 `Val::to_typ` 适配到
//! 新 L09 基线的值表示（`Val` 不裹 Rc、`Val::Sum` 3 字段、名字 span 为
//! `VSpan`）。trait 身份不再进 Val/Tm（不设 `is_trait` 标记），改由
//! `Infer::trait_out_param` 按名字判形——对 trait 层语义等价。

use smol_str::SmolStr;
use rustc_hash::FxHashMap as HashMap;

use crate::list::List;

use super::{Val, Span, empty_span, tmspan};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Typ {
    Any,
    Val(Span<SmolStr>),
    Var(u32),
    Construct(Span<SmolStr>, Vec<Typ>),
    Fn(Box<Typ>, Box<Typ>),
    Trait(Span<SmolStr>),
}
impl Val {
    /// 值 → `Typ`（trait 求解世界）。不可作类型的形态返回 None。
    pub fn to_typ(&self) -> Option<Typ> {
        match self {
            Val::Flex(..) => None,
            Val::Rigid(lvl, sp) if sp.is_empty() => Some(Typ::Var(lvl.0)),
            Val::Rigid(_, _) => None,
            Val::Obj(..) => None,
            Val::Lam(..) => None,
            Val::Pi(..) => None,
            Val::U(x) => Some(Typ::Val(empty_span(SmolStr::new(format!("Type {x}"))))),
            Val::LiteralType => None,
            Val::LiteralIntro(_) => None,
            Val::Decl(..) => None,
            Val::Prim(..) => None,
            // 任一参数不可转换则**静默剔除**（刻意语义，见旧 L10 README §1.3：
            // 实例登记侧拒绝不可转类型；trait_wrap 接收者路径依赖该剔除）。
            Val::Sum(span, params, _) => Some(if params.is_empty() {
                Typ::Val(tmspan(span))
            } else {
                Typ::Construct(
                    tmspan(span),
                    params.iter().flat_map(|x| x.1.to_typ()).collect(),
                )
            }),
            Val::SumCase { .. } => None,
            Val::Match(..) => None,
            // 精化 σ 包裹：调用点（trait_wrap / ImplDecl）已 force 推开，
            // 保守返回 None（不得出类型）而非误判形态。
            Val::VSub(..) => None,
        }
    }
}

/// A type class applied to arguments.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Assertion {
    pub name: String,
    pub arguments: Vec<Typ>,
}

/// A type class instance declaration.
#[derive(Debug, Clone)]
pub struct Instance {
    pub assertion: Assertion,
    pub dependencies: List<Assertion>,
    pub lvl: Span<SmolStr>,
}

/// A node in the "search tree" that stores information about
/// the `instances` available while attempting to solve a `goal`
/// and the `index` of the current instance being tried.
#[derive(Debug, Clone)]
pub struct GeneratorNode {
    goal: Assertion,
    instances: Vec<Instance>,
    index: usize,
}

/// A node in the "search tree" that stores information about
/// which `subgoals` need to be solved for a `goal` to solve.
#[derive(Debug, Clone)]
pub struct ConsumerNode {
    goal: Assertion,
    subgoals: List<Assertion>,
    lvl: Span<SmolStr>,
}

/// A "deferred" node in the "search tree" that represents a
/// `goal` waiting for its `subgoals` to be solved.
///
/// [`Waiter::Root`] represents the top-most `goal` being
/// solved, and as such, entails termination once called.
///
/// See also: [`TableEntry`].
#[derive(Debug, Clone)]
pub enum Waiter {
    Root,
    ConsumerNode(ConsumerNode),
}

/// The value type for the information table used in the
/// resolution algorithm.
///
/// Each `goal`, or more accurately, `subgoal` contains the
/// following information:
///
/// 1. A list of "waiters" that should respond to when a
///    `subgoal` gets solved.
///
/// 2. A list of "answers" or information that may be used
///    for code generation.
#[derive(Debug, Clone)]
pub struct TableEntry {
    waiters: Vec<Waiter>,
    answers: Vec<(Assertion, Span<SmolStr>)>,
}

/// The state of the algorithm.
#[derive(Debug, Clone, Default)]
pub struct Synth {
    /// A stack of [`GeneratorNode`]s.
    ///
    /// A more in-depth explanation can be found in [`Synth::synth`].
    generator_stack: Vec<GeneratorNode>,
    /// A stack of [`ConsumerNode`], [`Assertion`] pairs.
    ///
    /// A more in-depth explanation can be found in [`Synth::synth`].
    resume_stack: Vec<(ConsumerNode, Assertion)>,
    /// The instances available for a type class.
    class_instances: HashMap<String, Vec<Instance>>,
    /// Information about each `subgoal` being solved.
    assertion_table: HashMap<Assertion, TableEntry>,
    /// The "final" answer for the algorithm.
    root_answer: Option<Span<SmolStr>>,
}

fn uncons<T: Clone>(xs: &List<T>) -> Option<(T, List<T>)> {
    xs.head().map(|x| (x.clone(), xs.tail()))
}

impl Synth {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn new_trait(&mut self, name: String) {
        self.class_instances.insert(name, vec![]);
    }

    pub fn impl_trait_for(&mut self, trait_name: String, instance: Instance) {
        self.class_instances
            .entry(trait_name)
            .or_default()
            .push(instance);
    }

    /// 接收者类型是否能匹配某个实例的第一实参（补全候选的轻量过滤）。
    pub fn receiver_match_count(&self, trait_name: &str, recv: &Typ) -> usize {
        let Some(instances) = self.class_instances.get(trait_name) else {
            return 0;
        };
        instances
            .iter()
            .filter(|inst| {
                let Some(pat) = inst.assertion.arguments.first() else {
                    return false;
                };
                let mut subst = Subst::default();
                match_typ(recv, pat, &mut subst)
            })
            .count()
    }

    pub fn clean(&mut self) {
        self.generator_stack.clear();
        self.resume_stack.clear();
        self.assertion_table.clear();
        self.root_answer = None;
    }

    fn try_answer(&mut self, subgoal: &Assertion, answer: &Assertion) -> bool {
        subgoal == answer
    }

    fn try_resolve(&mut self, goal: &Assertion, instance: &Instance) -> Option<(List<Assertion>, Span<SmolStr>)> {
        // 名字必须匹配
        if goal.name != instance.assertion.name {
            return None;
        }

        // 参数数量必须一致
        if goal.arguments.len() != instance.assertion.arguments.len() {
            return None;
        }

        // 一阶匹配：goal 视为已确定，pattern（实例断言）可含实例类型参数
        let mut subst = Subst::default();
        for (g_arg, i_arg) in goal.arguments.iter().zip(&instance.assertion.arguments) {
            if !match_typ(g_arg, i_arg, &mut subst) {
                return None;
            }
        }

        // 应用代换到 dependencies，得到具体 subgoals
        let concrete_deps = instance
            .dependencies
            .map(|dep| apply_subst_to_assertion(dep, &subst));

        Some((concrete_deps, instance.lvl.clone()))
    }

    /// The entry point for the algorithm.
    pub fn synth(&mut self, assertion: Assertion) -> Option<Span<SmolStr>> {
        // Insert the "root" goal to be solved.
        self.new_subgoal(&assertion, &Waiter::Root);

        // Visciously terminate on cycles.
        let mut effort = 0;
        loop {
            effort += 1;
            if effort > 1000 {
                panic!("Too much effort :(");
            }

            // Terminate once we find an answer for the root goal.
            if let Some(root_answer) = &self.root_answer {
                break Some(root_answer.clone());
            }

            // In-depth explanation for `resume_stack`:
            //
            // We know that a `ConsumerNode` represents a `goal` and its `subgoals` that
            // need to be solved. The `resume_stack` is effectively pairs of consumer nodes
            // and potential "solutions" for the first subgoal of said nodes.
            //
            // If the solution works, we call the `consume` function to handle the remaining
            // subgoals for the current `consumer_node`.
            //
            // If the solution fails, we reject the answer and simply move along.
            //
            //
            // In-depth explanation for `generator_stack`:
            //
            // We know that a `GeneratorNode` represents a `goal`, a list of instances to
            // try, and the current instance being tried. The `generator_stack` effectively
            // mirrors a depth-first search for a solution.
            //
            // For the top-most generator node in the stack, we determine if the current
            // instance can be used to "solve" the goal. If it is, we return the subgoals,
            // which is then used to construct the consumer node to be passed to `consume`.
            //
            // If we run out of instances to try, that is, if the index falls to zero, we
            // simply pop the generator node as we're no longer interested in it.
            if let Some((consumer_node, answer)) = self.resume_stack.pop() {
                match uncons(&consumer_node.subgoals) {
                    Some((subgoal, remaining)) => {
                        if self.try_answer(&subgoal, &answer) {
                            self.consume(ConsumerNode {
                                goal: consumer_node.goal,
                                subgoals: remaining,
                                lvl: consumer_node.lvl,
                            });
                        } else {
                            continue;
                        }
                    }
                    None => panic!("Cannot resume with empty subgoals."),
                }
            } else if let Some(generator_node) = self.generator_stack.last_mut() {
                if generator_node.index == 0 {
                    self.generator_stack.pop();
                } else {
                    generator_node.index -= 1;
                    let goal = generator_node.goal.clone();
                    let instance = generator_node.instances[generator_node.index].clone();
                    if let Some((subgoals, lvl)) = self.try_resolve(&goal, &instance) {
                        self.consume(ConsumerNode { goal, subgoals, lvl });
                    }
                }
            } else {
                break None;
            }
        }
    }

    fn new_subgoal(&mut self, subgoal: &Assertion, waiter: &Waiter) {
        // Create a table entry for this subgoal.
        self.assertion_table.insert(
            subgoal.clone(),
            TableEntry {
                waiters: vec![waiter.clone()],
                answers: vec![],
            },
        );
        // Find instances to try for this subgoal.
        //
        // TODO: local instances should work too!
        let instances = self.class_instances.get(&subgoal.name).unwrap().clone();
        // Try instances from the end, counting down to zero.
        let index = instances.len();
        // Finally, push a generator node to the stack.
        self.generator_stack.push(GeneratorNode {
            goal: subgoal.clone(),
            instances,
            index,
        });
    }

    fn consume(&mut self, consumer_node: ConsumerNode) {
        // If there are no more subgoals, we consider the `consumer_node.goal` to be solved,
        // and then proceed to queue its waiters to the `resume_stack`. For example, when
        // solving `Eq Int`, `Eq [Int]` may have been registered as a waiter. Once we're back
        // at the `synth` loop, `Eq [Int]` tries the answer `Eq Int` with its subgoal `Eq Int`
        // and succeeds. Finally, `consume` gets called again for `Eq [Int]` with no more subgoals,
        // and maybe this time its waiter is `root`, so we terminate.
        //
        // If there's at least one subgoal, we consider the `consumer_node.goal` to be unsolved.
        // If a table entry exists for the subgoal, we take the `answers` and push them to the
        // `resume_stack` with the `consumer_node`; similarly, we say that the `consumer_node`
        // is a waiter for this subgoal. This is likely to be the case when we've solved this
        // subgoal in the past, serving as a caching mechanism.
        match uncons(&consumer_node.subgoals) {
            None => {
                self.assertion_table
                    .entry(consumer_node.goal.clone())
                    .and_modify(|TableEntry { waiters, answers }| {
                        let answer = consumer_node.goal;
                        answers.push((answer.clone(), consumer_node.lvl.clone()));
                        for waiter in waiters {
                            match waiter {
                                Waiter::Root => self.root_answer = Some(consumer_node.lvl.clone()),
                                Waiter::ConsumerNode(consumer_node) => self
                                    .resume_stack
                                    .push((consumer_node.clone(), answer.clone())),
                            }
                        }
                    });
            }
            Some((subgoal, _)) => {
                if let Some(TableEntry { waiters, answers }) =
                    self.assertion_table.get_mut(&subgoal)
                {
                    for answer in answers {
                        self.resume_stack
                            .push((consumer_node.clone(), answer.0.clone()));
                    }
                    waiters.push(Waiter::ConsumerNode(consumer_node));
                } else {
                    self.new_subgoal(&subgoal, &Waiter::ConsumerNode(consumer_node));
                }
            }
        }
    }
}

type Subst = HashMap<u32, Typ>; // 类型变量代换：Var(i) ↦ Typ

/// 将代换应用到类型上
fn apply_subst_to_typ(t: &Typ, subst: &Subst) -> Typ {
    match t {
        Typ::Var(i) => subst.get(i).cloned().unwrap_or_else(|| t.clone()),
        Typ::Construct(name, args) => {
            Typ::Construct(
                name.clone(),
                args.iter().map(|a| apply_subst_to_typ(a, subst)).collect(),
            )
        }
        Typ::Fn(a, b) => Typ::Fn(
            Box::new(apply_subst_to_typ(a, subst)),
            Box::new(apply_subst_to_typ(b, subst)),
        ),
        _ => t.clone(), // Val, Any, Trait 等是 ground，不变
    }
}

/// 将代换应用到 Assertion 上
fn apply_subst_to_assertion(assert: &Assertion, subst: &Subst) -> Assertion {
    Assertion {
        name: assert.name.clone(),
        arguments: assert
            .arguments
            .iter()
            .map(|t| apply_subst_to_typ(t, subst))
            .collect(),
    }
}

/// 一阶结构匹配：`goal`（目标，视为已确定）对 `pattern`（实例断言，可含实例
/// 类型参数 `Typ::Var`）。只有 **pattern 侧** 的 `Var` 允许被绑定；目标侧的
/// `Var`（泛型 rigid）不得被实例构造子"吃掉"。
///
/// 旧实现是双向 `subst.insert`（且无 occurs check），会让
/// `impl[T] Say for List[T]` 假匹配泛型目标 `Say[T]`：`Say[Var(0)]` 对
/// `Say[Construct("List", [Var(0)])]` 把目标 rigid 绑成 `List[..]` 而静默选出
/// 错误实例（`f two` 错答 "list"）。L12/L13 的 `val_match` 就是这套单向语义，
/// 此处按 `Typ` 镜像。
fn match_typ(goal: &Typ, pattern: &Typ, subst: &mut Subst) -> bool {
    let goal = apply_subst_to_typ(goal, subst);
    let pattern = apply_subst_to_typ(pattern, subst);

    match (&goal, &pattern) {
        (Typ::Var(i), Typ::Var(j)) if i == j => true,
        // pattern 侧变量：绑定目标值；已绑定则要求与既有绑定结构相等
        (_, Typ::Var(j)) => match subst.get(j) {
            Some(existing) => existing == &goal,
            None => {
                subst.insert(*j, goal);
                true
            }
        },
        // `Any` 是 trait_wrap 给 out_param 填的通配，与任何目标值匹配
        (Typ::Any, _) | (_, Typ::Any) => true,
        // 目标侧的 rigid 不能与实例构造子匹配（假匹配根因）
        (Typ::Var(_), _) => false,
        (Typ::Val(s1), Typ::Val(s2)) => s1 == s2,
        (Typ::Construct(n1, args1), Typ::Construct(n2, args2)) => {
            n1 == n2
                && args1.len() == args2.len()
                && args1
                    .iter()
                    .zip(args2)
                    .all(|(a1, a2)| match_typ(a1, a2, subst))
        }
        (Typ::Fn(a1, b1), Typ::Fn(a2, b2)) => {
            match_typ(a1, a2, subst) && match_typ(b1, b2, subst)
        }
        _ => false,
    }
}
