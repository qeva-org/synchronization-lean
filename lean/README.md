# Checking the synchronization proofs

Use Lean 4.29.1. All dependencies are in the distribution. From this directory run

~~~sh
bash check.sh
~~~

The script compiles every file with warnings treated as errors in a fresh temporary output directory. It prints the axioms of the principal declarations and uses Lean's own kernel replay tool, leanchecker, on the compiled modules. The allowed foundations used here are propositional extensionality, classical choice and quotient soundness. No Mathlib download, native decision procedure or external solver is used. Compilation can take several minutes.

## Read the statements first

1. In [Compiler.lean](Compiler.lean), read Atom, table, Inputs and evaluate. Inputs of a binary term are a pair of independently chosen assignments. Two occurrences of the same syntax receive separate values. The theorem assignmentCompiler relates the resulting constant function to the existence of an accepted source tree. The source assumptions apply to arbitrary covers. The theorems diagonal and nonconstant cover the shared-input promise.
2. In [Rigidity.lean](Rigidity.lean), read Digit, advance, psi, source and the clean-image rigidity result. A missing cell digit encodes poison. The neutral slot comes last in the slot order. [Count.lean](Count.lean) gives explicit two-sided numberings instead of assuming a state count.
3. [Witness.lean](Witness.lean) proves the bit-clock calculation for a split tape. [ClockLink.lean](ClockLink.lean) shows that each tick agrees with the simultaneous cell update. Its firstArrival theorem closes the timing hypothesis. [Upper.lean](Upper.lean) identifies the coupled witness and its actual support. Theorem sourceCosts in ClockLink also handles arbitrary ordered source trees.
4. [Final.lean](Final.lean), theorem Synchronization.Final.counter, quantifies over each natural number $n\ge3$. It states the state count, commutativity, single swap, diagonal properties and both exact costs for one specified algebra. In Costs the existential uses one term for both equalities. The universal ranges over every term whose output is constant for all leaf assignments. example62 gives the closed numerical instance.
5. [Padded.lean](Padded.lean), theorem Synchronization.Padded.allSizes, quantifies over $N\ge62$. It constructs the clones, verifies the number of states, operation restrictions, one joint optimum and both universal bounds. [Growth.lean](Growth.lean) gives integer inequalities with explicit constants, including double exponentiation. The conversion to asymptotic notation is in the paper.
6. [Intersection.lean](Intersection.lean) proves partial_intersection_iff for the semantic transformation, including sink completion, with a nonempty family of components. The source symbol has two ordered arguments. [Decision.lean](Decision.lean) contains the normalization, vector evaluation, reachable-set cutoff and compatible-control height bound. The time estimates, finite input encodings, polynomial size of the reduction, and the cited Veanes hardness theorem are outside this formalization. Historical comparisons are also outside Lean.
7. [Compression.lean](Compression.lean), theorem Synchronization.Compression.dag_bounds, checks Section 7 in a straight-line program model. A program stores a list of expanded terms. Each line adds a gate referencing earlier lines. The output can be any stored term. A finite acyclic description can be put in this order by repeatedly taking a node with all operands available. If none exists, repeatedly following an unavailable dependency in the remaining finite graph would create a cycle. Conversely, earlier references cannot form cycles. Lean checks the minimum in the list model and both inequalities $4L+6\le D\le8L+8$. The translation just explained is the convention relating the model to graphs.

## How to read the proof of Lemma 3.4

Read Section 3.5 of the paper alongside [Cost.lean](Cost.lean) and [Bridge.lean](Bridge.lean). The shift below allows all calculations in natural numbers.

| Paper | Lean |
|---|---|
| $-\infty$ | 0 |
| Finite $j$ | $j+1$ |
| $J+1$ for the empty set | $T=2L+2$ |
| $s=\min(\ell,1+r)$ | P.s leaves a poisoned right score at 0 before taking the minimum |
| $u$ | P.u indicates absence of $p$, P.v absence of $q$ |
| $h\ge u+4+d+s$ | Bound.joint requires $u+2+(d+1)+(s+1)\le h$ when both codes are positive |
| $W(J+1)$ | W T T equals $2^T$, four times W T (T−1) |

In Cost, Row lists local implications of the table in one orientation. Run requires both orientations. Small proves the facts about trees with at most three leaves. cleanCopy is essential because ordinary natural addition would turn a poisoned code 0 into 1. mixStep is the asymmetric height calculation. Theorem simultaneous is the induction for an arbitrary locally consistent score tree.

In Bridge, index is the least time the trajectory is contained in a fiber, capped at $L$. Theorems anti, seed, final and advance derive the score inequalities. In advance it suffices to transfer a contained trajectory through the product using monotonicity. Theorem row derives the local constraints from the actual four middle contributions and anchor copies. Theorem run establishes them recursively, including the reversed child order. Thus lemma34 applies to all target terms under the explicit Orbit assumptions. ClockLink.counterOrbit supplies those assumptions for the concrete counter. No score inequality is left as a hypothesis of Final.counter.

**Scope.** Lean checks the definitions and propositions in these files. Matching those definitions to the manuscript, assessing originality and understanding the proof remain separate tasks. [Audit.lean](Audit.lean) lists the entry points used by the replay.

**Provenance.** OpenAI ChatGPT and Codex generated the formalization and helped review it on 28 December 2026. The kernel replay is separate from the AI review. No human peer review is claimed.
