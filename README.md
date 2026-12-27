# Synchronization in Lean 4

Formal proofs and finite tests for *Synchronization with a commutative binary operation and a single transposition*, by Pakin Methawisal.

Every leaf independently ranges over all states. A term synchronizes if its root is constant over these assignments. For the constructed family on $18n+8$ states, $n\ge 3$, let $L=n(2^n-1)$. The minimum height is $4L+6$ and the minimum number of expanded leaves is $2^{2L+6}$. One tree attains both. For 62 states these values are 90 and 281,474,976,710,656.

## Reproduce the checks

Install Lean 4.29.1 including leanchecker, Python 3.10 or later and a C++17 compiler. The Lean modules use the standard distribution. With elan installed, run `elan toolchain install leanprover/lean4:v4.29.1`. The toolchain file is in the lean directory. From the repository root run

~~~sh
bash verify.sh
~~~

Run `bash verify.sh proofs` or `bash verify.sh tests` separately. The first command compiles all 15 modules in a temporary directory, prints the axioms of selected declarations, replays the declarations using leanchecker and checks that every module was replayed. The second evaluates the witnesses for n = 3 through 7, samples additional products and tests abstract score pairs for lengths 1 through 12. These tests do not exhaust all automata.

## Inspect the statements

| Claim | Source |
|---|---|
| Independent leaf assignments and the compiler | [Compiler.lean](lean/Compiler.lean) |
| Lemma 3.4, simultaneous bounds | [Cost.lean](lean/Cost.lean) and [Bridge.lean](lean/Bridge.lean) |
| First arrival and connection to the concrete operation | [ClockLink.lean](lean/ClockLink.lean) |
| Exact joint optimum and 62-state instance | [Final.lean](lean/Final.lean) |
| Padding to all state counts from 62 | [Padded.lean](lean/Padded.lean) |
| Semantic reduction and compatible unary control | [Intersection.lean](lean/Intersection.lean) and [Decision.lean](lean/Decision.lean) |
| Shared syntax with independent inputs on unfolding | [Compression.lean](lean/Compression.lean) |

See the [proof map](lean/README.md) and [axiom audit](lean/Audit.lean). The cited external hardness result, the encoding and runtime analysis, the match to the informal problem and any claims of novelty need separate scrutiny. The complete EXPTIME classification is outside the scope of this machine check.

## Attribution and reuse

OpenAI ChatGPT and Codex generated the Lean proofs and contributed to the mathematical construction, proof development, checks and documentation. Kernel replay establishes the formal statements under the reported axioms. No human peer review is claimed.

The software is distributed under the [Apache License 2.0](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.
