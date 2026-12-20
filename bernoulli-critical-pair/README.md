# Two strict-tail bounds for weighted Bernoulli sums

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000031.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000031&version=1)

Choose each of finitely many nonnegative weights independently with probability `p`. The weights sum to one, so the selected weight `X` has mean `p`. If two distinct weights `A ≥ B` sum to `p`, this project proves `Pr[X > p] ≥ p` in two cases:

1. **Heavier third weight:** `1/4 ≤ p ≤ 2/7`, `B > 0`, and a third weight lies strictly between `A` and `p`.
2. **Critical-pair region:** `1/4 ≤ p < 1` and `2p − 1/2 < B < 1 − 3p`. There is no restriction on the remaining weights. The inequalities force `p < 3/10`.

Both claims are uniform in dimension, exclude ties, and are unconditional under their stated hypotheses. Neither settles the [full conjecture of Milojević and Sudakov](https://arxiv.org/abs/2606.30287), which asks for a non-strict inequality for all weight vectors and all `p ∈ [0,1/3]`.

**Proof idea.** At bias 1/4, assign remaining coordinates independently and uniformly to four colors. Conditional success in a color class depends only on its total load and the states of the two or three displayed weights. Enumerating deficient four-bin profiles and comparing their bin capacities with total remaining mass excludes all bad colorings in the respective ranges. An increasing-event inequality takes the estimate from bias 1/4 to the prescribed bias for the same winning event. The package also proves directly that the outside-selected/inside-omitted test in the original Lean proof is equivalent to `X > p`.

**Provenance.** These are the standalone strict bounds from [#257734](https://github.com/lefttosolve2/open-math-agents/pull/257734) and [#257663](https://github.com/lefttosolve2/open-math-agents/pull/257663). An open [follow-on PR #259445](https://github.com/lefttosolve2/open-math-agents/pull/259445) builds on the first proof’s quarter-bias argument and reports the heavier case on the wider interval `1/4 < p < 1/3`; its proof is not included here. [Shiao Liu’s independent preprint](https://arxiv.org/abs/2612.17934v1) proves the full weak conjecture and the strict bound throughout `0 < p < 1/3`, covering both ranges proved here. This package formalizes its own two cases, not Liu’s general result. There is no strongest-bound or priority claim.

`Challenge.lean` states both bounds. `Solution.lean` contains the proofs, including the necessary earlier Bernoulli results. For local replay from this directory, run `lake exe cache get` and `lake build` with the checked-in toolchain. `comparator.json` selects the two proved theorems. See [NOTICE](NOTICE) and [formalization.yaml](formalization.yaml) for sources and AI disclosure; see [CITATION.bib](CITATION.bib) for citation. The Lean sources are Apache-2.0.

**Validation:** Standalone Lean 4.33.1 replay passed with only
`propext`, `Classical.choice`, and `Quot.sound` in each proof's axiom closure.
Palomar independently verified and registered both statements at the pinned source revision: [PALOMAR-2026-12-16-000031 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000031&version=1).
