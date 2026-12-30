# Invariants and Universality

*Borel reductions, invariant choice and embeddings*

[![Lean 433/433](https://img.shields.io/badge/Lean-433%2F433%20numbered%20results-brightgreen.svg)](lean/)

**[89 open problems answered in full; 25 partial or restricted answers](Count-and-scope.md)**

[Read the monograph (PDF)](Invariants-and-Universality.pdf) · [Full index of open problems and solutions (PDF, p. iv)](Invariants-and-Universality.pdf#page=4) · [TeX sources](Source/)

## The restriction theory

The central contribution is a restriction theory for all countable Friedman–Stanley jumps. Starting with equality on the reals, these jumps successively classify countable sets of equivalence classes. A Borel reduction both preserves and reflects equivalence; a Borel homomorphism need only preserve it. The book determines how much of a jump must survive inside a fiber of such a homomorphism.

For positive countable ordinals $b\le a$ and an analytic equivalence relation $H$ on a nonempty standard Borel space, let

$$t(a,b)=\min\{j\le a:j+b>a\}.$$

The book proves that **every Borel homomorphism from $J_a$ to $H$ has a fiber carrying $J_b$ if and only if $J_{t(a,b)}\not\le_B H$**, with ordinal addition in the threshold. In particular, for positive countable $a$, the jump $J_a$ is regular, prime and uniformly prime exactly when $a$ is a power of $\omega$.

The proof canonizes countably many analytic coarsenings simultaneously on one copy of a jump. Each coarsening becomes a prefix comparison in a single diagram of countable rosters. This yields an exact calculus of conditional observations: ordinal inequalities determine the maximal Borel degree forced in a common fiber. For countably many rules one family of Borel kernels attains all the bounds at once. The same calculus supplies quantitative results for invariant choice, fixed-marginal probability tests and homogeneous restrictions.

## Selected problems resolved

The book answers 89 distinct open problems in full, in their stated settings, and gives 25 partial or restricted answers under the conservative [problem and credit ledger](Count-and-scope.md). Selected full answers follow; the [complete index of problems and solutions (PDF, p. iv)](Invariants-and-Universality.pdf#page=4) gives the original questions and corresponding proofs.

| Problem | Answer | Book result |
| --- | --- | --- |
| [Shani, Conjecture 1.25 and Question 1.30](https://arxiv.org/abs/2405.18360v1) | At every positive countable jump height, every nonmeager Borel set in the injective diagram presentation carries the full degree; the regular jumps are exactly those whose positive countable heights are powers of $\omega$. | 4.4.1, 4.3.2 |
| [Clemens, Question 6.1](https://arxiv.org/abs/2006.00162v2) | The homogeneous Borel targets of the first jump under invariant pair colorings are precisely the pinned Borel degrees below it. | 3.4.1 |
| [Kechris–Wolman, Conjecture 1.15](https://arxiv.org/abs/2405.15111v3) | Equality of countable ranges admits invariant countable Borel choice for nonempty $K_\sigma$ sections, but is not essentially countable and fails the positive-measure and nonmeager section tests. | 9.1.1 |
| [Lutz–Siskind, Question 4](https://arxiv.org/abs/2305.19646v3) | Under determinacy, the weak Rudin–Keisler degree of Martin measure contains no other ultrafilter on the Turing degrees. | §8.3 |
| [Jaffe, Conjecture 1.1](https://arxiv.org/abs/2207.14239) | Attainment on both sides of the coupling duality for Borel equivalence relations with both marginals fixed. | 10.6.2 |
| [Grebík–Higgins, Question 6.1](https://arxiv.org/abs/2411.08797v1) | Finite Borel asymptotic dimension is $\boldsymbol{\Sigma}^1_2$-complete even for hyperfinite forests of maximum degree three. | A.1.1 |
| [Thornton, Problem 43 (complexity conjecture)](https://arxiv.org/abs/2507.03972v1) | The set of squares in the Lebesgue automorphism group is $\boldsymbol{\Sigma}^1_1$-complete. | A.2.1 |
| [Sacks's degree-invariant Post problem, as stated by Walsh](https://doi.org/10.1017/bsl.2025.10137) | No single oracle enumeration index chooses a Turing degree invariantly and strictly between the input degree and its jump on every input. | A.4.3 |
| [Huynh–Mohar–Šámal–Thomassen–Wood, §7](https://arxiv.org/abs/2109.00327v1) | One countable bounded-degree host contains every countable subcubic planar graph as an induced subgraph; the construction works for each fixed finite degree bound. | 17.14.1 |

### Selected partial answers to major open problems

- **Martin's conjecture, Part I (A.4.4):** in ZFC, for Turing-invariant maps with Borel lifts, exact perfect finite-join spectra on Turing cones; the resulting Part I implication assumes cofinal countability of incomparable outputs.
- **Martin's conjecture, Part II (A.4.5):** a two-open-test characterization of first-jump domination and the first-jump interval dichotomy under ZF+AD+DC, with a ZFC Borel-lift version.
- **Weiss's conjecture (A.5.3):** pointwise Borel hyperfiniteness for Grigorchuk actions with scattered singular rays.
- **Lutz–Siskind, Question 5 (§8.3):** under AD, the Baire ultrafilter is not Rudin–Keisler below Martin measure; the Lebesgue case is not resolved here.
- **Wang, Open Problem 6 (§13.2):** a smooth centrally symmetric planar probability law whose scalar projections are all 3-completely mixable, but which is not itself 3-completely mixable.

The [conservative count and credit ledger](Count-and-scope.md) excludes direct prior-only deductions and double-counted corollaries from the full-answer count. The partial-answer count records scoped results and individual clauses separately where appropriate. Neither count asserts publication priority or a number of independent proof methods.

## Other principal results

- **Borel classification.** A universal smooth-fiber extension preserves the acting group and stabilizers. Finite traces give exact degree preservation for countable Friedman–Stanley jumps, the hyperfinite product $E_3$, and Shani's pointwise countable product $E_\Pi$; the analogous fixed-degree assertion fails over some countable bases.
- **Measure extensions and transport.** The book relates the geometry of measure extensions to compactness, affine product structure, invariant selection, quota repair, and optimal coupling. On countable junction trees a common finite-head theorem links compact quota repair, entropy-regularized coupling, and common-copy regret under a finite-head approximation condition; the canonical entropy result applies without that condition. Further results include statistical tests for Banach weak compactness, a counterexample to 3-complete mixability despite 3-complete mixability of every scalar projection, and an observable criterion for interval censoring.
- **Universality.** Exact thresholds and obstructions for universal functions, algebras, graphs, and topological groups distinguish genuinely different notions of embedding and universality, including at singular cardinals.
- **Turing degrees and hyperfiniteness.** Relative randomness for invariant maps and perfect finite-join spectra for Turing-invariant maps with Borel lifts advance Martin's conjecture. A two-open-test criterion detects domination of the first Turing jump and excludes strict intermediate invariant functions between the identity and first jump on a cone, under ZF+AD+DC and in ZFC for Borel lifts. Every Borel action of a countable nilpotent-by-polycyclic group has a hyperfinite orbit relation, with arbitrary stabilizers; a separate result covers Grigorchuk actions with scattered singular rays. The book does not claim either full Martin's or Weiss's conjecture.

## Formalization and reproduction

The book is AI-assisted mathematical research. The [Lean 4.35.0 formalization](lean/) and [result-to-proof ledger](lean/Recent-coverage.md) contain checked proofs, exact endpoint scopes and replay instructions. Numbered-result coverage is distinct from verifying every unnumbered passage, specialist peer review, or Palomar registration.

To build the PDF from this directory, run `bash Source/build.sh` with pdfLaTeX, Latin Modern, and the standard TeX Live LaTeX packages installed. The script writes `Source/Invariants-and-Universality.pdf`; it does not replace the top-level published PDF.
