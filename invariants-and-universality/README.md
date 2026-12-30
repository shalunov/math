# Invariants and Universality

*Borel reductions, invariant choice and embeddings*

[![Lean 433/433 indexed](https://img.shields.io/badge/Lean-433%2F433%20indexed%20results-brightgreen.svg)](lean/)

The badge counts numbered results with at least one linked Lean declaration whose successful check is recorded, excluding four numbered remarks. It does not certify every printed clause: the [proof index](lean/Recent-coverage.md) identifies remaining clause-level questions in §§3.2.2 and 3.2.3 and the level of verification for each result.

**[89 open problems answered in full; 25 partial or restricted answers](Count-and-scope.md)**

[Read the monograph (PDF)](Invariants-and-Universality.pdf) · [Full index of open problems and solutions (PDF)](Invariants-and-Universality.pdf#nameddest=chapter*.3) · [Notation and terminology](Invariants-and-Universality.pdf#nameddest=notation-guide) · [Abstract](Abstract.txt) · [TeX sources](Source/)

## The restriction theory

The central contribution is a restriction theory for all countable Friedman–Stanley jumps. Let $J_0$ be equality on the reals; $J_{a+1}$ classifies countable sequences by their sets of $J_a$-classes, and at nonzero countable limits take the coordinatewise product of the earlier jumps. Write $E\le_B H$ if there is a Borel reduction, a map preserving and reflecting equivalence. A Borel homomorphism need only preserve equivalence; its fiber is the inverse image of a single target class. A fiber carries $J_b$ if $J_b$ Borel reduces to the relation restricted to that fiber.

For positive countable ordinals $b\le a$ and an analytic equivalence relation $H$ on a nonempty standard Borel space, let

$$t(a,b)=\min\{j\le a:j+b>a\}.$$

The book proves that **every Borel homomorphism from $J_a$ to $H$ has a fiber carrying $J_b$ if and only if $J_{t(a,b)}\not\le_B H$**, with ordinal addition in the threshold. In particular, every Borel homomorphism from $J_a$ to a strictly lower analytic degree has a fiber carrying $J_a$ exactly for heights $a$ that are powers of $\omega$ (regularity). These are also precisely the prime jumps (the same fiber conclusion for every Borel target not admitting a reduction from the jump) and the uniformly prime jumps (for each Borel coarsening, a full-degree class exists or the coarsening agrees with the jump on a Borel full-degree subset). See [Theorem 4.3.2](Invariants-and-Universality.pdf#nameddest=theorem.4.3.2).

The proof puts countably many analytic coarsenings into canonical form simultaneously on one copy of a jump. The diagrams in [§4.1](Invariants-and-Universality.pdf#nameddest=section.4.1) are countable lists of values at each ordinal rank, represented by a Polish product of bottom reals, successor membership rows, and limit paths. Each coarsening becomes equality of the sets of values at all ranks below one ordinal cut. This yields an exact calculus of conditional observations: ordinal inequalities determine the maximal Borel degree forced in a common fiber. A rule $(S,T,H)$ bounds the degree of answers indexed by $T$ by $H$ after fixing the answers indexed by $S$. Put $I_0$ equal to the one-point relation and $I_e=J_e$ for $e>0$. One family of Borel equivalence relations coarser than the source relation, specifying when each observation agrees, attains all the bounds at once if only countably many distinct $T$ occur among rules for which $\{e\le a:I_e\le_B H\}$ has no maximum; the number of conditioning sets $S$ is unrestricted. The same calculus supplies quantitative results for invariant choice, fixed-marginal probability tests and restrictions on which a prescribed invariant coloring is constant.

## Selected problems resolved

| Problem | Answer | Book result |
| --- | --- | --- |
| [Shani, Conjecture 1.25 and Question 1.30](https://arxiv.org/abs/2405.18360v1) | At every positive countable jump height, every nonmeager Borel set in the Polish diagram presentation with distinct values within each rank (see §4.1) carries the full degree; the regular jumps are exactly those whose positive countable heights are powers of $\omega$. | 4.4.1, 4.3.2 |
| [Clemens, Question 6.1](https://arxiv.org/abs/2006.00162v2) | The targets below the first jump that always admit a monochromatic copy for invariant Borel pair colorings are precisely the pinned degrees: if a product forcing $P\times P$ forces the two interpretations of a $P$-name for a point to be equivalent, then $P$ forces the name equivalent to some ground-model point. | 3.4.1 |
| [Kechris–Wolman, Conjecture 1.15](https://arxiv.org/abs/2405.15111v3) | Equality of countable ranges admits invariant countable Borel choice for nonempty sections that are countable unions of compact sets, but is not Borel reducible to a countable Borel equivalence relation and fails the positive-measure and nonmeager section tests. | §9.1, “Equality of enumerated sets” (following Theorem 9.1.1) |
| [Lutz–Siskind, Question 4](https://arxiv.org/abs/2305.19646v3) | Under the axiom of determinacy (AD), an ultrafilter on the Turing degrees that is an image of Martin measure and has Martin measure as an image must equal Martin measure (the ultrafilter of sets containing a Turing cone). | §8.3 |
| [Jaffe, Conjecture 1.1](https://arxiv.org/abs/2207.14239) | Attainment on both sides of the coupling duality for Borel equivalence relations with both marginals fixed. | Corollary 10.6.2 and its following application |
| [Grebík–Higgins, Question 6.1](https://arxiv.org/abs/2411.08797v1) | Finite Borel asymptotic dimension is $\boldsymbol{\Sigma}^1_2$-complete even for hyperfinite forests of maximum degree at most three. | A.1.1 |
| [Thornton, Problem 43 (complexity conjecture)](https://arxiv.org/abs/2507.03972v1) | In the weak topology, the set of squares in the Lebesgue automorphism group is $\boldsymbol{\Sigma}^1_1$-complete. | A.2.1 |
| [Sacks's degree-invariant Post problem, as stated by Walsh](https://doi.org/10.1017/bsl.2025.10137) | No single oracle enumeration index chooses a Turing degree invariantly and strictly between the input degree and its jump on every input. | A.4.3 |
| [Huynh–Mohar–Šámal–Thomassen–Wood, §7](https://arxiv.org/abs/2109.00327v1) | One countable bounded-degree host contains every countable subcubic planar graph as an induced subgraph; the construction works for each fixed finite degree bound. | 17.14.1 |

### Selected partial answers to major open problems

- **Martin's conjecture, Part I (A.4.4):** in ZFC, any counterexample $F$ induced by a Borel function on reals that preserves Turing equivalence would have, above every sufficiently high input degree $a$, a perfect set of pairwise incomparable outputs, all incomparable with $F(a)$. Every output on such a cone can also be realized by adjoining $k$ distinct members of a perfect family to the base $a$, for any $k\ge 2$, with shorter joins retaining $F(a)$.
- **Martin's conjecture, Part II (A.4.5):** under ZF with determinacy (AD) and dependent choice (DC), or in ZFC for maps with Borel lifts, an invariant map above the identity on a cone dominates the first jump exactly when, for cofinally many inputs $y$, its output and $y'$ compute a common real Martin–Löf random relative to $y$. In particular, no invariant map stays strictly between the identity and first jump on a cone.
- **Weiss's conjecture (A.5.3):** pointwise Borel hyperfiniteness for Grigorchuk actions with scattered active singular rays.
- **Lutz–Siskind, Question 5 (§8.3):** under AD, the Baire ultrafilter is not Rudin–Keisler below Martin measure; the Lebesgue case is not resolved here.
- **Wang, Open Problem 6 (§13.2):** a smooth centrally symmetric planar probability law whose projection onto every line admits three variables with that marginal law summing to a constant, although the planar law itself admits no such triple.

The [conservative count and credit ledger](Count-and-scope.md) excludes direct prior-only deductions and double-counted corollaries from the full-answer count. The partial-answer count records scoped results and individual clauses separately where appropriate. Neither count asserts publication priority or a number of independent proof methods.

## Other principal results

- **Borel classification.** For a Borel action of a Polish group whose orbit equivalence relation is Borel, [Theorem 9.4.11](Invariants-and-Universality.pdf#nameddest=theorem.9.4.11) constructs a Borel action of the same group on pairs consisting of an original point and a sequence of regular closed subsets of the group invariant under right translation by its stabilizer. The projection to the original point maps each enlarged orbit bijectively onto its original orbit. Every Borel homomorphism into the original orbit relation whose inverse-class restrictions are smooth lifts to a Borel reduction into the enlarged orbit relation, with projection equal to the original homomorphism. If a Borel homomorphism $E\to F$ has smooth fibers (each restricted relation is classifiable by reals), then $E\le_B F$ when $F$ is a countable Friedman–Stanley jump, the countable product $E_3=E_0^\omega$ of eventual equality on binary sequences, or Shani’s pointwise countable product $E_\Pi$ (defined in §9.4). This implication can fail for other countable Borel base relations.
- **Measure extensions and transport.** For compact convex sets, affine product decompositions admit a common refinement, giving uniqueness and cancellation of prime factors and cancellation of finite powers. For a finite countably additive measure on one $\sigma$-algebra, the family of positive finitely additive extensions to the $\sigma$-algebra generated together with another is Banach weakly compact exactly when every extension is countably additive. For a product-measurable equivalence relation, entropy-regularized coupling with disagreement cost has a unique optimizer determined by a scalar equation in the common class masses, and an attained dual. Further results give an observable criterion for interval censoring and quantitative bounds for invariant choice and transport.
- **Universality.** The book gives universality thresholds for functions, algebras, graphs and topological groups, distinguishing induced, distance-preserving and vertex-degree-preserving graph embeddings (the degree counts all neighbors in the host), including at singular cardinals.
- **Turing degrees and hyperfiniteness.** Every Borel action of a countable nilpotent-by-polycyclic group, with arbitrary stabilizers, has an orbit relation that is an increasing union of finite Borel equivalence relations (A.1.3). The partial answers above do not resolve the full Martin or Weiss conjectures.

## Formalization and reproduction

The book is AI-assisted mathematical research. The [Lean 4.35.0 formalization](lean/) and [result-to-proof ledger](lean/Recent-coverage.md) contain checked proofs, the precise scope of the checked Lean declarations and replay instructions. The ledger specifies the formal statement and recorded checks for each printed result. Verification records distinguish original source and kernel checks from a separate independent replay; a uniform independent replay of every package is not claimed. This is distinct from verifying every unnumbered passage, specialist peer review, or registration with Palomar (an external Lean proof registry).

The published PDF is generated from the TeX sources in this directory. To build it locally, run `bash Source/build.sh` with pdfLaTeX, Latin Modern, and the standard TeX Live LaTeX packages installed. The script writes `Source/Invariants-and-Universality.pdf`; it does not replace the top-level published PDF.
