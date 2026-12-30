# Invariants and Universality

[![Lean 433/433](https://img.shields.io/badge/Lean-433%2F433%20numbered%20results-brightgreen.svg)](lean/)

**Lean coverage: [433 of 433 numbered results](lean/Recent-coverage.md).** All numbered results in Edition XIII are Lean-checked, including the [complete §13.B.2](lean/preserved-codex/13b2-positive-borel/src/B2OwnUnpadMain.lean).

This research monograph develops a restriction theory for countable Friedman–Stanley jumps. Its fiber theorem characterizes when every Borel homomorphism from a given jump must have one fiber carrying a prescribed smaller jump. A universal smooth-fiber extension keeps the acting group and its stabilizers. Finite traces then give exact degree preservation for each countable Friedman–Stanley jump, the hyperfinite product $E_3$, and Shani’s pointwise countable product $E_\Pi$. The same fixed-degree assertion fails for some countable bases.

A common finite-head theorem links compact quota repair, entropy-regularized coupling, and common-copy regret for countable junction trees under a finite-head approximation condition. The canonical entropy result also applies without a tail condition. Applications include bounded-degree planar host graphs, a counterexample to complete mixability from scalar projections, and an observable criterion for interval censoring.

Theorem A.1.3 proves that every Borel action of a countable nilpotent-by-polycyclic group has a hyperfinite orbit relation on the whole space. The proof allows arbitrary stabilizers and includes a wreath product with an infinite-rank kernel and an exponential-growth quotient. It does not settle Weiss’s conjecture for general countable amenable groups.

Edition XII adds three written results to [Appendix A.4–A.5](Source/edition-xi-appendix.tex): relative randomness under invariant extensions, with the negative answer to Sacks’s degree-invariant Post problem (A.4.3); perfect finite-join spectra on Turing cones (A.4.4); and hyperfiniteness for Grigorchuk actions with scattered singular rays (A.5.3). The complete statements of all three are Lean-checked, including [both settings of A.4.3 and the Sacks corollary](lean/preserved-codex/a43-relative-randomness/README.md). Lean verification is distinct from independent specialist review. They do not settle Martin’s or Weiss’s full conjecture.

Edition XIII adds [A.4.5](Source/edition-xiii-first-jump.tex), a four-way equivalence detecting domination of the first Turing jump by two open tests. With A.4.3 this excludes strict intermediate invariant functions between the identity and the first jump on a cone, under ZF+AD+DC and in ZFC for Borel lifts. Its complete Borel-lift and arbitrary-map AD+DC versions, including the interval and prescribed-generic conclusions, are [Lean-checked](lean/preserved-codex/a45-first-jump/README.md). The result does not claim the full conjecture or priority for the Borel interval conclusion.

The original 424-target formalization program is unchanged. The separate problem and credit ledger has 130 indexed entries and counts 89 full distinct answers; these figures do not count the companion results as solutions of either full conjecture. The ledger separates prior-only deductions, absorbed claims, and scoped results. It is not a claim of publication priority or a count of independent proof methods.

[Read the monograph (PDF)](Invariants-and-Universality.pdf) · [Browse the TeX source](Source) · [Problem and credit ledger](Count-and-scope.md)

The full book is AI-assisted written research. The [Lean 4.35.0 formalization](lean/) gives checked source, endpoint scope, and replay instructions for all numbered results in the book. This is complete numbered-result coverage, not a formalization of every unnumbered passage or a Palomar registration.

## Build the PDF

From this directory, run `bash Source/build.sh` with pdfLaTeX, Latin Modern, and the standard TeX Live LaTeX packages installed. The script writes `Source/Invariants-and-Universality.pdf`; it does not replace the top-level published PDF.
