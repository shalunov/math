# Invariants and Universality

[![Lean partial](https://img.shields.io/badge/Lean-partial%20formalization-blue.svg)](lean/)

This research monograph develops a restriction theory for countable Friedman–Stanley jumps. Its fiber theorem characterizes when every Borel homomorphism from a given jump must have one fiber carrying a prescribed smaller jump. A universal smooth-fiber extension keeps the acting group and its stabilizers. Finite traces then give exact degree preservation for each countable Friedman–Stanley jump, the hyperfinite product $E_3$, and Shani’s pointwise countable product $E_\Pi$. The same fixed-degree assertion fails for some countable bases.

A common finite-head theorem links compact quota repair, entropy-regularized coupling, and common-copy regret for countable junction trees under a finite-head approximation condition. The canonical entropy result also applies without a tail condition. Applications include bounded-degree planar host graphs, a counterexample to complete mixability from scalar projections, and an observable criterion for interval censoring.

Theorem A.1.3 proves that every Borel action of a countable nilpotent-by-polycyclic group has a hyperfinite orbit relation on the whole space. The proof allows arbitrary stabilizers and includes a wreath product with an infinite-rank kernel and an exponential-growth quotient. It does not settle Weiss’s conjecture for general countable amenable groups.

This edition adds four written results in [Appendix A.4–A.5](Source/edition-xi-appendix.tex): two on Turing-degree comparison and the first arithmetic limit, and two on pointwise Borel hyperfiniteness. They do not settle Martin’s or Weiss’s full conjecture.

The book now has 429 numbered results. The original 424-target formalization program is unchanged; the four new written results are not counted as Lean proofs. See the [current Lean coverage](lean/Recent-coverage.md). The separate problem and credit ledger still has 126 indexed entries and counts 88 full distinct answers; these figures do not count the companion results as solutions of either full conjecture. The ledger separates prior-only deductions, absorbed claims, and scoped results. It is not a claim of publication priority or a count of independent proof methods.

[Read the monograph (PDF)](Invariants-and-Universality.pdf) · [Browse the TeX source](Source) · [Problem and credit ledger](Count-and-scope.md)

The full book is AI-assisted written research. A [partial Lean 4.35.0 formalization](lean/) gives checked source, endpoint scope, and replay instructions for selected results in the book. The source does not formally verify the full book and this is not a Palomar registration.

## Build the PDF

From this directory, run `bash Source/build.sh` with pdfLaTeX, Latin Modern, and the standard TeX Live LaTeX packages installed.
