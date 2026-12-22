# Invariants and Universality

[![Lean partial](https://img.shields.io/badge/Lean-partial%20formalization-blue.svg)](lean/)

This research monograph develops a restriction theory for countable Friedman–Stanley jumps. Its fiber theorem characterizes when every Borel homomorphism from a given jump must have one fiber carrying a prescribed smaller jump. A universal smooth-fiber extension keeps the acting group and its stabilizers. Finite traces then give exact degree preservation for each countable Friedman–Stanley jump, the hyperfinite product $E_3$, and Shani’s pointwise countable product $E_\Pi$. The same fixed-degree assertion fails for some countable bases.

Other chapters treat invariant choice, affine product decompositions, entropy-regularized coupling, and universality for embeddings. The 422-page manuscript has 122 indexed entries. Its conservative ledger distinguishes 87 full distinct answers from direct applications of earlier work, absorbed claims, scoped results, and a remaining unresolved question. The count does not assert publication priority or count independent proof methods.

[Read the monograph (PDF)](Invariants-and-Universality-VIII.pdf) · [Browse the TeX source](Source) · [Problem and credit ledger](Count-and-scope.md)

The full book is AI-assisted written research. A [partial Lean 4.35.0 formalization](lean/) gives checked source, endpoint scope, and replay instructions for portions of the book; it predates this manuscript revision. The source does not formally verify the full book and this is not a Palomar registration.

## Build the PDF

From this directory, run `bash Source/build.sh` with pdfLaTeX, Latin Modern, and the standard TeX Live LaTeX packages installed.
