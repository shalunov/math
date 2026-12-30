# Cube-root approximation and learning of monotone submodular functions

A submodular function assigns values to sets with diminishing returns: adding an item helps less when the set already contains more items. What can we learn about such a function if we only see the values of randomly drawn sets, rather than choosing which sets to query?

This note gives a polynomial-time learner that, on most future draws from any fixed distribution, predicts the value within a factor of `121⌈n^(1/3)⌉`, where `n` is the number of items and the function is normalized at the empty set. Even for matroid rank functions, polynomially many examples cannot guarantee better than order `(n/log n)^(1/3)`. This closes the gap in the polynomial exponent posed by [Balcan and Harvey, §8](https://www.cs.cmu.edu/~ninamf/papers/learning-submodular-sicomp.pdf#page=39), leaving a logarithmic gap.

The same work gives a single weighted coverage function that approximates every set within a factor of `9n^(1/3)`. A coverage function counts weighted features reached by at least one chosen item. The note distinguishes this all-sets existence guarantee from the learner’s guarantee on most draws.

[PDF](cube-root-learning.pdf) · [TeX source](cube-root-learning.tex) · [BibTeX](CITATION.bib)

[Lean proof](lean/Results.lean#L75) · [Statement crosswalk and verification](lean/) · [Stock kernel replay](lean/checks/fresh.log)

Lean verifies all three numbered results. Theorem 2 uses explicit indexed arithmetic and binary bit costs; this release does not verify a particular stack-machine implementation. The unnumbered sample-count lower bound in §11 and symmetric hypergraph-cut lower bound in §14 are outside the three numbered Lean targets.
