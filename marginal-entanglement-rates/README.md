# Correlations and catalysts do not raise the yield of multipartite pure entanglement

Suppose several laboratories share many independent copies of a starting state. They use local quantum operations and classical communication to produce copies of a target pure entangled state. If each output looks right on its own, the outputs might still be correlated with one another. Could allowing those correlations yield more copies?

No. For any mixed starting state and any multipartite pure target, the optimal rate is the same whether each copy only has to be accurate on its own or the entire output must approach a product of independent target copies. This answers a question of [Ganardi, Kondra and Streltsov](https://arxiv.org/pdf/2305.03488v1#page=9). The proof repairs sparse correlated errors with sublinear quantum communication that the laboratories can supply themselves. Combined with [Ao, Philip and Streltsov’s catalyst theorem](https://arxiv.org/pdf/2611.06573#page=3), this shows that even arbitrarily large borrowed catalysts do not raise the rate if the full state of the catalyst is returned exactly, allowing correlations with the output.

[PDF](marginal-repair.pdf) · [TeX source](marginal-repair.tex) · [BibTeX](CITATION.bib)

**Lean 4.35.0 verified the equality between marginal and whole-output rates**, including average errors and every sufficiently large input length. The formal proof constructs a finite protocol of local operations and classical communication with no outside entanglement. It does not formalize the separate catalytic corollary. See the [formal proof and replay instructions](FORMALIZATION.md) and [axiom audit](verification/axioms.txt). No hosted Palomar check has run.
