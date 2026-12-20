# No finite set reversibly generates tripartite pure-state entanglement

[![Palomar preflight passed](https://img.shields.io/badge/Palomar%20preflight-passed-2563eb)](https://github.com/shalunov/math/actions/runs/49322146320/job/151768416051)

[Research note (PDF)](tripartite-entanglement.pdf) · [LaTeX source](tripartite-entanglement.tex)

**This resolves the finite reversible entanglement generating-set question posed by [Bennett, Popescu, Rohrlich, Smolin and Thapliyal in 1999](https://arxiv.org/pdf/quant-ph/9908073v1#page=9).** No finite list of pure states is a universal reversible resource for three laboratories.

## What changes for quantum physics

Two separated laboratories can concentrate copies of a shared pure state into Bell pairs and reverse that conversion at the same asymptotic rate, with vanishing error. Entanglement entropy gives the rate. The question was whether three laboratories could use a finite menu in place of a single currency. The answer is no even with unlimited classical communication and collective quantum operations on all the copies held by each laboratory. The obstruction concerns **reversibility**: it does not rule out producing states with a one-way loss of resources.

## What the theorem proves

Fix any finite list $g_1,\dots,g_k$ of finite-dimensional tripartite pure states. Take $\Omega_d$ to be the tripartite purification of the normalized projector onto the antisymmetric subspace of $\mathbb C^d\otimes\mathbb C^d$. For all sufficiently large $d$ (depending on the list) and **every** vector of nonnegative exchange rates, at least one of the two conversions between $n$ copies of $\Omega_d$ and the corresponding product of list states has squared fidelity at most $2^{-\gamma n}$ for some $\gamma>0$ and all large $n$. This holds for separable channels, which include LOCC. The theorem does not address the different question where negative rates are allowed.

The key inequality transfers a two-party marginal test through a channel with product Kraus operators, charging for the input support and output Schmidt weights of the third party. Reversibility forces the third party's entropy rates to match. An unrestricted test then forces a positive amount of bipartite entanglement from the resource list. In the reverse direction, local tests force each of the same resource rates to be $O(1/d)$, a contradiction for a fixed finite list.

## Prior work and verification

[Acín, Vidal and Cirac](https://arxiv.org/abs/quant-ph/0202056) ruled out the particular list consisting of GHZ and the three pairwise Bell resources. [Brandão](https://fernandobrandao.org/mregs-cambridge.pdf#page=49) considered restricted and conditional obstructions. The result here excludes every finite list under general two-way LOCC. The note credits the earlier work on antisymmetric states, data hiding and partial-transpose majorants.

The proof and its [Lean formalization](FORMALIZATION.md) were developed with AI. The formalization verifies the theorem and strengthens the bound on assistance.

## Reproduce

With TeX Live and latexmk, run:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode tripartite-entanglement.tex
```

Use [`CITATION.bib`](CITATION.bib) to cite the note.
