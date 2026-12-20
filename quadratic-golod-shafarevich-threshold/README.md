# The sharp quadratic Golod–Shafarevich threshold over every field

[![Palomar preflight passed](https://img.shields.io/badge/Palomar%20preflight-passed-2563eb)](https://github.com/shalunov/math/actions/runs/50624449124/job/156209225978)

Start with $n$ letters, and allow every word in them. Impose relations between words of length two. How many relations does it take before all sufficiently long words vanish?

The Golod–Shafarevich inequality rules out $n^2/4$ or fewer. This note proves that **the very next integer, $\lfloor n^2/4\rfloor+1$, suffices for every $n\ge1$ over every field**. This resolves [Iyudu and Shkarin’s Conjecture 6.3](https://arxiv.org/pdf/1601.00554#page=10) and determines the exact minimum discussed in [Ershov’s survey](https://arxiv.org/pdf/1206.0490#page=7). The leading term was known; the exact minimum was not.

The proof starts with two small algebras and adds two letters at a time. The same integer coefficients work in every characteristic. At the threshold, every relation uses at most three terms, and the total number of terms is minimal. The note also gives the exact minimum total number of terms at each feasible prescribed number of independent quadratic relations.

This resolves the finite-dimensionality threshold, not the full generic Hilbert series or the shortest possible nilpotence length.

[Proof (PDF)](QuadraticThreshold-v5.pdf) · [LaTeX source](QuadraticThreshold-v5.tex) · [CITATION.bib](CITATION.bib)

**Status.** All six formal statements passed a clean Lean 4.35.0 build and a fresh replay with Lean’s kernel. These checks concern the formal statements and proofs; no independent assessment of the written proof is asserted. See the [Lean source](QuadraticThreshold.lean) and [verification instructions](VERIFICATION.md). The [corrected snapshot's Palomar preflight](https://github.com/shalunov/math/actions/runs/50624449124) also passed. The proof and draft were developed with OpenAI models. The written proof does not require a computer certificate.

## Rebuild the PDF

With TeX Live and latexmk installed, run from this directory:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode QuadraticThreshold-v5.tex
```
