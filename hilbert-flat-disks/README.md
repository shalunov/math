# A uniformly 2-rectifiable obstruction to Hilbert dimension reduction

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000161.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000161&version=1)

Version 1 · 14 December 2026

## In plain language

Imagine a compact set built entirely from parallel squares. Wherever you zoom in, a ball of radius r contains a solid, perfectly flat disk of radius r/20. And the total area in the ball is at most a fixed constant times r². Even so, you cannot give the points finitely many real coordinates that preserve all distances within any fixed factor, no matter how large the factor or how many coordinates you choose.

## What changes

- [OpenAI’s earlier paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-doubling-Hilbert-subset-with-no-finite-dimensional-bi-Lipschitz-embedding-September-25-2026/main.pdf) resolved the Lang–Plaut question about doubling subsets of Hilbert space. This paper uses its colored crossings. The new finite construction keeps area under control by putting the next tests on sparse displaced strips.
- [Bate, Hyde and Schul, §1.6](https://arxiv.org/pdf/2306.12933v1#page=8) discuss the distinction between finding large Euclidean pieces and embedding a whole uniformly rectifiable space. Earlier counterexamples exist for abstract spaces. Here the original distance is a Hilbert distance and the large pieces are parallel Euclidean disks.
- The disk can lie off-center. The constructed set is disconnected. The theorem does not assert connectivity or a Poincaré inequality.

## Proof and reproduction

[Read the paper](hilbert-flat-disks-v1.pdf) · [LaTeX source](hilbert-flat-disks-v1.tex)

The paper includes its full proof and a note on AI use. The new result is not a Lean formalization or a claim of peer review. The dateline identifies the manuscript version, not a public priority record.

The figure and bibliography are in the source. With pdfLaTeX and the standard TeX Live packages listed in the preamble installed, run:

```sh
export TZ=UTC SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error hilbert-flat-disks-v1.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error hilbert-flat-disks-v1.tex
```

The supplied PDF was built with pdfTeX 3.141592653-2.6-1.40.26 (TeX Live 2025/dev/Debian). Two isolated builds on this toolchain produced identical bytes. Other TeX installations may differ in layout or bytes. SHA256SUMS covers the included PDF, TeX source and this README.

