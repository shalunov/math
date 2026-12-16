# The inradius of the cut polytope

[![Lean kernel replay passed](https://img.shields.io/badge/Lean%20kernel-replayed-555)](VERIFICATION.md)

Split $n\ge 3$ points into two groups. For each pair, record 1 if the split
separates them and 0 otherwise. The **cut polytope** consists of the
averages of these vectors under all probability distributions on splits.
How far can the separation probabilities move from $1/2$ before some
vector of probabilities becomes impossible?

Three points already impose a limit: a split separates either zero or two
of their pairs, never all three. In 1992 Deza, Laurent and Poljak
[asked whether triangles alone set the limit](https://pure.uvt.nl/ws/portalfiles/portal/1216097/ConeIII.pdf#page=9)
in every dimension (Conjecture 3.3).

**Yes.** The largest Euclidean ball inside the polytope has radius
$1/(2\sqrt{3})$, uniquely centered at the all-halves vector. Only the
triangle facets touch it.

## A sharp guarantee for a weighted cut

Give each pair an arbitrary real weight $w_{ij}$, including negative
weights, and let a split score the sum of the weights it separates.
Independent fair choices give half the total weight on average. The proof
constructs a split scoring at least

$$
\frac{1}{2}\sum_{i<j} w_{ij}
+\frac{1}{2\sqrt{3}}\sqrt{\sum_{i<j}w_{ij}^2}.
$$

This answers [Conjecture 3.9](https://pure.uvt.nl/ws/portalfiles/portal/1216097/ConeIII.pdf#page=11)
of the same paper. Three equal positive weights on a triangle show why
the constant cannot increase: the average is $1.5$ for unit weights, and
the best possible score is $2$.

The algorithm fixes whether two points go together or apart, then merges
them. A row estimate guarantees a choice that preserves the bound. It
takes $O(n^3)$ arithmetic operations and comparisons to find a qualifying
split, not necessarily an optimal one.

[Proof (PDF)](The-inradius-of-the-cut-polytope.pdf) · [LaTeX source](The-inradius-of-the-cut-polytope.tex)

## Lean verification

[Six theorems](Challenge.lean) cover the sharp weighted bound and all
equality cases, the exact inradius and unique center, and the supporting
planes and facets that touch the ball. The [proof](Solution.lean) uses
both sign contractions. The [verification record](VERIFICATION.md)
explains the corrected equality calculation on page 2 and gives the
replay commands. The cubic-time algorithm and its complexity remain
outside the Lean formalization.

An OpenAI language model developed the proof and drafted the note.
The Lean formalization was developed with OpenAI agents.

## Rebuild the PDF

The LaTeX source includes the references. With TeX Live and `latexmk` installed, run from this directory:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode The-inradius-of-the-cut-polytope.tex
```

## Citation

Use [`CITATION.bib`](CITATION.bib) to cite this version of the preprint.
