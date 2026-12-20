# Steiner’s three spheres in a tetrahedron: counting and constructibility

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000157.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000157&version=1)

> **Revision, December 14, 2026:** Page 5 now gives the corrected contact equation and examples with one and two touching pairs. The counting theorem and the separate arithmetic example are unchanged. If you downloaded the original PDF, use the revised file below.

[Preprint](Steiner-three-spheres-in-a-tetrahedron.pdf) · [LaTeX source](Steiner-three-spheres-in-a-tetrahedron.tex) · [Arithmetic certificate](Steiner-three-spheres-in-a-tetrahedron.py)

Can every tetrahedron contain three mutually tangent balls, each touching three faces? **Yes if a fourth face contact is allowed; no if exactly three are required.** [Steiner stated the problem in 1826](https://api.pageplace.de/preview/DT0400.9783111506609_A19623856/preview-9783111506609_A19623856.pdf#page=50), §IV no. 19.

At each vertex place a test ball touching the three incident faces and the insphere. Let $h$ be the number of touching pairs among the four test balls, not counting overlaps. Only $h=0,1,2$ occur. There are **$4-2h$** solutions when each ball must touch exactly three faces, and **$4-h$** when a fourth face contact is allowed. These counts treat triples as unordered, allow two balls to use the same corner, and distinguish placements related by a symmetry.

If two test balls touch or overlap, one solution can be constructed with arithmetic and square roots. For a sharp contrast, take the four points $(4,3,1)$, $(4,-3,-1)$, $(-4,3,-1)$ and $(-4,-3,1)$. They give four solutions, but **not one can be constructed by radicals**. In every solution, a radius leads to an irreducible degree-eight polynomial with Galois group $S_8$. Rational examples with no solution by radicals occur arbitrarily close to every tetrahedron with four pairwise disjoint test balls.

## What Lean proves

[Challenge.lean](Challenge.lean) states the results directly in Euclidean coordinates, using the convex hull of the four input vertices and its closed triangular faces. [Solution.lean](Solution.lean) proves them from the [supporting modules](Steiner). The ten targets cover both theorems in the corrected preprint:

- **Counting.** The four test balls exist uniquely. Pairs that touch or overlap cannot share a vertex. A prescribed triple of distinct corners works exactly when its three test balls are disjoint, and then gives a unique solution. An overlapping pair gives two strict solutions, one for each choice of repeated corner. A touching pair gives one solution containing the insphere. All three values of $h$ occur.
- **Construction.** The square-root result gives finite expressions for the centers and radii, not a computer program. The obstruction allows arbitrary complex intermediate radicals. Density is proved in the original vertex coordinates, without having to change scale or orientation.

The preprint and Lean proof were developed with AI. The formalization concerns the two theorems, not every intermediate formula in the text. No historical priority is claimed.

## Reproduce

For the Lean package, see the [repository build instructions](../README.md#reproduce). The [target list](comparator.json) and [formalization metadata](formalization.yaml) connect the Lean statements to the paper.

With TeX Live and `latexmk` installed, rebuild the PDF and check the arithmetic certificate from this directory:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode Steiner-three-spheres-in-a-tetrahedron.tex
python3 Steiner-three-spheres-in-a-tetrahedron.py
```

The Python script (3.9+, standard library only) checks the finite-field factors of the octic; it does not check the geometric proof.

## Citation

Use [`CITATION.bib`](CITATION.bib).
