# Steiner’s three spheres in a tetrahedron: counting and constructibility

> **Revision, December 14, 2026:** Page 5 now gives the corrected contact equation and examples with one and two touching pairs. The counting theorem and the separate arithmetic example are unchanged. If you downloaded the original PDF, use the revised file below.

[Preprint](Steiner-three-spheres-in-a-tetrahedron.pdf) · [LaTeX source](Steiner-three-spheres-in-a-tetrahedron.tex) · [Arithmetic certificate](Steiner-three-spheres-in-a-tetrahedron.py)

Can every tetrahedron contain three mutually tangent balls, each touching three faces? **Yes if a fourth face contact is allowed; no if exactly three are required.** [Steiner stated the problem in 1826](https://api.pageplace.de/preview/DT0400.9783111506609_A19623856/preview-9783111506609_A19623856.pdf#page=50), §IV no. 19.

At each vertex place a test ball touching the three incident faces and the insphere. Let $h$ be the number of touching pairs among the four test balls, not counting overlaps. Only $h=0,1,2$ occur. There are **$4-2h$** solutions when each ball must touch exactly three faces, and **$4-h$** when a fourth face contact is allowed. These counts treat triples as unordered, allow two balls to use the same corner, and distinguish placements related by a symmetry.

If two test balls touch or overlap, one solution can be constructed with square roots. When all are disjoint, even rational tetrahedra can have four solutions and none expressible by radicals.

This AI-developed preprint contains results beyond the counting theorem that have not yet been checked in Lean. The result is about three balls; it makes no claim of historical priority.

## Reproduce

With TeX Live and `latexmk` installed, rebuild the PDF and check the arithmetic certificate from this directory:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode Steiner-three-spheres-in-a-tetrahedron.tex
python3 Steiner-three-spheres-in-a-tetrahedron.py
```

The Python script (3.9+, standard library only) checks the finite-field factors of the octic; it does not check the geometric proof.

## Citation

Use [`CITATION.bib`](CITATION.bib).
