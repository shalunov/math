# Binary determinants, exact denominators, and hypergraphs of positive discrepancy

[Research note, version 2 (December 14, 2026, PDF)](binary-determinants-and-positive-discrepancy.pdf) · [LaTeX source](binary-determinants-and-positive-discrepancy.tex) · [Finite-case checker](verify_discrepancy_cases.py)

Take a family of sets, all of even size $N$. How few sets suffice to make it impossible to color the elements red and blue so that every set is split evenly? The note gives an **exact divisibility criterion for every set size**, not just large even sizes. If $f(N)$ is the minimum number of sets, it proves that $f(\gcd(a,b))=\min\{f(a),f(b)\}$. In particular $f(a+b)\ge\min\{f(a),f(b)\}$, resolving the [1987 sum question](https://math.dartmouth.edu/~carlp/alonetal.pdf#page=10). If $d$ is the smallest positive integer that does not divide $N/2$, the minimum is asymptotic to $2\log d/\log\log d$ as $d$ grows. This answers the 1987 [Alon–Kleitman–Pomerance–Saks–Seymour growth question](https://math.dartmouth.edu/~carlp/alonetal.pdf) and **resolves [Cherkashin and Petrov’s conjecture](https://arxiv.org/pdf/1706.05539#page=4)** that the upper bound has the same order as the lower bound. It goes further by giving the leading constant and an exact criterion for all sizes. [Raigorodskii and Cherkashin’s 2020 survey (§7.3)](https://www.mathnet.ru/links/749e308490c440aeb9962e47e914bd75/rm9905_eng.pdf#page=38) discusses the earlier bounds.

The note also answers a second [question from the 1987 paper (§5)](https://math.dartmouth.edu/~carlp/alonetal.pdf#page=10): the least nondivisor does not by itself determine the answer. Two arbitrarily large even sizes can have the same least nondivisor, 269, yet require 10 versus 11 sets. This example uses a published finite determinant computation; the main criterion and asymptotic do not.

The key construction also realizes every integer up to nearly the Hadamard bound, on the logarithmic scale, as both a determinant of a binary matrix and an inverse entry of a unimodular binary matrix. The matrices realizing a prescribed determinant can be chosen so that their inverse sends the all-ones vector to a nonnegative vector with exactly that denominator.

This is an AI-developed research note. The integer core of the eventual criterion has checked in Lean; the full all-sizes result is not yet Lean-verified. The included script independently reruns the finite calculations used for up to five sets and the listed matrix witnesses. The separate exclusion of determinant 269 in order ten uses the published computation cited in the note.

[Version 1, before the all-sizes extension](https://github.com/shalunov/math/tree/d871aa89f334cdb02ded04f1c384fbb43023da57/binary-determinants-and-positive-discrepancy).

## Reproduce

With TeX Live and `latexmk`, run:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode binary-determinants-and-positive-discrepancy.tex
```

Run `python3 verify_discrepancy_cases.py` for the finite checks.

For citation, use [`CITATION.bib`](CITATION.bib).
