# Binary determinants, exact denominators, and hypergraphs of positive discrepancy

[Research note (PDF)](binary-determinants-and-positive-discrepancy.pdf) · [LaTeX source](binary-determinants-and-positive-discrepancy.tex)

Take a family of sets, all of even size $N$. How few sets suffice to make it impossible to color the elements red and blue so that every set is split evenly? The note gives an exact divisibility criterion for all sufficiently large even $N$. If $d$ is the smallest positive integer that does not divide $N/2$, the minimum is asymptotic to $2\log d/\log\log d$ as $d$ grows. This answers the 1987 [Alon–Kleitman–Pomerance–Saks–Seymour growth question](https://math.dartmouth.edu/~carlp/alonetal.pdf) and **resolves [Cherkashin and Petrov’s conjecture](https://arxiv.org/pdf/1706.05539#page=4)** that the upper bound has the same order as the lower bound. It goes further by giving the leading constant and an exact eventual criterion. [Raigorodskii and Cherkashin’s 2020 survey (§7.3)](https://www.mathnet.ru/links/749e308490c440aeb9962e47e914bd75/rm9905_eng.pdf#page=38) discusses the earlier bounds.

The note also answers a second [question from the 1987 paper (§5)](https://math.dartmouth.edu/~carlp/alonetal.pdf#page=10): the least nondivisor does not by itself determine the answer. Two arbitrarily large even sizes can have the same least nondivisor, 269, yet require 10 versus 11 sets. This example uses a published finite determinant computation; the main criterion and asymptotic do not.

The key construction also realizes every integer up to nearly the Hadamard bound, on the logarithmic scale, as both a determinant of a binary matrix and an inverse entry of a unimodular binary matrix. The matrices realizing a prescribed determinant can be chosen so that their inverse sends the all-ones vector to a nonnegative vector with exactly that denominator.

This is an AI-developed research note. Lean verification is in progress.

## Reproduce

With TeX Live and `latexmk`, run:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode binary-determinants-and-positive-discrepancy.tex
```

For citation, use [`CITATION.bib`](CITATION.bib).
