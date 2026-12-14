# Binary determinants, exact denominators, and hypergraphs of positive discrepancy

[Research note (PDF)](binary-determinants-and-positive-discrepancy.pdf) · [LaTeX source](binary-determinants-and-positive-discrepancy.tex)

Take a family of sets, all of even size $N$. How few sets suffice to make it impossible to color the elements red and blue so that every set is split evenly? The note gives an exact divisibility criterion for all sufficiently large even $N$. If $d$ is the smallest positive integer that does not divide $N/2$, the minimum is asymptotic to $2\log d/\log\log d$ as $d$ grows. This answers the 1987 [Alon–Kleitman–Pomerance–Saks–Seymour growth question](https://math.dartmouth.edu/~carlp/alonetal.pdf) and gives the sharp leading constant in the order proposed by [Cherkashin and Petrov](https://arxiv.org/pdf/1706.05539#page=4).

The key construction also realizes every integer up to nearly the Hadamard bound, on the logarithmic scale, as both a determinant of a binary matrix and an inverse entry of a unimodular binary matrix. The matrices realizing a prescribed determinant can be chosen so that their inverse sends the all-ones vector to a nonnegative vector with exactly that denominator.

This is an AI-developed research note. Lean verification is in progress.

## Reproduce

With TeX Live and `latexmk`, run:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode binary-determinants-and-positive-discrepancy.tex
```

For citation, use [`CITATION.bib`](CITATION.bib).
