# Binary determinants, exact denominators, and hypergraphs of positive discrepancy

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-20-000068.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000068&version=1)

[Research note, version 2 (December 14, 2026, PDF)](binary-determinants-and-positive-discrepancy.pdf) · [LaTeX source](binary-determinants-and-positive-discrepancy.tex) · [Finite-case checker](verify_discrepancy_cases.py)

Take a family of sets, all of even size $N$. How few sets suffice to make it impossible to color the elements red and blue so that every set is split evenly? The **exact divisibility criterion applies to every positive set size**, not just large even sizes. If $f(N)$ is the minimum number of sets, it proves that $f(\gcd(a,b))=\min\{f(a),f(b)\}$. In particular $f(a+b)\ge\min\{f(a),f(b)\}$, resolving the [1987 sum question](https://math.dartmouth.edu/~carlp/alonetal.pdf#page=10). If $d$ is the smallest positive integer that does not divide $N/2$, the minimum is asymptotic to $2\log d/\log\log d$ as $d$ grows. This answers the 1987 [Alon–Kleitman–Pomerance–Saks–Seymour growth question](https://math.dartmouth.edu/~carlp/alonetal.pdf) and **resolves [Cherkashin and Petrov’s conjecture](https://arxiv.org/pdf/1706.05539#page=4)** that the upper bound has the same order as the lower bound. It goes further by giving the leading constant and an exact criterion for all sizes. [Raigorodskii and Cherkashin’s 2020 survey (§7.3)](https://www.mathnet.ru/links/749e308490c440aeb9962e47e914bd75/rm9905_eng.pdf#page=38) discusses the earlier bounds.

The note also answers a second [question from the 1987 paper (§5)](https://math.dartmouth.edu/~carlp/alonetal.pdf#page=10): the least nondivisor does not by itself determine the answer. Two arbitrarily large even sizes can have the same least nondivisor, 269, yet require 10 versus 11 sets. This example uses a published finite determinant computation; the main criterion and asymptotic do not.

The key construction also realizes every integer up to nearly the Hadamard bound, on the logarithmic scale, as both a determinant of a binary matrix and an inverse entry of a unimodular binary matrix. The matrices realizing a prescribed determinant can be chosen so that their inverse sends the all-ones vector to a nonnegative vector with exactly that denominator.

## Exact criterion

For a positive integer $s$, consider all invertible zero-one square matrices $A$ of order at most $s$ for which $Ax=\mathbf{1}$ has a **strictly positive** solution. Take the least common denominator $h$ of each such vector $x$. Then

$$
f(N)>s \quad\Longleftrightarrow\quad 2h\mid N\ \text{for every such }h.
$$

For example, the three pairwise unions of three disjoint triples have size six. Splitting all three unions equally would require the same number of red elements in each triple and force that number to be $3/2$. Record which whole triples occur in each union, with the triples as columns and the omitted triple indexing each row. This three-by-three matrix has zeros on the diagonal and ones off the diagonal. Its solution is $(1/2,1/2,1/2)$: the denominator is two and four does not divide six.

The first four targets in [Challenge.lean](Challenge.lean) give this test for **all positive** $N,s$, the matrix reduction, the minimum formula, and the gcd and sum laws. In detail, let $t(h)$ be the smallest number of rows of a binary matrix for which $Ax=\mathbf{1}$ has a unique nonnegative rational solution of least common denominator $h$. Rectangular matrices are allowed. The formalization proves that the square, strictly positive test above gives exactly the same minimum and that $f(2n)$ is the least $t(h)$ among all $h$ not dividing $n$.

## Sharp asymptotics

The remaining three targets in the same statement file give

$$
t(h)\sim\frac{2\log h}{\log\log h}\quad(h\to\infty),\qquad
f(2n)\sim\frac{2\log d}{\log\log d}\quad(d\to\infty).
$$

Here $d$ may be the first positive integer not dividing $n$ or the first not dividing $2n$. The condition is on $d$, **not** just on $n$. For example, the first nondivisor of every odd $n$ is two.

## What Lean checks

[Solution.lean](Solution.lean) proves all seven statements independently of the Challenge module. The proof uses a Walsh block construction for the leading term. It does not need the finer estimates on attainable matrix orders in the note. [DiscrepancyVerifier.lean](DiscrepancyVerifier.lean) proves the finite certificate test; [DiscrepancyTables.lean](DiscrepancyTables.lean) applies it to the small cases. The kernel checks the witnesses directly, without relying on Python.

The separate [binary determinant interval proof](determinant-intervals/) now checks Theorem 1.3: the exact interval of prescribed signed determinants and specified inverse entries. It is not part of the seven positive-discrepancy targets or their Palomar entry. The stronger denominator error term, indecomposable regular hypergraphs, and the examples using the published exclusion of determinant 269 remain outside these Lean checks.

The note is AI-developed and has no personal byline. Stanislav Shalunov is responsible for the Lean formalization. [NOTICE](NOTICE) and [formalization.yaml](formalization.yaml) give the credits and AI-use disclosure.

[Version 1, before the all-sizes extension](https://github.com/shalunov/math/tree/d871aa89f334cdb02ded04f1c384fbb43023da57/binary-determinants-and-positive-discrepancy).

## Reproduce

With TeX Live and `latexmk`, run:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode binary-determinants-and-positive-discrepancy.tex
```

For Lean, follow the [repository build instructions](../README.md#reproduce) in this directory. [comparator.json](comparator.json) lists the seven verification targets. The project pins Lean and Mathlib 4.35.0.

`python3 verify_discrepancy_cases.py` reruns the finite checks from the paper. Separately, `python3 make_discrepancy_tables.py` regenerates the Lean witnesses. Neither script is part of the Lean build.

Use the separate [BibTeX entries](CITATION.bib) for the written note and the Lean formalization.
