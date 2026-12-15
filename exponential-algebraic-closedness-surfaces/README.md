# Exponential-algebraic closedness over additive surfaces

[Paper (PDF)](exponential-algebraic-closedness-surfaces.pdf) · [LaTeX source](exponential-algebraic-closedness-surfaces.tex) · [BibTeX](CITATION.bib) · [Checksums](SHA256SUMS)

When do polynomial constraints on complex numbers and on their exponentials have a simultaneous solution? For example, can one solve both

$$
e^z+e^{z^2-w^2}=z,\qquad e^w+e^{z^2-w^2}=-w?
$$

**Yes.** In fact, the solutions are not confined by any further polynomial relation beyond those forced by the equations. This system appears in [Mantova and Masser, pp. 6–7](https://arxiv.org/pdf/2303.05592#page=7). It has three exponential arguments, but the arguments move on a surface: knowing the first two fixes the third.

## The general result

Regard the $n$ arguments $x$ and proposed exponential values $y$ as independent variables at first. Let $V$ be an irreducible algebraic set of allowed pairs, with every entry of $y$ nonzero. Assume:

- **Freeness.** No nonzero integer linear combination of the arguments is constant on $V$, and no nontrivial product of integer powers of the proposed values is constant either.
- **Rotundity.** Choose any $r$ independent integer rows. Apply them to $x$ as linear combinations and to $y$ as products of powers. The resulting pairs have at least $r$ algebraic degrees of freedom.

If the arguments themselves have at most two algebraic degrees of freedom, then **some pair in $V$ satisfies $y=\exp(x)$**, no matter how many exponential arguments occur. If the arguments move on a curve, or if all the dimension bounds for $0 < r < n$ are strict, then these pairs are Zariski dense in $V$: they avoid any prescribed proper algebraic subset of the full space of allowed pairs.

This is a case of [Zilber’s exponential-algebraic closedness conjecture](https://arxiv.org/pdf/2105.12679#page=2). Solvability for two arguments was already known. The bound here is on the **dimension of the argument set**, not its number of coordinates. The proof also answers the unprojected density question for [Mantova and Masser’s example (1.13)](https://arxiv.org/pdf/2303.05592#page=6): on $z^9+w^9=1$ with $e^z+e^w=1$, no nonzero polynomial in $z,e^z$ vanishes on all solutions.

## Proof and scope

At infinity, some arguments may grow much faster than others. The proof finds a region where the leading exponential terms balance, allowing ties on the boundary. When there is one growth scale, it matches the phases along a single path. At two different scales, it counts zeros on moving curves and shows that an unwanted algebraic condition cannot absorb them all.

The proof uses [Ax’s differential theorem](https://doi.org/10.2307/1970774), not the numerical Schanuel conjecture. It does not cover unrestricted additive dimension or assert joint density for every non-strict surface.

## Status and reproduction

An OpenAI language model developed the arguments and drafted the research note. This is a written proof, not a Lean formalization. To rebuild it with TeX Live, run:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode exponential-algebraic-closedness-surfaces.tex
```
