# Exponential-algebraic closedness over additive surfaces

[![Lean kernel replay passed](https://img.shields.io/badge/Lean%20kernel-replayed-555.svg)](lean/verification/replay43/receipt.json)

[Paper (PDF)](exponential-algebraic-closedness-surfaces.pdf) · [LaTeX source](exponential-algebraic-closedness-surfaces.tex) · [BibTeX](CITATION.bib) · [Checksums](SHA256SUMS)

When do polynomial constraints on complex numbers and on their exponentials have a simultaneous solution? For example, can one solve both

$$
e^z+e^{z^2-w^2}=z,\qquad e^w+e^{z^2-w^2}=-w?
$$

**Yes.** In fact, the solutions are not confined by any further polynomial relation beyond those forced by the equations. This system appears in [Mantova and Masser, pp. 6–7](https://arxiv.org/pdf/2303.05592#page=7). It has three exponential arguments, but the arguments move on a surface: knowing the first two fixes the third.

## Theorem 1: additive dimension at most two (unconditional)

Regard the $n$ arguments $x$ and proposed exponential values $y$ as independent variables at first. Let $V$ be an irreducible algebraic set of allowed pairs, with every entry of $y$ nonzero. Assume:

- **Freeness.** No nonzero integer linear combination of the arguments is constant on $V$, and no nontrivial product of integer powers of the proposed values is constant either.
- **Rotundity.** Choose any $r$ independent integer rows. Apply them to $x$ as linear combinations and to $y$ as products of powers. The resulting pairs have at least $r$ algebraic degrees of freedom.

If the arguments themselves have at most two algebraic degrees of freedom, then **some pair in $V$ satisfies $y=\exp(x)$**, no matter how many exponential arguments occur. If the arguments move on a curve, or if they move on a surface and all the dimension bounds for $0 < r < n$ are strict, then these pairs are Zariski dense in $V$: they avoid any prescribed proper algebraic subset of the full space of allowed pairs.

This is a case of [Zilber’s exponential-algebraic closedness conjecture](https://arxiv.org/pdf/2105.12679#page=2). Solvability for two arguments was already known. The bound here is on the **dimension of the argument set**, not its number of coordinates. The proof also answers the unprojected density question for [Mantova and Masser’s example (1.13)](https://arxiv.org/pdf/2303.05592#page=6): on $z^9+w^9=1$ with $e^z+e^w=1$, no nonzero polynomial in $z,e^z$ vanishes on all solutions.

## Theorem 2: a fourfold with three-dimensional additive image (unconditional)

Let $V$ be a closed irreducible free strictly rotund variety of dimension four in $(\mathbb{G}_a\times\mathbb{G}_m)^4$ over $\mathbb C$, and suppose its additive image closure has dimension three. The points of $V$ that are smooth on $V$ and meet the graph of complex exponentiation transversely are Zariski dense in the full variety of pairs. Here **strictly rotund** means the row-space dimension bounds are strict for $0<r<4$.

The generic torus fiber is a curve. A cylinder over a plane curve is treated separately when the additive image is invariant along the kernel of the characters algebraic over the additive function field. Outside that case, the paper constructs a regular chart at infinity and lifts on the actual relative torus curve. Its quantitative corollary counts a selected family on those noncylindrical charts only. It does not count all solutions or give a common asymptotic for both branches.

## Theorem 2A: the equality cases (conditional existence)

Assume the local numerical hypothesis L3: every finite starting tuple extends to one over which each further rational-rank increment of at most three contributes at least that much transcendence degree for the arguments and their exponentials. Under L3, every closed irreducible free rotund fourfold in $(\mathbb{G}_a\times\mathbb{G}_m)^4$ with three-dimensional additive image closure has an exponential point. Strict rotundity is not required. Theorem 2A does not assert density or transversality in the equality cases.

[Checked Lean partial toward Theorem 2A](lean/preserved-codex/theorem-2a-endpoint-torsion/README.md): algebraic-endpoint reduction and separated torsion tests under their stated hypotheses. This is not a verification of L3 or of Theorem 2A.

## Rank-five companion (conditional)

[Strong exponential-algebraic closedness through rank five](strong-eac-rank-five/README.md) proves a broader generic-existence conclusion under the numerical complex Schanuel inequality, with the supporting proof sources included. Combined with unconditional Theorem 2, it recovers the qualitative conclusion of Theorem K.1 under Schanuel: smooth transverse generic exponential points are Zariski dense in the strictly rotund cylinder. Theorem K.1 retains its direct proof, and the unconditional results in this paper are unchanged. The companion is not Lean-formalized.

## Theorem K.1: generic exponential points in the strictly rotund cylinder

Assuming the numerical complex Schanuel inequality, for each field of definition of finite transcendence degree, a strictly rotund fourfold in the cylindrical case of Appendix A has a Zariski-dense set of smooth transverse exponential points generic over that field. Here the additive image has dimension three, the space of torus characters algebraic over its function field has rank two, and the corresponding annihilator acts by additive translations on the image. The proof confines the nongeneric points on one open set to a single finite-dimensional rational span and compares its counting bound with the zeros on the same moving cover used in Appendix A.

## Proof and scope

For Theorem 1, some arguments may grow much faster than others at infinity. The proof finds a region where the leading exponential terms balance, allowing ties on the boundary. When there is one growth scale, it matches the phases along a single path. At two different scales, it counts zeros on moving curves and shows that an unwanted algebraic condition cannot absorb them all.

Theorem 1 uses [Ax’s differential theorem](https://doi.org/10.2307/1970774), not the numerical Schanuel conjecture. Theorem 2 is also unconditional. Theorem 2A is conditional on L3 and concerns only the stated fourfolds. Theorem K.1 is a strong exponential-algebraic closedness result only for the strictly rotund cylindrical class and explicitly uses the numerical complex Schanuel inequality. It does not extend to arbitrary varieties of additive image dimension three.

## Status and reproduction

The [existence proof](lean/EACSurfaceExistence16.lean) verifies **Theorem 1(i)**: every closed irreducible free rotund variety in positive ambient dimension whose additive projection has dimension at most two contains a point on the graph of complex exponentiation. Separately, the [density proof](lean/EACStrictSurfaceDensity.lean#L89) verifies the **strictly rotund additive-dimension-two case of Theorem 1(ii)**. Its [paired avoidance form](lean/EACStrictSurfaceDensity.lean#L103) produces an exponential point outside every prescribed proper closed algebraic subset. The separate [curve proof](lean/EACCurveDensity.lean#L10) checks the **additive-dimension-one case of Theorem 1(ii)** for free rotund varieties without requiring strictness. These checks do not cover Theorems 2 and 2A, the noncylindrical count or Theorem K.1.

Stock Lean 4.35.0 accepted the headline theorem. Its [axiom report](lean/verification/EACSurfaceExistence16-stock.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. An [independent replay](lean/verification/replay43/receipt.json) checked all 101,057 reachable declarations in a fresh stock kernel at trust level zero. This historical existence replay was not a cold source build. The strict-surface case separately passed the [source build and fresh stock-kernel replay](lean/verification/strict-surface-density/receipt.json), with 101,068 reachable declarations and the same three axioms. The [curve replay](lean/verification/curve-density/receipt.json) independently checked 101,097 declarations at trust level zero in its original source-built checkout. The two density receipts are for separate checked builds, not for a combined replay. These are local checks, not hosted Palomar results. See the [Lean project](lean/) for the pinned dependencies, build commands and historical Pass 13 materials. An OpenAI language model developed the arguments and drafted the note; the Lean proof was also AI-assisted.

### Rebuild the written note

To rebuild the written note with TeX Live, run:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode exponential-algebraic-closedness-surfaces.tex
```

