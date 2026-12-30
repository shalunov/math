# When a cardinal gap forces a cofinality test for countably complete Boolean algebras

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000014.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000014&version=1)

Fix a singular cardinal κ below the first measurable cardinal. If
κ < 2^{<κ} < 2^κ, a countably complete Boolean algebra of size 2^{<κ}
with only principal countably complete ultrafilters exists **exactly when
κ has uncountable cofinality**.

- **Countable cofinality:** the countable power of 2^{<κ} is 2^κ.
  Comfort and Hager proved that the cardinality of an infinite countably
  complete Boolean algebra is fixed by countable exponentiation. Thus there
  cannot be a countably complete Boolean algebra of size 2^{<κ} in this case,
  even before imposing any condition on its ultrafilters.
- **Uncountable cofinality:** take blocks whose sizes are cofinal in κ.
  Generate a σ-algebra from all unions of whole blocks and all subsets of each
  block. The countable-power fixed point shows the algebra has the required
  cardinality. The below-first-measurable assumption forces a countably
  complete ultrafilter to pick first a block and then one point.

The Lean development proves, rather than assumes, [Comfort and Hager's
Theorem 2](https://msp.org/pjm/1972/40-3/pjm-v40-n3-p03-s.pdf).
The pointwise criterion addresses [Ioannis Souldatos's
question](https://mathoverflow.net/questions/411865); it does not assert that
a cardinal satisfying the two strict inequalities exists or prove its
absence at countable cofinality. No forcing claim is part of the package.

[Challenge.lean](Challenge.lean) exposes the exact two results and definitions.
[Solution.lean](Solution.lean) supplies both proofs. Build from this directory:

```sh
lake exe cache get
lake build Challenge Solution
```

Target: Lean and Mathlib `v4.35.0`. Both packaged modules replay on
`v4.33.1`; both Solution theorems use only `propext`, `Classical.choice`
and `Quot.sound`. The historical citation tag `v2026.12.13.1` predates compatibility changes. [PALOMAR-2026-12-16-000014 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000014&version=1) records verification of [commit `5d7bbf0`](https://github.com/shalunov/math/tree/5d7bbf03179be2c951f33814449e92e3f5ecb0a5/boolean-algebra-cofinality) on Lean `v4.35.0-rc2`. The current `v4.35.0` package retains the same Challenge and Comparator, but adapts the cofinal-block proof and updates the dependency pins; the registration is for the earlier immutable revision.
See [CITATION.bib](CITATION.bib), [NOTICE](NOTICE), and the repository's
[Apache 2.0 license](../LICENSE).
