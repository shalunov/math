# No generic parametrized planar embedding of the pseudo-arc

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000016.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000016&version=1)

The space of planar embeddings of the pseudo-arc carries the compact-open topology. The plane's homeomorphisms act by postcomposition. We disprove the existence of a comeager orbit for this action, answering Benjamin Vejnar's [parametrized embedding question](https://mathoverflow.net/questions/495605/generic-embedding-of-the-pseudoarc-in-the-plane). This does not address a hyperspace of unparametrized images, or assert that every orbit is meagre.

If an orbit were comeager, precomposing by any self-homeomorphism of the pseudo-arc would give another comeager orbit. The nonempty space of embeddings is a Baire space, so these two comeager sets meet, so the self-homeomorphism would extend to the plane. Homogeneity would then carry an accessible point to every other point of the image. This contradicts the classical accessibility obstruction for a planar indecomposable continuum. Lean verifies the inverse-limit model, pointed homogeneity argument and accessibility estimate in the proof.

`Challenge.lean` states the negation of the precise, universally quantified [Left to Solve statement](https://lefttosolve.com/p/mo-495605): not every nondegenerate chainable hereditarily indecomposable compact metric continuum admits a comeager orbit of planar embeddings. `Solution.lean` disproves that universal claim using a constructed inverse-limit model, without importing the challenge. By the classical uniqueness of the pseudo-arc up to homeomorphism, the conclusion applies to the pseudo-arc independently of the chosen model (precomposition by a homeomorphism identifies the embedding spaces and their ambient orbits). The exact upstream disproof is [merged PR #209487](https://github.com/lefttosolve2/open-math-agents/pull/209487); the project reports the proof accepted and independent statement review pending. No priority beyond that provenance is claimed.

## Build and cite

Run `lake exe cache get` and `lake build` with the pinned Lean toolchain. Palomar runs Comparator on `OMA.disproof`. See [CITATION.bib](CITATION.bib) and [NOTICE](NOTICE). Apache-2.0; the parent repository holds the full license. AI assistance and source credits are recorded in [formalization.yaml](formalization.yaml).

**Validation:** The standalone modules replayed on Lean 4.33.1, and
`#print axioms OMA.disproof` reported only `propext`, `Classical.choice`,
and `Quot.sound`. The historical citation tag `v2026.12.13.1` predates compatibility changes. [PALOMAR-2026-12-16-000016 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000016&version=1) records verification of [commit `5d7bbf0`](https://github.com/shalunov/math/tree/5d7bbf03179be2c951f33814449e92e3f5ecb0a5/pseudoarc-planar-orbit) on Lean `v4.35.0-rc2`. The current `v4.35.0` package retains the registered Challenge, Solution and Comparator bytes, but the toolchain and dependency pins have since changed.
