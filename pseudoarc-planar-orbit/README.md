# No generic parametrized planar embedding of the pseudo-arc

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000016.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000016&version=1)

The space of planar embeddings of the pseudo-arc carries the compact-open topology. The plane's homeomorphisms act by postcomposition. We disprove the existence of a comeager orbit for this action, answering Benjamin Vejnar's [parametrized embedding question](https://mathoverflow.net/questions/495605/generic-embedding-of-the-pseudoarc-in-the-plane). This does not address a hyperspace of unparametrized images, or assert that every orbit is meagre.

If an orbit were comeager, precomposing by any self-homeomorphism of the pseudo-arc would give another comeager orbit. The Baire property makes these two orbits meet, so the self-homeomorphism would extend to the plane. Homogeneity would then carry an accessible point to every other point of the image. This contradicts the classical accessibility obstruction for a planar indecomposable continuum. Lean verifies the inverse-limit model, pointed homogeneity argument and accessibility estimate in the proof.

`Challenge.lean` states the negation of the precise, universally quantified [Left to Solve statement](https://lefttosolve.com/p/mo-495605). `Solution.lean` proves it without importing the challenge. The exact upstream disproof is [merged PR #209487](https://github.com/lefttosolve2/open-math-agents/pull/209487); the project reports the proof accepted and independent statement review pending. No priority beyond that provenance is claimed.

## Build and cite

Run `lake exe cache get` and `lake build` with the pinned Lean toolchain. Palomar runs Comparator on `OMA.disproof`. See [CITATION.bib](CITATION.bib) and [NOTICE](NOTICE). Apache-2.0; the parent repository holds the full license. AI assistance and source credits are recorded in [formalization.yaml](formalization.yaml).

**Validation:** The standalone modules replayed on Lean 4.33.1, and
`#print axioms OMA.disproof` reported only `propext`, `Classical.choice`,
and `Quot.sound`. The pinned registry snapshot subsequently passed verification and is registered as [PALOMAR-2026-12-16-000016 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000016&version=1).
