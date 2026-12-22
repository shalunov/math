# Partial Lean formalization

This source snapshot checks portions of the published [395-page monograph](https://github.com/shalunov/math/blob/8b49197a581e31377c7a8b7df946a8bd8f20e68a/invariants-and-universality/Invariants-and-Universality-VII.pdf) at [commit 1621996](https://github.com/shalunov/math/tree/1621996e10de8a2503cd8b990e4a54b1fd83e6bc/invariants-and-universality). It is **not** a formalization of the whole book, a verification of the later written results, or a Palomar submission or registration.

| Source | Checked scope |
| --- | --- |
| [Valency](valency/) | The exact `Wρ` host-family count at ℵω for every exception budget, with matching upper and arbitrary-host lower bounds. Induced embeddings preserve actual ambient valency. |
| [Sparse graphs](sparse/) | Root calculation and the sparse external isometric upper construction. Ordinary maximal blocks and bridges determine the incidence presentation; unfolding and uniform subdivision preserve exact valencies. Does not establish the internal same-class host bound. |
| [Measure extensions](measure/) | Signed decoders and band correspondence, compact Radon extreme lifts preserving the whole measure algebra, carrier-maximizing lifts, representation of finite positive charges, and raw countable-additivity tests. Only scoped directions and supporting lemmas of the full σ-join theorem are included. |
| [Transport](transport/) | Theorem 13.4.1, including outer schedules and the inner bounded Borel Kellerer dual; smooth agreement tests and continuous marginal potentials, with separate nonsmooth counterexamples for failed attainment and an ordinary price gap. |
| [Borel relations](marked/) | HKL and DJK components, the marked-roster obstruction, both E₃ and EΠ examples with exact E₀ whole-fiber degree, and associated rank and product results. |

## Replay

Use stock Lean **4.35.0**. The committed Lake manifest pins Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679` and fixes all inherited packages.
From this directory use `bash replay.sh measure`, `bash replay.sh valency`,
`bash replay.sh sparse`, `bash replay.sh marked`, or `bash replay.sh transport` to check a source lane.
Build lanes separately: some intentionally use the same Lean module names with different purposes.
The initial dependency/cache installation needs a network connection and additional disk space.
If reusing an existing checkout, `IU_MATHLIB_LEAN_PATH` may be set to its exact pinned,
prebuilt Lean library paths instead.

Each lane has a topological source build order. The proofs or audit modules print their axiom dependencies.
The selected audited endpoints use only `propext`, `Classical.choice`, and `Quot.sound`.
The independent marked-endpoint replay is distinct from local elaboration checks in other lanes.
A successful local source check is not an official export/Comparator result.
This snapshot adds no CI dispatch or public-registry action.
Third-party code notices and proof provenance are included alongside the relevant sources.
