# Lean formalization of all numbered results

This source tree contains checked proofs for **[433 of 433 numbered results](Recent-coverage.md)** in the [monograph](../Invariants-and-Universality.pdf). The [complete §13.B.2](preserved-codex/13b2-positive-borel/src/B2OwnUnpadMain.lean) completes numbered-result coverage. The [complete Borel-lift and arbitrary-map AD+DC proof](preserved-codex/a45-first-jump/README.md) of A.4.5 is available. The table below describes selected replay projects, not the full coverage ledger. The [original checked snapshot](https://github.com/shalunov/math/tree/8b49197a581e31377c7a8b7df946a8bd8f20e68a/invariants-and-universality/lean) remains available for reproduction. This is complete numbered-result coverage, not verification of every unnumbered passage or a Palomar submission or registration.

| Source | Checked scope |
| --- | --- |
| [Valency](valency/) | The exact `Wρ` host-family count at ℵω for every exception budget, with matching upper and arbitrary-host lower bounds. Induced embeddings preserve actual ambient valency. |
| [Sparse graphs](sparse/) | Theorem 17.4.6 (induced and isometric sparse host numbers), Lemma 17.5.1 (strong local reflection), Theorem 17.5.2 (two positions, including the exact consecutive-layer reduction), and Lemma 17.5.3 (colored hosts with prescribed caps). Also includes Theorem 17.4.2, Corollary 17.4.3, and Theorem 17.4.4 (branch menus, bounded blocks, and whole neighborhoods). See [exact statements and replay](sparse/#chapter-17). |
| [Measure extensions](measure/) | Signed decoders and band correspondence, compact Radon extreme lifts preserving the whole measure algebra, carrier-maximizing lifts, representation of finite positive charges, and raw countable-additivity tests. Also includes Theorem 11.7.2 (σ-join, Edition XIII printed p. 203): all three equivalent conditions and the generation conclusion in the book’s Stone model. The separate signed-charge variation isometry is not formalized here. |
| [Transport](transport/) | Theorem 13.4.1, including outer schedules and the inner bounded Borel Kellerer dual; smooth agreement tests and continuous marginal potentials, with separate nonsmooth counterexamples for failed attainment and an ordinary price gap. |
| [Transport endpoints](transport-endpoints/) | Full Theorems 13.3.2 (Borel tests, Edition XIII printed p. 250) and 14.4.1 (deterministic versus randomized one-target gap and attainment, Edition XIII printed p. 276). |
| [Borel relations](marked/) | HKL and DJK components, the marked-roster obstruction, both E₃ and EΠ examples with exact E₀ whole-fiber degree, and associated rank and product results. |

## Replay

Use stock Lean **4.35.0**. The committed Lake manifest pins Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679` and fixes all inherited packages.
From this directory use `bash replay.sh measure`, `bash replay.sh valency`,
`bash replay.sh sparse`, `bash replay.sh marked`, or `bash replay.sh transport` to check a source lane.
For the two new transport endpoints, use the [separate replay commands](transport-endpoints/#source-replay).
Allow at least 128 MiB of free project-output space for the sparse source replay, in addition to the stock libraries. Build lanes separately: some intentionally use the same Lean module names with different purposes.
The initial dependency/cache installation needs a network connection and additional disk space.
If reusing an existing checkout, `IU_MATHLIB_LEAN_PATH` may be set to its exact pinned,
prebuilt Lean library paths instead.

Each lane has a topological source build order. The proofs or audit modules print their axiom dependencies.
The selected audited endpoints use only `propext`, `Classical.choice`, and `Quot.sound`.
The independent marked-endpoint replay is distinct from local elaboration checks in other lanes.
A successful local source check is not an official export/Comparator result.
This snapshot adds no CI dispatch or public-registry action.
Third-party code notices and proof provenance are included alongside the relevant sources.

[New checked results and replay lanes](Recent-coverage.md).
