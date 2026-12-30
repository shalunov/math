# Lean formalization of all numbered results

Use the [numbered-result proof index](Recent-coverage.md) to find the Lean statements and replay instructions for the [monograph](../Invariants-and-Universality.pdf). Proofs are organized into independently replayable groups and standalone source packages; there is no single replay command for the entire monograph. The table below describes selected groups. Numbered-result coverage is distinct from verification of every unnumbered passage or Palomar registration.

| Source | Checked scope |
| --- | --- |
| [Valency](valency/) | The exact valency-preserving host-family count at ℵω for every bound ρ on components containing infinitely many finite-valency vertices in the subgraph on vertices of at most countable ambient valency, with matching upper and arbitrary-host lower bounds. Induced embeddings preserve actual ambient valency. |
| [Sparse graphs](sparse/) | Theorem 17.4.6 (induced and isometric sparse host numbers), Lemma 17.5.1 (strong local reflection), Theorem 17.5.2 (two positions, including the exact consecutive-layer reduction), and Lemma 17.5.3 (colored hosts with prescribed caps). Also includes Theorem 17.4.2, Corollary 17.4.3, and Theorem 17.4.4 (branch menus, bounded blocks, and whole neighborhoods). See [exact statements and replay](sparse/#chapter-17). |
| [Measure extensions](measure/) | Signed decoders and band correspondence, compact Radon extreme lifts preserving the whole measure algebra, carrier-maximizing lifts, representation of finite positive charges, and raw countable-additivity tests. Also includes Theorem 11.7.2 (σ-join): all three equivalent conditions and the generation conclusion in the book’s Stone model. The separate signed-charge variation isometry is not formalized here. |
| [Transport](transport/) | Theorem 13.4.1, including outer schedules and the inner bounded Borel Kellerer dual; smooth agreement tests and continuous marginal potentials, with separate nonsmooth counterexamples for failed attainment and an ordinary price gap. |
| [Transport endpoints](transport-endpoints/) | Full Theorems 13.3.2 (Borel tests) and 14.4.1 (deterministic versus randomized one-target gap and attainment). |
| [Borel relations](marked/) | Harrington–Kechris–Louveau and Dougherty–Jackson–Kechris components, the marked-roster obstruction, both E₃ and EΠ examples with exact E₀ whole-fiber degree, and associated rank and product results. |

## Replay

Use stock Lean **4.35.0**. The committed Lake manifest pins Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679` and fixes all inherited packages.
From this directory use `bash replay.sh measure`, `bash replay.sh valency`,
`bash replay.sh sparse`, `bash replay.sh marked`, or `bash replay.sh transport` to check a source lane.
For the two transport endpoints, use the [separate replay commands](transport-endpoints/#source-replay).
Allow at least 128 MiB of free project-output space for the sparse source replay, in addition to the stock libraries. Build lanes separately: some intentionally use the same Lean module names with different purposes.
The initial dependency/cache installation needs a network connection and additional disk space.
If reusing an existing checkout, `IU_MATHLIB_LEAN_PATH` may be set to its exact pinned,
prebuilt Lean library paths instead.

Each lane has a topological source build order. The proofs or audit modules print their axiom dependencies.
The selected audited endpoints use only `propext`, `Classical.choice`, and `Quot.sound`.
The independent marked-endpoint replay is distinct from local elaboration checks in other lanes.
A successful local source check is not an official export/Comparator result.
Third-party code notices and proof provenance are included alongside the relevant sources.

[Numbered-result proof index](Recent-coverage.md) · [Supplementary proof components](Supplementary-components.md).
