# Borel hyperfiniteness for nilpotent-by-polycyclic groups

Lean formalization of [Theorem A.1.3 in *Invariants and Universality*](../../Invariants-and-Universality.pdf#page=419). Every Borel action of a countable group with a nilpotent normal subgroup and polycyclic quotient has a hyperfinite orbit relation on a standard Borel space. The kernel need not be finitely generated, the action need not be free, and the conclusion holds for every pair of points, not just off an exceptional set.

The counted declaration is [`Weiss.nilpotent_by_cyclic_series`](Lean/CyclicSeries.lean#L57). It takes an actual finite subnormal series with cyclic factors in the quotient. [`Weiss.nilpotent_by_polycyclic`](Lean/NilpotentByPolycyclic.lean#L27) presents the same result using solvability and finite generation of every subgroup of the quotient. This is the monograph's A.1.3 formalization, listed in the [coverage index](../Recent-coverage.md). It adds one Edition X result to the coverage tally; no earlier assignment or proof is changed.

## Reproduce the check

Use Python 3.9+, Git, and Lake for Lean 4.35.0 (Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). The [public upstream](https://github.com/shalunov/math/tree/8bfe47279b761996a07dea4f908282d5d6e80782/borel-hyperfiniteness) lockfile pins Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. From this directory, use a separate upstream checkout:

```sh
upstream=$(mktemp -d)
git clone --no-checkout https://github.com/shalunov/math.git "$upstream"
git -C "$upstream" checkout --detach 8bfe47279b761996a07dea4f908282d5d6e80782
python3 Lean/check.py "$upstream/borel-hyperfiniteness"
python3 Lean/check.py "$upstream/borel-hyperfiniteness" --replay
```

The [upstream checksum list](Lean/upstream.sha256) pins six imported upstream Lean files plus the three Lake/toolchain files. The checker re-elaborates the exact six upstream and twelve local production modules, with warnings treated as errors on local source, and runs the [source audit](Lean/Audit.lean). The upstream Clusters module has three pre-existing unused-section-variable warnings. The build imports neither `Challenge` nor `Solution`, and the export does not depend on the earlier final nilpotent-quotient theorem. This public reproduction script retains the original theorem-only check path and omits the unrelated example option.

The original two-theorem export matched the verified source replay byte-for-byte (SHA-256 `424233dacaad48fa68d9cd516b86e15621f6ea8407a87e8eae87d74bde50641e`). The recorded export used only `propext`, `Classical.choice`, and `Quot.sound` and was accepted by direct `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, and `con-ron` runs. Replay requires those executables in the toolchain. The nested sandbox of `lake check --paranoid` was not available in the original environment; the direct checker runs are what is reported here.

The [earlier theorem's Palomar v1 entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000296&version=1) covers a finitely generated nilpotent quotient, not this theorem. The upstream stabilizer adaptation is credited in [UPSTREAM-NOTICE](UPSTREAM-NOTICE); the public [upstream project](https://github.com/shalunov/math/tree/8bfe47279b761996a07dea4f908282d5d6e80782/borel-hyperfiniteness) carries the full attribution. [Apache License 2.0](LICENSE).
