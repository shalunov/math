# EAC Lean checkpoint

This is the **unfinished Pass 13** Lean development for the [additive-surfaces research note](../README.md), not an end-to-end proof of result (i). The source includes the original dependency chain through Pass 13. No compiled binaries or third-party caches are included.

## Replay from source

Use Linux x86-64, Git, Bash, Python 3 and [elan](https://github.com/leanprover/elan). From the repository root:

```sh
cd exponential-algebraic-closedness-surfaces/lean
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
bash replay.sh
```

The pinned versions are Lean v4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; `lake-manifest.json` pins the remaining dependencies. Do not run `lake update` to change these pins. The cache command downloads third-party objects and uses several GiB. If some Mathlib objects are not cached, the source build will compile the required pinned modules. Expect the initial build to take longer than a replay against a warm cache.

The script rebuilds `Frontier13` and its imports, checks dependency revisions, prints the audited statement types, runs the Pass 13 axiom audit and replays the Pass 13 constant table with the stock kernel at trust level zero. Success ends with `Joint kernel replay passed`. The expected audit contains only `propext`, `Classical.choice` and `Quot.sound`; see the [archived audit output](verification/axioms13.log). Compilation of earlier modules is part of the source build; the separate joint replay is specifically for the Pass 13 increment.

## Checked scope

- [Frontier13.lean](Frontier13.lean) exposes the exact conditional theorem `conditional13`. Its conclusion is the unchanged `EAC.ResultI.Target`.
- Uniform semialgebraic curve charts, differential residues, polynomial sign sums, and the reduction of the remaining chart input to parameter dimension at least two are checked.
- `HigherInput`, `RelativeComponents`, and `StrictGeometry` remain open inputs to that conditional theorem. The first surface chart obligation is [shown separately](verification/SurfaceGap13.lean.txt); diagnostic goal files are **not** compiled by the replay.

The proof sources are unchanged from the checked checkpoint (original archive SHA-256 `bf37837d4739fdfa1008d710b3f35c3b6476c728691b5eb0d3fa3e9a5d211a6e`). The flat Lake package and replay instructions make that checkpoint available as source without publishing the nested binary archives.

