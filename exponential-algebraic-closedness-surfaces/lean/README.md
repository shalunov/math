# Exponential-algebraic closedness: Lean verification

[The original statement](Solution.lean) is `EAC.ExistenceTarget`. [The existence proof](EACSurfaceExistence16.lean) verifies [the paper](../README.md)’s Theorem 1(i): in any positive ambient dimension, a closed irreducible free rotund variety with additive projection of dimension at most two meets the coordinatewise complex exponential graph.

[Strict-surface density](EACStrictSurfaceDensity.lean#L89) verifies the separate strictly rotund additive-dimension-two case of Theorem 1(ii), including [avoidance of any proper closed algebraic subset](EACStrictSurfaceDensity.lean#L103). The curve case, Theorems 2, 2A and K.1, and the noncylindrical quantitative refinement are not verified by these proofs.

## Build from source

From the repository root, with Git and [elan](https://github.com/leanprover/elan):

```sh
cd exponential-algebraic-closedness-surfaces/lean
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
lake build
```

Use this project directory, not the repository root: its [toolchain](lean-toolchain) pins Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Its [manifest](lake-manifest.json) pins Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies. No `lake update` is needed. The unqualified cache command downloads the entire Mathlib cache; allow substantial disk space. No third-party checkout, binary proof object or cache is committed here.

The [original source manifest](verification/EACSurfaceExistence16.sources.sha256) covers the exact 2,628-source historical existence checkpoint. Run `sha256sum -c verification/EACSurfaceExistence16.sources.sha256` on its [pinned pre-density checkout](https://github.com/shalunov/math/tree/680b1a62a8d55fb6b55cea3e49d5fc6394753e71/exponential-algebraic-closedness-surfaces/lean); the current proof sources include two backward-compatible generalizations. [The original stock Lean axiom report](verification/EACSurfaceExistence16-stock.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. An [independent stock Lean replay](verification/replay43/receipt.json) checked 101,057 reachable declarations from 4,910 owner modules in a fresh kernel at trust level zero, with precisely these three axioms. [Replay transcript](verification/replay43/EACIndependentReplay43-result.log) · [checker source](verification/replay43/EACIndependentReplay43.lean).

After building the headline from this directory, the reproduction command is:

```sh
bash verification/replay43/EACIndependentReplay43.sh
```

The script reads Lake’s compiled-module search path without invoking `lake env` with a child process. This avoids Linux’s per-variable limit when Lake’s source search path is large.

That recorded existence replay checked the historical compiled bodies. The [strict-surface verification receipt](verification/strict-surface-density/receipt.json) records a separate successful source build and fresh stock-kernel replay at trust zero. It checked 101,068 reachable declarations using only `propext`, `Classical.choice` and `Quot.sound`. With the current targets built, reproduce that replay from this directory:

```sh
bash verification/strict-surface-density/replay.sh surface
```

These are local Lean checks, not hosted Palomar verdicts.

## Historical checkpoint

The earlier [conditional theorem](Frontier13.lean), [audit output](verification/axioms13.log) and `bash replay.sh` are preserved. The script builds and audits Pass 13; it is **not** the verifier for the final headline. The AI-assisted final development builds on these sources in place, without a second copy.
