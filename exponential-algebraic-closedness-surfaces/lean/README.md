# Exponential-algebraic closedness: existence over additive surfaces

[The original statement](Solution.lean) is `EAC.ExistenceTarget`. [The proof](EACSurfaceExistence16.lean) exports `EAC.surface_exponential_algebraic_closedness : EAC.ExistenceTarget`. In any positive ambient dimension, a closed irreducible free rotund variety whose additive projection has dimension at most two meets the graph of coordinatewise complex exponentiation. This is [the paper](../README.md)’s Theorem 1(i) only. It does not cover the separate density assertions, Theorem 2, or the noncylindrical quantitative refinement.

## Build from source

From the repository root, with Git and [elan](https://github.com/leanprover/elan):

```sh
cd exponential-algebraic-closedness-surfaces/lean
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
lake build EACSurfaceExistence16
```

Use this project directory, not the repository root: its [toolchain](lean-toolchain) pins Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Its [manifest](lake-manifest.json) pins Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies. No `lake update` is needed. The unqualified cache command downloads the entire Mathlib cache; allow substantial disk space. No third-party checkout, binary proof object or cache is committed here.

The [source manifest](verification/EACSurfaceExistence16.sources.sha256) covers the 2,628 project modules reachable from the headline. Verify their bytes on Linux with `sha256sum -c verification/EACSurfaceExistence16.sources.sha256` from this directory. [The original stock Lean axiom report](verification/EACSurfaceExistence16-stock.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. An [independent stock Lean replay](verification/replay43/receipt.json) checked 101,057 reachable declarations from 4,910 owner modules in a fresh kernel at trust level zero, with precisely these three axioms. [Replay transcript](verification/replay43/EACIndependentReplay43-result.log) · [checker source](verification/replay43/EACIndependentReplay43.lean).

After building the headline from this directory, the reproduction command is:

```sh
bash verification/replay43/EACIndependentReplay43.sh
```

The script reads Lake’s compiled-module search path without invoking `lake env` with a child process. This avoids Linux’s per-variable limit when Lake’s source search path is large.

The recorded run checked the original compiled bodies; it does not certify a fresh source build from this checkout or constitute a Palomar hosted verdict.

## Historical checkpoint

The earlier [conditional theorem](Frontier13.lean), [audit output](verification/axioms13.log) and `bash replay.sh` are preserved. The script builds and audits Pass 13; it is **not** the verifier for the final headline. The AI-assisted final development builds on these sources in place, without a second copy.
