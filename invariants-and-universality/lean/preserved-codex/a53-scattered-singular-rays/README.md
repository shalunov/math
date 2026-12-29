# Edition XII A.5.3 · Hyperfiniteness for scattered singular rays

Import `G53Main` from `src`. The principal result is `G53.appendix_A_5_3`. The single replay root `G53.appendix_A_5_3_complete` also includes the printed auxiliary criterion, scattered layers, countable closed paths, invariant Borel restrictions, the quantitative active-section estimate and scope checks. See [the statement comparison](STATEMENT.md), [the argument](PROOF.md) and [the independent Lean client](checks/Contract.lean).

The directory preserves all Lean sources and the standalone checks for this result. No generated objects or proof exports are required as inputs.

## Inputs

| Source | Immutable identification |
|---|---|
| Edition XII | [Printed theorem and auxiliary criterion](https://github.com/shalunov/math/blob/8d89de68c1fe265efa4cdac4fe6dbd0b088c3adc/invariants-and-universality/Source/edition-xii-grigorchuk.tex), Git blob `a2430087e2f1a361f9d95369253fb4df1819b181`, SHA-256 `6ef3386bb7553cfb5af9da6b17b6201b311ac2bba9491d94873eb96ea1aa8049` |
| Public reuse | [BorelProof.Exhaustion](https://github.com/shalunov/math/blob/8d89de68c1fe265efa4cdac4fe6dbd0b088c3adc/borel-hyperfiniteness/BorelProof/Exhaustion.lean), copied unchanged, SHA-256 `5cc62191d30a90b39d7b884d8b1483273027b3524435d4252e2a0a776424f50b`. See LICENSE and NOTICE for that source. |
| Lean | 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine revisions in [pins.tsv](pins.tsv) match the [Edition XII manifest](https://github.com/shalunov/math/blob/8d89de68c1fe265efa4cdac4fe6dbd0b088c3adc/invariants-and-universality/lean/lake-manifest.json). |

The printed theorem is the statement of record. The checker reads neither document and does not follow a moving branch. The 21 new G53 modules and the one reused module are listed in [build order](build-order.txt) with [direct dependencies](imports.tsv) and [source hashes](sources.sha256). In a one-import client, Lean reports 3,584 modules including the root. The two sorted files in `evidence` list all of them.

## Reproduction

From this directory, put the pinned Lean release on PATH. Supply a built Mathlib checkout with its usual `.lake/packages` layout and the revisions in `pins.tsv`. Use a new output path.

```bash
python3 check.py --mathlib /path/to/mathlib4 --work /path/to/fresh-output --six
```

The default without `--six` runs the strict build, independent statement client, named module replay, axiom inventory and physical import comparison. With `--six` it also exports the single combined root and invokes the six proof checkers in the pinned distribution. The shell and Python scripts may be called with the interpreters shown, independent of executable bits. The checks need no network connection or repository write.

The strict compiler flags are `--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`. To reuse an existing monograph workspace, make the listed source directory visible as a Lean source root and compile its build order. If the exact BorelProof.Exhaustion module is already provided, use that single copy. The code does not import an unproved hyperfiniteness assertion about the group.

## Evidence

* [Strict build and client](evidence/strict.log) includes thirteen axiom reports and a named `leanchecker --verbose G53Main` replay.
* [Combined proof export and replay](evidence/export.log) records the reduction checks and results of leanchecker, leanchecker-paranoid, lean4lean, nanoda_bin, con-leche and con-ron on the same bytes. The recorded export is 87,596,488 bytes, SHA-256 `a63fb0ae770f69a1e0c6f45bf87f85c8f8159b122cf898db1149a8685fe612dd`. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. The checker inspects the export again on each fresh run.
* [Executable hashes](evidence/binaries.sha256) identify the tool binaries used.
* [Client run](evidence/client.log) records a separate clean rebuild through `check.py`. The export replay was also run directly via `checks/export.py` against the first strict build.

This is a checked Lean formalization of the printed scoped theorem, not a hosted registry verdict or a claim about all Grigorchuk actions.
