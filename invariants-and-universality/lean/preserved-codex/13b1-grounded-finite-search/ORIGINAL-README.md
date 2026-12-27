# §13.B.1 · The finite failure tree in the given ground

**Scoped Lean proof at [line 3436](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L3436).** This delta adds 17 source modules and 86 theorems under `IU13B.Search`. The numbered theorem remains open.

[Proof map and limits](CROSSWALK.md) · [Main theorems](src/IU13BTGroundTree.lean) · [Printed types and axiom reports](logs/axioms.log)

## Result

`search_tree` constructs a set of finite coded words in M from the actual assignment and serial tape. It checks that every initial segment belongs and proves that the existence of an M-coded infinite path is equivalent to the failure of `Factor.Safe M a Y`. `certificate_iff` gives finite witnesses in both directions of the incompatibility test. `stage_search` applies the result to the original antichain through the checked `Factor.maximal`. The old path criterion does not exclude new inputs or labels in an outer universe.

## Source custody and dependency order

The unchanged base is `IU13B1-internal-tables-Lean435.zip`, 452291 bytes, SHA-256 `7a05a44bca7636b5fbdaa831b72e2647714f4037a749e90d3e81ea63bc5d9292`. It remains a separate required provider. [The comparison log](logs/provider.log) records equality of all 202 base files, including the original manifests and receipts. [Provider object identities](logs/providers.tsv) record the binaries used on this machine. This delta distributes only the new sources and verification material.

The first 113 entries of [complete-closure.tsv](complete-closure.tsv) resolve against the extracted base root. The next 17 resolve against this directory. Each entry has the exact module name, local path, byte count, SHA-256, Git blob and applicable public revision and repository path. A dash denotes an unpublished source. [order](order) gives the combined import order, [modules](modules) the new order, [all-imports.tsv](all-imports.tsv) every import statement including meta imports, and [all-stock-roots](all-stock-roots) the direct stock dependencies. The new root is `IU13BTGroundTree`. The sole direct base import is `IU13BWitnessBridge` in `IU13BTBasics`.

## Verification

The toolchain is Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. See [toolchain](logs/toolchain.log) and [Mathlib manifest](mathlib-manifest.json). The [strict build](logs/strict.log) uses trust level zero with implicit variables disabled and warnings as errors. [Object comparison](logs/object-comparison.log) compares the fresh build against the development build. [Named checks](logs/named.log) run the stock leanchecker separately for each new module. [Audit](Audit.lean) requests individual axiom reports. [KernelCheck](KernelCheck.lean) checks all 86 theorem roots in a fresh empty kernel, including their transitive dependencies, and verifies the resulting types. Its [kernel receipt](logs/kernel.log) is independent of [the axiom audit](logs/audit.log). Only propext, Classical.choice and Quot.sound are allowed.

To verify in a fresh extraction use absolute stock paths in LEAN_PATH and LEAN_SRC_PATH, the unchanged base release as BASE, and the colon-separated directories of its already verified objects as VERIFIED_PROVIDERS. A single complete base check directory is also supported. No provider is recompiled by this script. No network access is needed.

```sh
sha256sum -c MANIFEST.sha256
python3 check-sources.py
bash verify.sh
```

The script writes fresh receipts under check/logs. The distributed receipts are preserved under logs.
