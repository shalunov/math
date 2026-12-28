# §13.B.2: Woodin in the actual inaccessible rank model

Checked partial of the [published monograph](../../../Invariants-and-Universality.pdf), with no change in numbered coverage.

- [Actual rank model](src/UpperRankModel.lean#L115): the literal internally coded `Vκ` of a ZFC model is a ZFC model when `κ` is inaccessible there.
- [Signed strength transfer](src/UpperRankMountedStrength.lean#L20): the genuine nonordinal finite factor and internal Mostowski collapse give a full original model-coded elementary map, with critical-point fixing and movement and predicate agreement on the specified low ranks.
- [Downward Woodin](src/UpperRankWoodin.lean#L18): an original Woodin `δ < κ` is Woodin in the actual `Vκ`. An externally countable original model gives an externally countable rank model. No external well-foundedness assumption is added.

No all-set sharps, preservation of them, determinacy or whole §13.B.2 is claimed.

## Verification and reproduction

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The original strict trust-zero and independent named checks passed. [Axiom output](receipts/woodin-axioms.log) shows only `propext`, `Classical.choice`, and `Quot.sound`. [Verification records](verification.tsv) identify the compiled inputs; objects are not included.

[Source order](sources.tsv) gives all 428 project modules in dependency order: 310 existing exact providers and 118 new sources. For reproduction, use a checkout of this release and the pinned compiler, with the pinned Mathlib and dependency objects on `LEAN_PATH`. In an empty build directory, copy or link each verified source from the table as `<module>.lean`, preserving the original filename. Check each source against its SHA-256, prepend that build directory to `LEAN_PATH`, and in the recorded order run `lean --trust=0 -DautoImplicit=false -DwarningAsError=true -o <module>.olean <module>.lean`. Then run `leanchecker --verbose UpperRankWoodin`. No other checkout is an input. This record is local verification, not a new cold build or hosted result.
