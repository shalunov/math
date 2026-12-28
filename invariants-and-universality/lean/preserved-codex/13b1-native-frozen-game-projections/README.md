# §13.B.1: Frozen trees for the two original games

Checked partial of the [published monograph](../../../Invariants-and-Universality.pdf), with no change in numbered coverage.

- [Actual binary game pairs](src/IU13BNativeFrozenBinaryPairs.lean#L68): the two original internal Wadge games reduce to their actual binary protocols. Each has two fixed ordinal trees whose projections are the payoff and its complement in the original model. With the stated rank alphabet, the same trees in a receiving model read the same frozen formulas on its reals.
- [Original Lévy collapse](src/IU13BNativeActualLevyGameTrees.lean#L42): the actual collapse retains an adequate alphabet below the original larger measurable, so the fixed trees still give those interpretations.
- [Arithmetic code](src/IU13BNativeFrozenNORArithmetic.lean#L28) and [exact gap test](src/IU13BNativeExactNumericGap.lean#L53): one original real per frozen circuit carries its complete numeric code relative to the fixed pairing. Missing or overlapping projections in the collapse are equivalent to the corresponding arithmetic-coded assertions. Both obstructions are excluded in the original model, but their exclusion in the collapse is not proved here.

This does **not** prove complementarity in the collapse, produce a winning strategy, or prove whole §13.B.1.

## Verification and reproduction

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [scope receipts](receipts/) identify the checked entry points. Strict trust-zero builds and independent named kernel checks passed; the audited heads use only `propext`, `Classical.choice` and `Quot.sound`. [Verification](verification.tsv) records exact source and compiled-object digests; no objects are included.

[Source order](SOURCE-ORDER.txt) contains all 3,708 project modules in dependency order. The 123 [new inputs](NEW-SOURCES.tsv) record exact path and digest. The other 3,585 inputs are chosen by module name from the verified [reflected-obstruction source tables](../13b1-native-reflected-obstruction/README.md) (`ORDERED-SOURCES-01.tsv` through `04.tsv`), using the same source digests as that release. Take the corresponding paths from those tables and this release's `NEW-SOURCES.tsv`, then stage their exact bytes as `<module>.lean` in one empty directory. With this directory and the pinned Mathlib package objects on `LEAN_PATH`, compile in listed order via `lean --trust=0 -DwarningAsError=true -o <module>.olean <module>.lean`. Run `leanchecker --verbose IU13BNativeFrozenBinaryPairs` and `leanchecker --verbose IU13BNativeExactNumericGap`. This records local verification, not a hosted or fresh cold build.
