# Cohen spectra via ordinary subset names and representation (§16.4.12)

This package records a supplementary proof component. The [numbered-result proof index](../../Recent-coverage.md) links the complete theorem and its verification.

[Printed text](https://github.com/shalunov/math/blob/f69dd683a549d4c7f792e6fa788f99b132173f5b/invariants-and-universality/Source/Boundary-of-Universality.tex#L3795-L3807) · [Checked source](src/SpectrumFromModel.lean#L50-L79) · [Original verification](receipts/module-status.tsv)

The checked spectrum and attainment use a supplied exact `IU16410.CohenExtension` plus `Full E E.ground.K`, the representation of every external subset of the old K. Ordinary subset names are constructed in the supplied model; a checked diagonal obstruction shows why a countable-ground trace does not meet the remaining full-representation premise.

All 15 added modules have strict and separately named kernel success. The 226 pinned public source owners preserve the same Git blobs as the original public input revision. Verification transcripts retain original statuses, with private build paths normalized. The 125,261-byte archive passed all 26 member checksums (SHA-256 `1669391860e4abb982d2fe50d45cedf8e94bf8ba7489250038113d6e6ad8ad6f`). Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Original proof and audit sources are preserved unchanged. No binary objects are published. [Original byte digests](receipt-original-digests.tsv) identify transcripts whose local path prefixes were removed.
