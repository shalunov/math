# §11.12.1: Quantitative projection on disjoint rows

This is a checked partial result for [Realization spectra, §11.12.1](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L1342-L1405), not a proof of the three realization spectra.

Import `IU11121RowsHit`. [`IU11121.Spectra.FreshRows.block_escapes`](src/IU11121RowsHit.lean#L14) and [`omitted_avoid`](src/IU11121RowsAvoid.lean) turn the existing projection estimates into statements about actual independent disjoint rows of bits and the actual restricted subproduct. They obtain the filter readback, internally finite prefix family and density gap from the stated hypotheses. The block theorem picks a row escaping every marked test under a uniform strict subunit bound. No external finiteness, transitivity or standardness of the model is assumed. The code support, row control, union bounds and probability hypotheses remain explicit.

This extends the [checked FreshProjected estimates](https://github.com/shalunov/math/tree/b6b9f635aa1c2c20744e6672d6c5708284bba6cc/invariants-and-universality/lean/preserved-codex/11121-fresh-projection-estimates). The arbitrary-Borel hit and model constructions are not claimed in this checkpoint.

## Verification

The [exact ordered manifest](IU11121RowsHit.tsv) lists 270 immutable project imports, 15 retained checked RecursiveSchedule prerequisites, six new production modules and the endpoint audit module. For rows marked `RecursiveSchedule`, use the path under `RecursiveSchedule/`; for rows marked `new`, use the listed path in this directory. [Public Mathlib roots](PUBLIC-MATHLIB.tsv) resolves the six remaining direct imports at the exact Mathlib pin. No already-public source is duplicated.

The 22 source and object fingerprints match the original manifests. The [check table](CHECKS.tsv) records the original strict compiler and independent named kernel exits and binds the original records by digest. Original public-safe outputs are included; path-bearing invocation records are not copied. The original terminal audit covers 16 declarations with no nonstandard axioms. No compiled object is included.

Build in the recorded source order with Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, using `lean -t 0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` and `leanchecker -v`. See [SHA256SUMS](SHA256SUMS) for the public files.
