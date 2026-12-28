# Native inaccessible rank-segment lemmas for §13.B.2

Checked partial of the printed [§13.B.2](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L3505-L3513). Main checked heads: `rank_separation`, `rank_map_bounded`, and `rank_map_image`.

In the original membership model, an internally inaccessible κ has no last member and is closed under successors. Its actual rank segment contains ω and is closed under pairing, union, power set, subsets of its members and Separation with genuine restricted syntax. Any model-coded map from an internally small domain into that segment has a rank bound and an exact image that belongs to the segment.

No unconditional Replacement or full ZFC-model construction for the segment, no Woodin descent or internal sharp survival, and no numbered theorem are claimed. The image result uses an actual internal map and the stated small-domain hypothesis.

## Verification

The exact production sources are in `src/`; their original strict and independent named-kernel logs and available axiom checks are in `receipts/`. The strict optimized Lean compiler and separate named checker both exited zero for each of these files. An empty original log records no output. Checked axioms are the stock Lean axioms only. The pinned compiler is Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. These are local checks, not a hosted or cold-build verification claim.

`ORDERED-PROVIDERS.tsv` lists all 135 already-published project imports in dependency order with immutable checkout paths, source hashes and original object hashes; it does not duplicate their source. The stock imports are `Mathlib.Algebra.Order.BigOperators.Group.Finset`, `Mathlib.Analysis.SpecialFunctions.Log.Base`, `Mathlib.Data.Fintype.Pi`, `Mathlib.SetTheory.Cardinal.Regular`, `Mathlib.Tactic.DeriveCountable`. Stage the public provider sources as the listed nominal modules and compile in that order, then compile the modules from `SOURCE-ORDER.txt` with the verified objects on `LEAN_PATH`. Use `lean --trust=0 -DautoImplicit=false -DwarningAsError=true -o MODULE.olean src/MODULE.lean` and `leanchecker --verbose MODULE`. `SHA256SUMS` covers these published nonbinary files.
