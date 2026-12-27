# Corollary 3.2.4 · Sharp multiplicities

**All three ordinary counting inputs are proved.** The new ordinary endpoint and the retained same-model ZF+AD endpoint cover the two printed readings. No repository write or coverage edit was made.

The manuscript is [Canonical-Equivalences.tex, lines 314–353](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Canonical-Equivalences.tex#L314-L353), label `ce:thm:rainbow`, blob `1d028a0c2a0ed9245c28009f3adf898ee71ba9a0`. Its [family conventions](receipt/Canonical-Equivalences.tex#L14) distinguish countable families in ZFC from internally well-ordered families under ZF+AD.

## New ordinary module

[IU324Ordinary.lean](ordinary/src/IU324Ordinary.lean) imports the actual [SharpMultiplicities.lean](src/SharpMultiplicities.lean) and the frozen [IU324Comparison.lean](bridge/src/IU324Comparison.lean). The [expanded receipt](ordinary/receipt/expanded.log) records the original input predicates, two final statements, their proof terms and their axioms.

* [IU324.printed_sharp_multiplicities_ZFC](ordinary/src/IU324Ordinary.lean#L282) gives simultaneous upper bounds, the exact least bound, the regular countable-to-one witness with a globally bounded fiber and exact attainment in every admissible copy, all six numerical values, pair and triple injectivity, and the quadruple counterexample.
* [IU324.printed_prescribed_ZFC](ordinary/src/IU324Ordinary.lean#L297) gives a common thinning inside an arbitrary prescribed copy. Both statements use the original `Regular` equality test, `CountableFibers`, `NSet Large` and `Subcopy` carriers.
* The three new inputs are [countBound](ordinary/src/IU324Ordinary.lean#L150), [countExtremal](ordinary/src/IU324Ordinary.lean#L266) and [initialValues](ordinary/src/IU324Ordinary.lean#L175) in `IU324.OrdinaryCount`. Their exact types are the receiver's [CountBound, CountExtremal and InitialValues](src/SharpMultiplicities.lean#L401). The retained [Copy.colors](bridge/src/IU324Copy.lean#L152) and [Copy.unary](bridge/src/IU324Copy.lean#L174) supply the other two inputs. No count or canonization premise remains.

## Crosswalk to the printed proof

The AD column refers to the previously verified, separate `IU324AD.printed_sharp_multiplicities` at `ad/src/IU324Expanded.lean` lines 11–40. Every ordinal, graph, fiber and arithmetic operation there belongs to the same `IU823FO.Model` with its own `IU823FO.AD` assumption.

| Printed lines | Ordinary ZFC | Retained ZF+AD |
| --- | --- | --- |
| 315–323 | `sharpMultiplicity_of_finite` and `sharpMultiplicity_prescribed` applied to the new proofs | Lines 12–28 give the unique maximum, exact attainment, least-bound equivalence and simultaneous upper bound on a further copy |
| 326–330 | `faithful` and `upper_one` in the unchanged receiver | `force_faithful`, `tagged_faithful`, `simultaneous` |
| 332–339 | `faithful_filter` and `same_family` | `filters`, `transport`, `tagged_equal` |
| 341–345 | `necessary`, `generate` and `flatten` use a maximal counterexample to descending induction and only nonempty meets. `closure_size` bounds the family by 2^j − 1. `extraEmbedding` deletes the forced generators. `enumerate` and `countBound` count the n − j extras, including the vacuous case without generators. | `indispensable`, `generated`, `count_bound`, `term_arithmetic` and `maximum_iff` handle internal finite ordinals |
| 347–352 | `detect` distinguishes meets by a Venn cell. `full_count` and `full_basis` compute the family and indispensable rows. `appendExtras` and `countExtremal` insert the original rows and recover the extras. `thin_subcopy`, `lower_configuration`, `exact_lower` and `least_bound` are the retained copy arguments. | Lines 13–20 and 29–32 use `prescribed`, `Thinning.commutes`, `all_choices`, `sharp`, `optimal` |
| 320–323 | `initialValues` normalizes the literal supremum over Finset.Icc using kernel reduction. `one_injective` and `quadruples` supply the examples. | Lines 33–38 give 1, 1, 1, 4, 11, 55, the rainbow conclusions and the four-to-one witness |

## Verification and delivery scope

The [strict log](ordinary/receipt/strict.log), [stock kernel replay](ordinary/receipt/kernel.log) and [axiom checks](ordinary/receipt/axioms.log) cover only the new proof module. The separate [environment capture](ordinary/receipt/environment.log) and [manifest comparison](ordinary/receipt/closure.log) match all 4,861 existing modules in nominal order, including their source, object and available auxiliary hashes. The only new module is number 4,862. All 30 new definitions and theorems were audited. The two endpoints use only propext, Classical.choice and Quot.sound.

The [project manifest](ordinary/receipt/project.tsv) gives all 98 project source paths, direct imports and hashes. The [complete manifest](ordinary/receipt/closure.tsv) adds the exact Lean and Mathlib packages. The public receiver is pinned to shalunov/math `d56750bafa70bf493f4d61a6fda7e36075bd5a04`, Git blob `d83ed777ce077cd82457d4324fa7f42f9537042c`. The public CE source is pinned to `21b297b0a1a54ae3f0ae92c1385e09e73a115425`. The other 92 public modules are pinned to `1c0e64a049f92c85189bf3eb685820ef40514e41`. The three retained ordinary bridge sources are identified by their original package digest `6d22d477a4d0374fd8d307bed173903ee53e0e8e1de98c0fc5cf65edca71cc70`.

The original ZF+AD package remains separate and unchanged. Its digest is `6339ef53fa4b1472f5c66a9acaf7e5ac02ac373c82cc3061a1def26cad79403e`. The expanded AD source digest is `ef69366c83219c1aa918266cad4b505dad14879501133c7d024b26aa9012773e`, with object digest `a8c5747264e0d7fa02002bb3d509c7aad7c1b35f931ddb6edb8d78d7e92056fe`. The owner-side verification checked those digests and the AD project and closure manifests without replaying that proof.

Lean 4.35.0, revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are the external toolchain. The pinned lake manifest and toolchain file are included. The archive contains the ordinary source closure and the new receipts. It omits compiled objects and previous archives. Run `sha256sum -c SHA256SUMS` at the extracted root for file verification. The owner-side comparison script references the original retained manifests. The strict verification script expects the named dependencies on LEAN_PATH with the retained objects available. It writes logs into its own receipt directory.
