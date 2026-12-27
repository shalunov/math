# §8.2.4 · The real-relative inner model

This is a new source and receipt delta in the original IU824 lane. Its entry is
`src/Relative824.lean`. The main result is
`Brief824.Relative.real_code_inner_model`. It proves the inner-model construction
and applies the existing transfer theorems. The two conclusions of
`Brief824.Corollary824` remain open.

The manuscript is shalunov/math at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9,
`invariants-and-universality/Source/InvariantChoice.tex`, Git blob
2cc034353cd9a50c6549fd7924becdadce71f143. The numbered statement begins at
line 225, its proof at 230, and the passage to L[p] at 243. The previous ideal
statement and the text through 255 specify both clauses.

## What the theorem supplies

For an arbitrary membership model M of the full standard first-order ZF
schemes and a coded real p of M, there exist a membership structure N, a
member-closed embedding into M, and an internal code mapping to p. The image
of the embedding is exactly the union of the stages of L[p] computed in M.
N has the same ordinals and the same omega as M. N reconstructs the stages
internally and satisfies V = L[p]. There is no transitivity, standard omega,
external real completeness, determinacy or Choice requirement on M.

* `exact_tower` gives one unique set graph on each ordinal. The graph starts
  at the empty set, takes the p-relative definable subsets at successors, and
  uses unions at limits. The height, transitivity and unique set of satisfying
  formula and assignment pairs are specified at each stage. The predicate is
  evaluated only on entries of assignments into that stage.
* `finite_tables`, `truth_exists`, `truth_unique` and `relation_table` use
  internal finite depths. Every code in the internal syntax catalogue is
  covered. `standard` and `relation_standard` prove interpretation of actual
  standard membership formulas by structural recursion. There is no global
  truth predicate.
* `reflection_above` uses internal ordinal bounds and iteration along the
  model's omega. `class_separation`, `class_replacement` and `inner_zf`
  give the standard schemes on the subtype, with its own power sets.
  `absolute_truth`, `level_iff`, `reconstruct` and `minimal` identify
  the hierarchy across member-closed inclusions sharing the ordinals.
* `names_unique` and `named_of_inside` give ordinal codes via internally
  finite definitions. `precedes_ok`, `well_order`, `order_type` and
  `relative_choice` prove a definable well-order on each set and an internal
  bijection with an ordinal. `pureZFC` means the retained `Brief824.ZF`
  together with this well-ordering form of Choice. The unrelated constant
  fields omegaOne, omegaTwo and K of the nominal carrier are filled with
  the empty set. No claims about these fields or additional cardinal axioms
  are made.
* `relative_inner_zfc` specializes `Brief824.internal_transfer`, including
  common ranks, to this model. `relative_ideal` restricts the ideal axioms,
  handles each old cone base in both directions and lifts the diagonal cone.
  `relative_function` handles one real coding all basic preimages and gives
  the inner principal membership code. `relative_selector` applies the
  unchanged `Brief824.Game.coded_selector_transfer` to the same payoff,
  selector and domain codes, with counterplays quantified in each model.

## First remaining obligations

At line 231 one must prove internal Borel determinacy and construct an
almost-everywhere winning side and strategy selector for a coded payoff.
The current theorem transfers correctness of a given selector on a coded
domain. It does not produce a selector with a conull domain. The probability
algebra, reading of names, positive-measure counterplay argument, degree
intersection and diagonal argument are still needed for the printed route.
At lines 244–248, transfer for a fixed old base alone cannot pull an arbitrary
outer eventual membership hypothesis into N. The invariant intersection
and Borel cone determinacy step is still required on this route. Neither
clause has been discharged by adding an assumption.

## Evidence and boundaries of the delta

Lean 4.35.0, eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The Mathlib
checkout and lock match 56a005855ea17e0b0958f73ec801ae140b0a1679.
The code imports the existing Selector824 closure and the Lean prelude.
Its nominal public CohenModel source is at shalunov/math
21b297b0a1a54ae3f0ae92c1385e09e73a115425, Git blob
cb3a1ef6538eeb0a4e4013d41cacaff9e6c59fd9. The four retained manifest
digests identify the original modules and receipts, which stay in place.

`checked/receipts/manifest.json` records exact source, dependency and object
digests, tools, all new declarations, and receipt hashes. Per-module logs
record `lean --deps`, `lean -t0 -j1 -DwarningAsError=true` and independent
`leanchecker -v` runs. Types.log contains the definitions and named types.
Endpoint.log prints explicit endpoint types and the main term. Axioms.log
reports the transitive axioms of every new named theorem, definition and
abbreviation. Lean's Classical.choice is in the metatheory.

`pooled.py` verifies the retained chain by hash. `review.py` checks the
new evidence and all retained pins in place without invoking Lean.
`verify.py` records the fresh build procedure for an empty output directory
in the original layout. The archive contains only the new sources, scripts
and evidence. Existing dependencies and build products stay in the original
workspace. No remote attachment, publisher readback or publication is claimed.

The supplemental `checked/literal/Expanded.log` includes the nominal carrier
and formula definitions, every new named type, and the entire main proof term
with proof and implicit arguments displayed. It contains no printer ellipses.
`literal.py` records this read-only Lean inspection of the new objects.
`delta.json` binds the expanded receipt, build manifest, source files,
review scripts and scope note. Its retained-input table is metadata alone.
