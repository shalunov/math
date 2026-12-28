# Checked play-demand fusion and original rank-clock slots

Partial formalization of [§13.B.1](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L3403-L3405).

- `IU13B1.Views.Native.fuse_demand_family` realizes a model-coded family of already certified local board/event rows of possibly different finite arities using one original long rising assignment. Its internally coded inverse restrictions agree when they read the same slot.
- `IU13B1.RankClock.Native.pack_with_slots` keeps the original packed clock path and recovers the unique nonzero rank slot from each actual stage row, with that row's original event and exact repeated-rank reads.
- `IU13B1.RealRun.Native.stage_four_play_roster` uses the actual stage-list bank in the same generic extension to code all original pair-of-pairs four-real plays on the preserved `omegaTwo` below the measurable.
- `IU13B1.RealRun.Native.actual_play_fusion` transports already coded and certified local demands over all these plays and returns one common large set and one internally coded graph whose overlapping restrictions agree.

These results do not construct the local signed choices, a homogeneous strategy or real-board family, or the two final winning-strategy alternatives. This is not a proof of the numbered theorem.

## Verification

All eight exact sources passed Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The strict trust-zero compilations and independent named kernel checks exited zero in the existing pinned local workspace. Empty strict logs record no output. The queried heads use only the stock Lean axioms (some use none). This is not a hosted or cold-build claim.

`ORDERED-PROVIDERS.tsv` records the 1,760 existing project modules in dependency order. Every specified source Git blob and SHA-256 was checked against the local loaded corpus and immutable public main. Stage the source at its nominal module name using the pinned path, compile in that order, then compile `SOURCE-ORDER.txt` with the resulting objects on `LEAN_PATH`. The direct stock-module roots are `Mathlib.Algebra.Order.BigOperators.Group.Finset`, `Mathlib.Analysis.SpecialFunctions.Log.Base`, `Mathlib.Data.Fintype.Pi`, `Mathlib.Logic.Function.Basic`, `Mathlib.SetTheory.Cardinal.Regular`, `Mathlib.SetTheory.ZFC.Basic`, `Mathlib.Tactic.DeriveCountable`. Compile with `lean --trust=0 -DautoImplicit=false -DwarningAsError=true -o MODULE.olean src/MODULE.lean` and check with `leanchecker --verbose MODULE`. `CHECKS.tsv` binds original outputs and observed compiler-object identities to the sources. No compiler objects are included.
