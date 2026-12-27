# Universal colors · §3.3.1 · bounded-rank layer readout

The new module is `IUUniversalFirstLayer`, in namespace `InvariantsUniversality.Layer`. Its output type is the existing `Palette.Color n`. The source is [Canonical-Equivalences.tex, lines 400–414](https://github.com/shalunov/math/blob/b709683c1a6ce69507a056f21c8aaef7acc2b0cc/invariants-and-universality/Source/Canonical-Equivalences.tex#L400-L414) in public shalunov/math, label `ce:thm:palette`, Git blob `1d028a0c2a0ed9245c28009f3adf898ee71ba9a0`.

## What the proofs establish

The input to the reader is a tuple of pure set values, represented by countable membership codes. Its result is invariant under changing codes for the same roots and under changing the common strict upper bound on the ranks. At any fixed countable bound, each membership test for the output family is Borel, including as an event on the ambient product of raw tree spaces. No Borel choice of set-valued interpretations is required.

For the pullback step, `first_readout` takes a nonempty index type, injectivity of the roots, and the conclusion of the unary alternatives on a common domain. It produces a least injective layer, a fixed countable lower pool, one injection on sets supported by that pool, an injective map h into countable subsets of Cantor space, and one measurable list reader. For every finite embedding of positions the output equals the closed shape of the h-values. In particular, using the first differing layer and passing to these reals yields the same shape. A layer can be finite or empty, so the lists allow blanks.

## Printed crosswalk

The second column gives exact line ranges in the new Lean file. The main types are printed in `signature.txt`.

| TeX | Lean | Correspondence |
| --- | --- | --- |
| 400–401 | 26–95, 181–214, 380–426 | `V` is Mathlib's pure ZFSet. `tc` is reflexive transitive descent by membership, so it contains the root. `layer` cuts it by actual ordinal rank. `tc_iff` uses exactly the reachable values of the pointed graph, and `interp_unique` rules out ambiguity. `code_iff`, `tc_countable_iff` and `hc_tree` characterize the represented roots in both countability formulations. |
| 402–404 | 435–516, 526–614, 966–993 | `differing` detects a failure of total agreement. `readout` minimizes this set of ranks and checks pairwise distinctness there. `readout_of_first` returns the actual closed occurrence family. `readout_of_repetition` stops there with the full power set even if a later layer separates all positions. `readout_of_no_difference` covers empty and constant tuples, and `readout_unary` makes the unary case explicit. `first_difference` proves existence when some roots differ. `readout_bound` proves independence of the common bound. |
| 404–405 | 102–180, 220–371, 733–760 | `Staged` recursively tests child ranks below an ordinal, including limit ordinals. `valid_iff_staged` builds values by well-founded recursion in the converse direction. `valid_borel` and `rank_test` give the raw domain and exact rank tests. `Tree` is a bit per finite path with newest edge first. `tree_valid_iff` needs a bound only at the root. `unravelCode` unfolds graphs into actual trees measurably and preserves the root. |
| 405–407 | 641–732, 745–799 | `reach_test` searches finite walks. `match_iff` interprets a one-sided match of children. `same_bounded` matches both ways at strictly lower ranks. `equality_test` and `member_test` work across different presentations. `layer_eq_test` compares actual sets. `nonempty_column_test` searches the countably many node indices of one position in the column. |
| 404–407 | 462–490, 594–631, 801–839, 933–963 | `mem_closedShape_iff` expresses closure using only occupied nonempty columns. The empty column is adjoined, and the empty intersection contributes the full column. `codeColor_pointwise`, `codeColor_invariant`, `codeColor_measurable` and `tree_readout` give the Borel reader. `treeEvent_borel` tests the precise semantic event on arbitrary tuples of raw path-bit functions, rejecting invalid inputs. |
| 409–411 | 849–921, 996–1016 | `layer_top` and `layer_above` recover a root even when the ranks of two roots differ. `first_injective_layer` uses the unary dichotomy to obtain the least injective layer with all lower layers fixed. `some_occupied` gives occupancy somewhere on a nontrivial domain. `selected_difference` identifies this same least differing rank on every embedded tuple of arity at least two. |
| 412–413 | 891–920, 1028–1041 | P is exactly the union of the smaller layers for every input. Its countability follows inside a single transitive closure. Each member of each node in the selected layer belongs to P. `bits` uses one fixed reference code, retaining just those indices with values in P. Every element of P occurs. `bits_inj` proves injectivity by extensionality, including when P is empty. |
| 413–414 | 1043–1127 | `nodeList` uses a presence bit and one real per index. `listed_nodeList` gives exact equality of ranges after blanks are removed. `nodeList_borel` tests bits by child equality against a fixed reference. `tuple_first`, `first_readout` and `lift_on_enumerations` provide the shape identity, injectivity, and a measurable lift for any measurable presentation of the same roots. |

## Interfaces and scope

The bound is an arbitrary ordinal β with `Countable (Set.Iio β)`, with ranks strictly below β. No finite-height truncation is used. The graph domain uses vertex 0 as root. The graph itself may have unreachable vertices. All coded vertices satisfy the common bound, and only reachable ones enter the root closure. For actual trees, absent paths need no semantic values and receive the empty set internally. `hc_tree` ensures every hereditarily countable root below the bound has a tree presentation.

The right side of `tc_countable_iff` is the unfolded predicate from [the public HC foundation](https://github.com/shalunov/math/blob/b709683c1a6ce69507a056f21c8aaef7acc2b0cc/invariants-and-universality/lean/preserved-pro/341/src/IUGregoryActualNamedHCFoundation.lean#L10-L23). `rank_subtype` proves agreement of lifted ZF rank with well-founded membership rank for any membership-closed subtype, including that HC subtype. The Scott approximation roster and the pair comparability reader have different inputs. Neither is used as a membership-tree interpreter.

The supplied hypotheses of `first_readout` are local. Constructing an arbitrary host invariant, obtaining the common unary alternatives on a copy, and the application in lines 415–417 remain separate obligations. There is no assertion that every copy sees every color, no proof of simultaneous profiles and no §3.3.2 result here.

## Verification and dependencies

Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` were used. `compiler.txt` records the exact command, source hashes, and binary dependency checks. The unchanged 15,408-byte source archive for `IUUniversalPalette` has SHA-256 `f71d0fa4e1d10e43f7236f165ff3d9adb12b805acef8e6aabeb9f80afe5e526f`. Its existing compiled module matched the previous receipt. No accepted book source or palette source was rebuilt or replayed, and the earlier archive is not included again.

`kernel.txt` records the standard and paranoid replays of just the new module. `axioms.txt` audits 119 named declarations, including the staging constructor. Only `propext`, `Classical.choice` and `Quot.sound` occur. To reproduce with the pinned Lean on PATH, MATHLIB set to the pinned checkout with public dependencies, and PALETTE set to the cached binary directory, run in the extracted directory.

```bash
export LEAN_PATH="$PWD:$PALETTE:$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Ddebug.skipKernelTC=false -o IUUniversalFirstLayer.olean IUUniversalFirstLayer.lean
leanchecker -v IUUniversalFirstLayer
leanchecker-paranoid -v IUUniversalFirstLayer
{ echo 'import IUUniversalFirstLayer'
  awk -F"'" '/^\047InvariantsUniversality[.]Layer[.]/{print "#print axioms " $2}' axioms.txt
} | lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Ddebug.skipKernelTC=false --stdin
```
