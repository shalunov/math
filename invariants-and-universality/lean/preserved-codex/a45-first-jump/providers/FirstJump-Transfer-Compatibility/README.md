# FirstJump.Transfer.Compatibility

This private adapter joins the existing internal Transfer package to the lead's integration checkout. It does not change the upstream sources. The input and output types are the actual declarations from the two checkouts. New proofs live in `FirstJump.Transfer.Internal`.

## Receiving interface

```lean
import FirstJump.Transfer.Compatibility
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}} {x y m : Real M} {F : Real M → M.obj}

example : FirstJump.Internal.LeftCE x m ↔ FirstJump.Minima.Internal.RationalLeftCE x m :=
  leftCE_iff_rational

example : FirstJump.Internal.Tested F x ↔
    FirstJump.Minima.Internal.At F FirstJump.Minima.Internal.CommonTest x :=
  tested_iff

example (d : FirstJump.Internal.Above F x) (h : FirstJump.Internal.Tested F x)
    (e : F x = degree y) (r : FirstJump.Minima.Internal.RandomMinimum x m) :
    FirstJump.Internal.BothPrograms x y m :=
  transfer_tested d h e r
```

`CompatibilityClient.lean` expands the final conclusion into two functions in `Fn M`, two real codes in `Real M`, the separate `Computes` and `Enumerates` assertions, the second code's budget, target capture and literal inclusion at every internal level. `receipts/Client.txt` prints the elaborated types and axiom checks.

## What was missing

In the lead's `FirstJump.InternalSpec`, the term at stage s is the pair consisting of its binary depth and its numerator. The upper estimate uses the next endpoint of every prefix. The lower estimate allows an error of one tick at the selected precision. In `FirstJump.Minima.Internal.Approximation`, `RationalLeftCE` allows arbitrary positive denominators and uses equality of strict dyadic lower cuts. The separate predicate `Minima.Internal.LeftCE` requires exact prefix cofinality with denominator 2^s.

The lead's `MinimumReceiver.leftCE` handles one direction for the normalized presentation. Its `MinimumReceiver.tests` already identifies the two presentations of open codes. The adapter imports and uses these two lemmas. The earlier `Transfer.Internal.rational_name` required randomness for exact prefix cofinality. The new presentation equivalence holds for every tape.

* `NameCuts` proves `dyadic_to_rational`. A strict integer gap survives one unit of endpoint error after refining the comparison by i+1 places. Both bounds are checked with the actual `stretch` arithmetic of the model.
* `Presentations` proves `rational_to_dyadic` and `leftCE_iff_rational`. It reuses the verified computable strict rounding from Transfer. Reaching the predecessor of a positive prefix suffices for the one-tick bound. The zero prefix is handled separately.
* `Normalized` proves `minima_iff_rational`, `dyadic_iff_name` and `rational_name_all`. For a tape with a later strict increase after every prefix, rounding eventually attains each prefix. Otherwise a terminal finite prefix can be used as a constant in a program. This proves existence in each case and does not decide termination uniformly.
* `Programs` changes the output-degree representative by precomposing the first enumerator with a reduction. The jump-oracle enumerator stays fixed. `at_programs` works for every representative of the same degree.
* `Compatibility` proves `commonTest_iff_dyadic`, `tested_iff`, `cofinal_tested_iff`, `transfer_dyadic`, `transfer_tested`, `tested_iff_programs` and `cofinal_programs`. The last statement fixes an output representative before quantifying over the desired random minimum. These results add no common-random, determinacy, uniform invariance, or degree-monotonicity assumption. Every quantified precision, stage, index and program input lies in the arbitrary model's internal natural numbers.

This package concerns the transfer interface. The shifted event simulation and final recovery remain separate components.

## Pins

* Lead checkout `original manuscript checkpoint` commit `f68453893a0deea8461057f60dc88191b40916a1`, directory `martin/first-successor/2026-12-30/lean/integration`. The digest of `INTEGRATION.sha256` is `af2bde69ab4c2d4a248826021f068337b911a7f2a42104fb780b52ad7c9125be`. All 18 required lead files are listed in `receipts/LeadSources.sha256`. The eight lead object digests available for this closure in the receiver and readback manifests match, including `FirstJump.MinimumReceiver`.
* Internal Transfer commit `616e8ec167fd184c76691c0762ec6a9f56445eb5`. Archive SHA-256 is `2107c4bad3fd02d179417201ad59383a11e80b8d5ded1135c6e4f022b9a621c6`. Manifest SHA-256 is `359186bef9e30258d6b779272b8eca2c0a6abad2b56590b619d496e3b3e48bab`.
* Internal Minima commit `4136158b4d9eab6b3b661684338de09d29042c52`. Archive SHA-256 is `41c8e9b753acb7c24ca70fd05cdf599d4809996d3c2d40eacda9103ee6e8996c`. Both upstream archives stay separate. Their 27 and 13 checked object hashes are in `receipts/Transfer.sha256` and `receipts/Minima.sha256`.
* Public A.4.3 in `shalunov/math` at `770747973d3b438194ff8a0ca5c55c2ee43d281f`, directory `invariants-and-universality/lean/preserved-codex/a43-relative-randomness`, with stock sources pinned at `8460a860bba650934c176d30c69b5152e1217967`. The provider set comprises 449 source and object hashes. Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` with the published Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. This branch imports the stock and public model objects directly.

## Private replay

Use a built A.4.3 checkout and the exact extracted internal Transfer package after its own `./replay.sh`. The lead source checkout is read-only. No network access is used by the replay.

```sh
export A43=/absolute/path/to/a43-relative-randomness
export LEAD=/absolute/path/to/lean/integration
export TRANSFER=/absolute/path/to/FirstJump-Transfer-Internal
sha256sum --quiet -c SHA256SUMS
./replay.sh
./independent.sh
```

By default the script copies the verified Minima and Transfer objects from `$TRANSFER/recheck/oleans`, compiles the 18 lead imports and five adapter modules with warnings as errors, checks the client, and runs the named checker and empty-environment closure checker. To use another verified Transfer build, set `TRANSFER_BUILD` to its absolute output directory containing `oleans/`. For a faster repeat run `LEAD_OBJECTS` may be the absolute path of an already built lead object root containing `FirstJump/`. All hashes are checked either way. Rebuilds write under `recheck/`.

The separate `CompatibilityKernel.lean` driver follows every local theorem and 23 named roots through their types and bodies. It rejects partial and unsafe dependencies and replays 3,449 declarations in an empty Lean environment with type comparison. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`. The script `independent.sh` exports the 23 roots with the bundled exporter and verifies the closed export with Nanoda. The optional `./replay.sh --stock-fresh` adds the slower replay of every declaration of every import, beyond the closure needed by the adapter.
