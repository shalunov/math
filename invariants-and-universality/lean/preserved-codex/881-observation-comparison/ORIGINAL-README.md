# §8.8.1 · Binary prediction comparison in the original membership model

The new head is `IU881.Freeze.observation_flip_comparison` in
`src/IU881ObservationComparison.lean`, Git blob
`23679cd6eefaf7ed80520a47dfaad60c983d1a59`. Under the original
`AD M` and `obstructs p G B` it gives a unique μ with a witness of
`NativeFair M μ` and `binaryComparison` for those exact parameters.
All indices, prefixes, cut tables, Borel codes, exceptional sets and
sums are internal to the arbitrary `IU823FO.Model`. The argument uses
the least-live F and the existing kernel for F on this μ.

## Scope and next obligation

This is progress on the singleton argument in InvariantChoice.tex at
shalunov/math revision `6fcbf322f7427c66d562949b1380a8b2cf5c36c9`,
blob `2cc034353cd9a50c6549fd7924becdadce71f143`, lines 3489–3782.
The target numbered theorem appears at lines 1137–1170. Neither
`¬ failureCode M` nor `Printed M` is established here.

The next missing comparison concerns the whole next digit of width
2 or 4, with prefix length 0 or 2 as in the three singleton systems.
One needs the squared errors summed over *all* possible next blocks
conditional on the preceding blocks and F, with the affine relabeling
for each elementary shear and its inverse. Binary errors down the
realized path do not supply the counterfactual branches of that
vector. The E₀ argument for a coordinate translation also does not
apply to a general shear. Its transformation, action on block prefixes,
preservation of the law and degree transport still need proofs on these
objects. Spectral straightening, the free/revealed alternatives, actual
predictor correctness and the final recovery and collision arguments
remain open here. The existing §8.9.1 and §8.7.3 consumers are unchanged.

## What was proved

* `marked_transport` compares an arbitrary bounded coded rail on the
  actual event X ∩ F⁻¹(E) with its integral against the weight K_y(X)
  on E. Each raw dyadic layer retains X. The tested-event identity on
  the matching observed layer, finite sums and the local mass times
  the dyadic mesh give equality. In particular `flip_unweighted` gives
  the unweighted integral of the normalized R_hj(F x) on [h] ∩ F⁻¹(E).
* `refinedBit` takes the child-to-parent ratio on [h] ∩ J_j, using
  the unit mass at bit zero when the marked parent vanishes.
  `refined_test` proves the raw child identity for every Borel E.
  `bayes_full_product` keeps the common denominator even at zero.
  `posterior_tower`, `bayes_step` and `bayes_ratio` handle the lawful
  positive cases. The last formula divides only on its positive arm.
* `posterior_converges` obtains the indicator of the actual least
  numerical index. The first low crossing inside an open envelope has
  bounded marked mass, by a disjoint internally indexed stop roster.
  The open infimum forces the exceptional cut to vanish. The bound on
  two distinct posterior entries also treats the off-index limit.
* `conditional_increment` and `energy_history` prove the variance
  identity on names and its tested integral. `energy_telescope` is a
  finite equality at every internal horizon. `total_energy_bound`
  bounds the sum of the means by one. Capped sums, Markov and
  countable continuity in `over_null` give almost-sure summability.
  `posteriorCore` uses a common exceptional union over the indices.
* `bayes_distance_bound` bounds posterior squared times the two-outcome
  squared distance by the conditional increment. `refinement_comparison`
  uses eventual positive lower bounds and retains the model-finite
  initial segment. The reverse least index need not equal the forward
  index. `read_program_core` and `reverse_test` allow the two orientations
  to describe the same paired slices. Equal parent and child masses
  give `separated_slice_null`. The coded union of rational separators
  yields `bilateral_refinement` for every history after the flipped bit.
* `other_prediction_test` includes the altered symbol at the flipped
  position itself. `prediction_series` sums the squared distance for
  both possible next bits at every level. `prefix_comparison` gives a
  single invariant full set for every internally finite change of the
  raw input. It uses induction in M on the length of prefix closure.
* `lineTranslate a w b`, for positive w, operates on positions a+w·i.
  It adds one for b=1 and subtracts one for b=0. Taking a equal to
  prefix length plus coordinate index gives the printed coordinate
  translations. `carry_mass` gives exactly 2⁻ᵏ for a run of length k.
  The infinite run is null. `translate_law` gives the internal continuous
  graph and actual Borel mass equality. `line_prediction_test` verifies
  the carry-adjusted bit law against every raw history and observation
  test. `coordinate_comparison` gives the full live pair, transport of
  the joined degree, mutual output reducibility and binary summability.

## Input pins and verification

Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned.
Providers.tsv contains the 671 existing proof imports in dependency
order, with revision, source path, Git blob, SHA-256 for source and
object, and nominal imports. Platform.tsv pins 925 platform modules.
The direct import IU881ObservationFlip is at revision
`a34145666cef5b56590ce3b9cddf1670a8c93d27`, Git blob
`8d887176a647fdeff6f54fc04b62e0c7d057d1d5`. IU881EventIntegral and
IU881RailPull are at `20ba16cae93478f347fd2330900ad6e127cbdc76`.
Only the new sources are compiled and separately kernel checked.

Modules.txt gives the new order. The original run/source-order.tsv
binds each source and object and records imports. Each strict and kernel
receipt binds the input ledger and the previous prefix of the order.
The compiler uses trust zero, warnings as errors and autoImplicit off.
Each stock leanchecker log names exactly one new module.
IU881BayesAudit.strict contains the head and axiom output.
Heads.txt and run/receipts/named-axioms.txt track 394 declarations,
including 302 theorems. The archive carries the source delta, scripts,
pins and original receipts. The compiled objects remain in the workspace.

Verify the extracted evidence without running Lean.

    sha256sum --check SHA256SUMS
    python3 verify-receipts.py
    python3 verify-chain.py

For a separate new build use a fresh directory with no run directory.
Set IU881_SOURCES to a JSON mapping from each provider group to its flat
source directory, IU881_MATH to the Mathlib source root and IU881_IMPORTS
to the colon-separated absolute roots of all dependency objects. Use the
pinned toolchain and run bash check.sh. The scripts verify each dependency
against the exact recorded source and object hashes before and after.
