# Physical separation at depth two

Import PJPhysical. The endpoint at src/PJPhysical.lean line 49 is
ToralAbC.Symbolic.DepthTwo.apart_of_depth_two_pair_ne. For every tolerance,
every two distinct pairs of length-two histories and actual rows, and each
independent in-range crop of the two decorated names of length at least
q₂/16, the fbar of the physical crops is at least 1/64. The type is the
original Replacement.Apart at length q₂ and R = 16.

The join uses PTProjected.projected_separation in namespace
ToralAbC.Symbolic.DepthTwo, DepthOne.oldApart_any_label and
Replacement.name_replacement. In both inputs the old label is precisely
the pair of history and row. The original recurrence and PTWindow bounds
give 4096 ≤ Rule.length e 1 and 1091 ≤ ell e 1. Each guarded length is at
least 8192 q₁. This implies the two occupancy tests by allowance_floor.
With the positive real denominators checked, the two losses are at most
1/512 and 1/1024. Their sum is strictly below 1/192, which suffices given
the margin (1/8)(2/3) − 1/16 = 1/48.

This component concerns fixed depth two only. It gives no separation on
quotient labels, no strengthened R, no recursion or Q6 and no numbered
Appendix A.2.1 result.

## Checkpoint

* Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
  PTProjected, blob 8a455fabeff87d58e35300dc8c4f30c8777bc87d, is the only
  direct application import. The predecessor index digest is
  159452383d2bc4f8fdd888e6f0b9753db719b8b419078768e108e8c4e0cdcaf2.
  SILabels, blob 2ec1f9cb4be7343206cde4078a4a695496ee66ec, is identified by
  the owner at shalunov/math 0ef124c043d918de012a67c1d79ce4f0f4f008bd.
  BRNames, blob b28fce313c09fa57b70e9cdeeb0d8d16ef48c81e, is pinned at
  cfacdbc92e354d4e8bb69b31e30f2c812b5ec7af. All providers were read from
  retained local originals. No previous proof was rebuilt or replayed.
* checks/order, source.sha256, objects.sha256 and lengths.tsv bind the new
  module. The portable index covers the unchanged source, logs and drivers
  along with the ordered pins. dev/ and verified/ remain local binary
  directories outside the portable index.
* modules-order, providers.tsv and provider-objects.tsv preserve every
  predecessor record and add PJPhysical. The closure contains 4575 ordered
  sources and 13523 object parts. public-providers.tsv and carry-providers.tsv
  identify all 100 prior application modules. pins.tsv and frozen.sha256
  identify the stock and local input revisions and manifests.
* receipts/compiler-PJPhysical.log and receipts/kernel-PJPhysical.log record
  fatal-warning, trust-zero compilation and separate leanchecker replay.
  receipts/named-kernel.log records independent kernel replay of the nine
  new declarations from Init and PTProjected, comparing all five theorem
  types and proofs. receipts/axioms.log and receipts/types.log bind the
  declarations to the exact source and object hashes. No warning exceptions.
  receipts/verification.log records the endpoint and manifest checks.
* Check the portable files from this directory with sha256sum -c SHA256SUMS.
  The complete portable checkpoint contains those files and SHA256SUMS.
