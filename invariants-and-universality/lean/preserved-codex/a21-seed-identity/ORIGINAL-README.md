# Depth-one seed identity and arbitrary labels

Import SILabels. All the new theorems are in ToralAbC.Symbolic.DepthOne.
This is a local component for Appendix A.2.1.

* src/SISeed.lean line 25, seed_eq_iff. For all e, histories w and v of
  length one, and actual rows j and k, equality of the two seeds is
  equivalent to w = v and j = k.
* src/SILabels.lean line 9, apart_of_pair_ne. Every pair of distinct
  (history, row) inputs at depth one gives Replacement.Apart for the
  original decorated Rule.name at true, length (Rule.angle e 1).q,
  R = 16 and lower bound 1/2. The comparison requires distinct inputs.
* src/SILabels.lean line 24, oldApart_any_label. For every A : Type and
  every g from a depth-one history and its row to A, all depth-two
  histories and rows satisfy Replacement.OldApart e 1 g at R = 16
  and lower bound 1/8.

The last theorem applies to the old names at pairs of positions with
different g labels. For a constant g the premise of that implication
cannot occur. No positive estimate for projected lists, depth-two
physical names, later stages, Q6 or the numbered result is claimed.

## Proof and frozen inputs

The list decoder is Mathlib/Logic/Equiv/List.lean at Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679, Git blob
225de2132310bfac3c23f447f724356a619ac13c. The List.encodable instance
uses decodeList. Its zero case gives Encodable.decode_list_zero,
so the original node in IUTreeFamily.lean line 15 is [] at zero.

For any one-bit history, every candidate index for Branch.seen is zero
and the required positive length fails. SIOrigin uses the actual support
of a vector in Branch.GroupAt with coefficients in ZMod 2. Its support
is empty and the vector is zero. Both the vector and its negative give
zero shifts, and the shift has false flip bit. All generators of the
actual additive closure in Saturation.observed vanish. Saturation.coset
at y and x - y then recovers x = y from equality of origins. SISeed
uses the real equivalence on Rows.Tags, the inverse saturation code and
injectivity of the linked row cast to recover both components of a seed.

SILabels imports the earlier apart_of_seed_ne through the preceding
modules. A different label forces a different input pair, so the exact
depth-one 1/2 result applies, with a final weakening to 1/8. No earlier
separation arithmetic or block replacement proof was rebuilt or replayed.

## Verification and retained files

Lean 4.35.0, strict trust zero, warnings fatal, no warning exceptions.
The build order is SIOrigin, SISeed, SILabels. Three independent
leanchecker runs replayed the new modules. The named driver imported
only Init and FAAnchor into the base at trust zero. It checked name
collisions, new axioms and sorryAx, replayed the 15 fresh declarations
and compared the exact types and proofs of all 15 named theorems.
The separate axiom reports use at most propext, Classical.choice and
Quot.sound. The types receipt binds the heads and 20 definitions.

The frozen FAAnchor blob is bb5b836607951a36122f7a2d09fb6085d23fd9df.
The public provider table preserves the inherited pathspecs and Git
blobs. The carry table binds the original 11 Anchor and 10 FineAnchor
inputs. Both tables refer to locally verified original sources and
objects. No remote fetch was made. modules-order, providers.tsv and
provider-objects.tsv keep the entire FineAnchor import order, source
table and object table as byte-identical prefixes. The resulting totals
are 4562 ordered sources and 13510 object parts. The provider driver's
stdout is modules-order and its stderr is the empty receipts/providers.log.

SHA256SUMS lists the portable files except for the index itself. The
source and object manifests and lengths.tsv give the exact original
identities. receipts.sha256 covers the original verification evidence.
The compiled objects in verified stay local. The dev directory and old
provider sources are excluded. The check drivers record the original
runs and would overwrite the retained outputs if run again in place.
