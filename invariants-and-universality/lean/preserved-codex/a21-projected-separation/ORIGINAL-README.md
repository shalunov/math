# Depth-two projected separation

Import PTProjected. The namespace is ToralAbC.Symbolic.DepthTwo.
The checked endpoint in src/PTProjected.lean, line 37, is projected_separation.
It applies to two distinct pairs of length-two histories and actual stage-two
rows, with arbitrary in-range physical crop offsets and lengths T,U satisfying
q₂ ≤ 16T and q₂ ≤ 16U. Both complete-occurrence prewords are nonempty and
their fbar is at least 2/3. The label is the actual pair of previous history
and old row. The conclusion is limited to these projected lists. It makes no
assertion about arbitrary label maps, a physical metric bound, quotient
separation, any greater depth, Q6 or the numbered result in Appendix A.2.1.

## Checked intermediate bounds

PTSeen and PTRow identify the only possible visible coordinate at prefix
length two using the pinned decoder and the earlier node_zero. The observed
subgroup lies in the image of the level-zero shift. Its nonzero differences
come from the single vector supported at [0] with value one and flip the
orientation. Distinct inputs therefore have unequal anchors or opposite
directions. Each side has its own actual push, with equality within a fine
cell read through Expansion.translate_cells.

PTRoster and PTTrack retain the physical occurrence order through
Replacement.Input.complete, trim and Input.preword. The absolute occurrence
index is the rounded-up core offset plus the local position. Dividing by
the copy count c = ell₁ − 1 and reducing modulo Rule.length e 1 recovers the
physical column. The tracks themselves are strictly increasing globally.
With x,y the two projected lengths, S = x+y, b = c times the actual fine
length and P = c times Rule.length e 1, PTWindow and PTLength give

* ell₁ ≥ 1091, P ≥ 4096b, P ≤ 32x, P ≤ 32y and S ≥ 256b.
* q₁ S ≥ T+U − floor((T+U)/ell₁) − 8q₁ using natural subtraction.

PTStamp, PTCell and PTPaint use the lifted streams, the existing coloring
and DepthOne.Fine.encoded_rate on unequal-rank cells. In each pair of turns
the increasing streams can have at most one equal-rank pair of fine cells.
PTCollision charges it once across all colors. PTBudget adds the two costs.
For any actual projected matching of m pairs, projected_cost at line 13 gives

    512m ≤ 67S + 128c + 9b + 512b (floor(x/P) + floor(y/P) + 3).

Under the physical guards projected_match at line 27 gives 6m ≤ S.
The final theorem uses the attained maximum.

## Provenance and verification

The original environment uses Lean 4.35.0 and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. The only direct external module
besides Init is the retained SILabels from SeedIdentity, blob
2ec1f9cb4be7343206cde4078a4a695496ee66ec. It carries FAAnchor, blob
bb5b836607951a36122f7a2d09fb6085d23fd9df, identified by the owner at
shalunov/math 461b1577c50c24003c5dc5df6b21c1c9d069a243.
BRNames has blob b28fce313c09fa57b70e9cdeeb0d8d16ef48c81e at
cfacdbc92e354d4e8bb69b31e30f2c812b5ec7af. All dependencies were read locally.
The frozen check hashed the supplied inputs before and after this work.
No earlier provider was recompiled or replayed.

* checks/order records the strict build and named comparison order.
  modules-order records the actual import order from the endpoint. PTRow
  precedes PTRoster in that order. Both dependences are satisfied in both orders.
* source.sha256, objects.sha256 and lengths.tsv identify the 12 new sources
  and corresponding verified objects. The first 4562 module records and
  13510 object-part records are byte-identical to the SeedIdentity prefix.
  pins.tsv, providers.tsv, provider-objects.tsv, public-providers.tsv and
  carry-providers.tsv identify the sources and objects in the imported closure.
* Each compiler-* log binds the exact source to a trust-zero, fatal-warnings
  invocation. Each kernel-* log records a leanchecker replay of that new
  module from its imports. No warning exceptions were used.
* checks/NamedReplay.lean imports the retained base with trust zero and
  replays all 107 new declarations together, comparing type and proof of
  every one of the 51 explicitly named theorems. receipts/named-kernel.log,
  receipts/axioms.log and receipts/types.log record the independent replay,
  standard axiom checks and the literal types and 50 definitions.
* receipts/closure.log records the full 4574-module, 13522-object-part
  byte check. receipts/verification.log binds the endpoint and receipts.
  checks/ contains the actual drivers. They use env.sh and the retained
  local provider roots. The portable index excludes dev/ and verified/
  binaries. All original verified objects remain in place separately.

The portable checkpoint is the set of files in SHA256SUMS plus that index.
Check those bytes with sha256sum -c SHA256SUMS from this directory.
