# A single marked ordinal track on the relative level

The sole new source is src/IUActualRelativeTrackWidth.lean.
The only direct import is IUActualRelativeAddressTrack from shalunov/math
at 1f3b5922a98ff4b552102639df169d521d3bae38 in
invariants-and-universality/lean/preserved-codex/13b3-relative-bounded-address-track/src/
with Git blob 894a0a3ce09457eaa03964a2fce29b7deb19914e.
The ordered manifest records 16 frozen input identities and the new output.

## Scope

The original IU.CardinalFoundation.Relative.Internal.World W supplies the
carrier X = W.level W.A W.κ.ord and its own membership and predicate language.
World.read_singleTrack takes t in X together with the external identification
of t.val as Presentation.ordinalTrack E r. The ordinal width is bounded
because the delimiter belongs to the supplied track.

trackMarkersFormula takes [track, greatest member, second greatest member].
The greatest is the root tag and the next is the square delimiter. Separation
removes the first marker inside X. trackWidthFormula takes [track, width].
It tests the second marker by the existing mulFormula and excludes zero.
singleTrackFormula takes [track, relation, root]. It binds the unique width
and uses the original addressTrackFormula. The readout of a genuine track
is exactly Inside.ordRelation E and the ordinal representing r.
The theorems cover width one, the absence of a width-zero presentation,
and explicit construction of the two-marker track for an empty relation.
No recognition of arbitrary codes or two-track recovery is asserted.
The proof does not address forcing or sharp preservation.

## Checks

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The original scripts record the environment and source bindings. Only the
new module was compiled and replayed. The independent audit covers 36 names
and expands 31 theorem proofs. The checkpoint SHA256SUMS includes identities
of the four generated outputs in out/ retained solely in the original worker.
ARCHIVE-SHA256SUMS covers every other archive member. Prior sources, compiled
outputs and caches are omitted.
