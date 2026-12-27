# Two marked ordinal tracks in the relative level

The only new source is src/IUActualRelativeTwoTracks.lean.
The sole direct import is IUActualRelativeTrackWidth from shalunov/math
at 96f40bf0474f9db341a576d6939d36a461b0c2d8 in
invariants-and-universality/lean/preserved-codex/13b3-relative-single-track-width/src/
with Git blob 50ceefc7f885a9879023cd65e4a98c8597a5fc63.
The ordered manifest records 17 frozen input identities and the new output.

## Scope and conventions

This is the two-track coding prerequisite at Geometry-of-Measure-Extensions.tex
lines 3582–3590, Git blob da972ca469bce352e9ab5ee6363e88fdb1e833f6.
The chosen coding uses left ordinal multiplication, with 2 * ξ for
Presentation.ordinalTrack E r and 2 * ξ + 1 for Mark.marked γ A.
The latter set includes the delimiter γ. TwoTracks.bounded_pack proves
that all positions and tags are below the inaccessible initial ordinal.

In IU.CardinalFoundation.Relative.Internal, TwoTracks.read_twoTracks takes
LevelObservation, inaccessibility, the printed goodness hypothesis, an
ordinal width a and bound γ below κ.ord, a relation E on a.ToType, a root
r of that type and A contained in the ordinal γ. It constructs the bounded
predicate B and uses the literal X = level B κ.ord. The proof derives B in X,
constructs the successor of the union of B, and separates the two tracks
inside X. No decoded track membership is required as an assumption.

splitTracksFormula has outputs [presentation, marked predicate].
twoTracksFormula has outputs [width, relation, root, predicate bound, predicate].
Both formulas read the interpreted predicate. The unique five outputs are
the ordinal a, Inside.ordRelation E, the ordinal of r, the ordinal γ and A.
The proof covers empty A at bound zero, width one and the impossibility of
a proposed width zero. No assertion about arbitrary unmarked codes, forcing
transfer, or sharp preservation is made.

## Evidence

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The scripts record the original local environment. Only the new source was
compiled and replayed. The audit covers 68 names and expands 53 theorem proofs.
SHA256SUMS includes identities for the four generated outputs retained only
in the original worker. ARCHIVE-SHA256SUMS covers every other archive member.
Prior sources, compiled outputs and caches are omitted.
