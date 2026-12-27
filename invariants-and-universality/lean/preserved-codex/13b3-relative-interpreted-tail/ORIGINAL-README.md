# Tail-type interpretation on the same ordinal sequence

The new source is src/IUActualRelativeInterpretedTail.lean. The sole
direct import IUActualRelativeInterpretedCut has Git blob
8452c727fee15f529d080d09b4d04b08a3ecf4ed at shalunov/math commit
46e48d0472daa14c393ad42e6d186b1cdf1920f9 under
invariants-and-universality/lean/preserved-codex/13b3-relative-interpreted-cut/src/.
That public source matches the retained provider byte for byte. The ordered
manifest records the 23 original providers and this new module last.

## Scope and inputs

Geometry-of-Measure-Extensions.tex at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9,
lines 3585–3590. The namespace is IU.CardinalFoundation.Relative.Internal.World.
W is the original World, with LevelObservation, inaccessible cardinal, goodness
for bounded predicates at κ.ord and the bound on W.A. Write X = W.level W.A W.κ.ord.
The application fixes W.A = TwoTracks.pack E r γ A for E on d.ToType,
r : d.ToType and A ⊆ γ.toZFSet. No second witness to goodness is sought.

## Declarations

* retypePoints, retypePoints_val and retypePoints_increasing transport an
  ordinal-valued embedding to W.level A W.κ.ord by changing its membership
  proofs. Every index, underlying set and increasing comparison is preserved.
* lift_tail_slots lifts each fixed or moving slot through the actual subset.
  interpretedTail takes the supplied p, its ordinal law and TailType W.A p.
  It applies the original TailType at the given arity to Interpretation.translate
  and reads back both valuations using Interpretation.realize_translate.
* interpretedPointCut derives d < i, γ < i, A ∩ i.toZFSet = A and both
  elementary conclusions at the original i from the packed elementary cut.
* interpretedSequence receives the three original Good clauses for p.
  It returns the retyped q, pointwise equality of underlying values,
  EarlyPoints W.level A γ W.κ.ord q and a common ordinal at each index
  witnessing both elementary cuts.
* packedEarlyPoints takes the sequence once from W.good W.A using W.bound
  and W.small. Its output exhibits both embeddings, their equality on values,
  the packed increasing and tail laws, the decoded EarlyPoints and the
  original and decoded cuts at each common ordinal.
* interpretedGood packages that q in the original Good W.level A W.κ.ord.

No Skolem hull, remarkable type, forcing transfer, sharp or full numbered
theorem is claimed.

## Verification

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
Strict trust-zero compilation with both implicit options disabled, warnings
fatal and kernel checking enabled, native compilation, fresh named kernel
replay of only this module and the separate axiom audit all exited zero.
The audit names all nine declarations and expands all eight theorem proofs.
The axiom union is propext, Classical.choice and Quot.sound.

The directories and scripts record the original build paths. SHA256SUMS
lists the entire original checkpoint, including four generated outputs
retained only on the build computer. ARCHIVE-SHA256SUMS indexes all other
archive members. All archived members are text. No generated binaries,
stock caches or prior public sources are included.
