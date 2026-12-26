import MBV.FixedFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P V W T : Type u} [Preorder P]
local notation "B" => PosetRO P

/-- Where a single neighborhood both contains a copy of W and can be
listed by T, reading that copy through the list covers W with T rows.
The rows are functional even away from this joint event. -/
theorem degree_rows {D : V → B} (a : Fill D W) (u : LocalList D T) :
    ∃ F : T → W → B,
      (∀ r x y, x ≠ y → Disjoint (F r x) (F r y)) ∧
      a.piece ⊓ u.piece ≤ ⨅ x, ⨆ r, F r x := by
  let F (r : T) (x : W) := ⨆ v, a.piece ⊓ a.f x v ⊓ u.read r v
  refine ⟨F,?_,?_⟩
  · intro r x y ne
    apply disjoint_iff_inf_le.2
    unfold F
    rw [iSup_inf_eq]
    apply iSup_le
    intro v
    rw [inf_iSup_eq]
    apply iSup_le
    intro w
    rcases eq_or_ne v w with rfl|h
    · exact (inf_le_inf inf_le_left (inf_le_left.trans inf_le_right)).trans
        (a.inj x y v ne).le
    exact (inf_le_inf inf_le_right inf_le_right).trans (disjoint_iff_inf_le.1 (u.single r v w h))
  · apply le_iInf
    intro x
    apply (le_inf le_rfl (inf_le_left.trans (a.total x))).trans
    rw [inf_iSup_eq]
    apply iSup_le
    intro v
    have cov : a.piece ⊓ u.piece ⊓ (a.f x v ⊓ D v) ≤ ⨆ r, u.read r v :=
      (inf_le_inf inf_le_right inf_le_right).trans (u.covers v)
    apply (le_inf (inf_le_inf inf_le_left inf_le_left) cov).trans
    rw [inf_iSup_eq]
    exact iSup_mono fun r => le_iSup (fun w => a.piece ⊓ a.f x w ⊓ u.read r w) v

/-- The exact degree test is taken in the full ambient host. -/
def degreeAt (D : V → B) (b : Cardinal.{u}) : B :=
  lowerDegree D (DeltaCount.Stage b) ⊓ upperDegree D (DeltaCount.Stage b)

/-- One slot in the list of neighbors of the proposed image of the root.
The candidate color k indexes a degree, not a name of a vertex. -/
def slotDegree {ρ : Cardinal.{u}} (b : DeltaCount.Stage ρ → Cardinal.{u})
    (H : BooleanSimpleGraph B V) (v : V) (r : Index ρ) (k : DeltaCount.Stage ρ) : B :=
  ⨆ z, (ports (H.bit v) (Index ρ)).atSlot r z ⊓ degreeAt (H.bit z) (b k)

#print axioms degree_rows
#print axioms slotDegree
end MixedBV
end
