import MBV.BpFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
variable {κ θ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
    {d : ∀ i, Factor (A.ν i)}

/-- Use the existing spacing calculation on the original powers of d.
This also records the ground equation separately from the Boolean one. -/
theorem ProductConclusions.diameter_cut (pc : ProductConclusions A S d)
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hr : ρ.IsSingular) :
    ∃ θ, ρ.ord.cof < θ ∧ θ < ρ ∧ (2 : Cardinal) ^ θ = succ θ ∧
      ExactPower (ProductOrder d) θ (succ θ) := by
  obtain ⟨t,lo,hi,h⟩ := pc.powers.gch_between hr
  have inf : ℵ₀ ≤ ρ.ord.cof := Ordinal.aleph0_le_cof_iff.mpr
    (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hr.aleph0_le))
  exact ⟨t,lo,hi,gch _ (inf.trans lo.le),h⟩

/-- At a fixed point the original palette still has ρ distinct entries
after discarding all colors through the cut. -/
theorem above_cut_palette (hr : ρ.IsSingular) (fixed : ℵ_ ρ.ord = ρ) (ht : θ < ρ) :
    ∃ b : V → Cardinal.{u}, Function.Injective b ∧ (∀ k, θ < b k) ∧ ∀ k, b k < ρ := by
  let t := (succ θ).ord
  have h : t < ρ.ord := ord_lt_ord.mpr (hr.isSuccLimit.succ_lt ht)
  refine ⟨fun x => ℵ_ (t + x.toOrd.val),?_,?_,?_⟩
  · intro x y eq
    have e := Cardinal.aleph.injective eq
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    exact add_left_cancel e
  · intro k
    exact (lt_succ θ).trans_le ((le_aleph_ord _).trans (aleph_le_aleph.mpr (self_le_add_right _ _)))
  intro k
  apply LT.lt.trans_eq _ fixed
  apply aleph_lt_aleph.mpr
  rw [Cardinal.lt_ord,Ordinal.card_add]
  exact Cardinal.add_lt_of_lt hr.aleph0_le (Cardinal.lt_ord.mp h)
    (Cardinal.lt_ord.mp k.toOrd.property)

#print axioms ProductConclusions.diameter_cut
#print axioms above_cut_palette
end MixedBV
end
