import MBV.BdNames

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 400000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

/-- The first cut large enough for the degree alphabet, or its successor
if the cut is exceptional, supplies both the power and the table bank. -/
theorem ProductConclusions.body_cut {κ : Cardinal.{u}} {A : GroundScale κ 0}
    {S : Set (Index κ)} {d : ∀ i, Factor (A.ν i)}
    (pc : ProductConclusions A S d) (hκ : κ.IsSingular)
    (g : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    {ρ : Cardinal.{u}} (hr : ρ.IsSingular) (nf : ℵ_ ρ.ord ≠ ρ) :
    ∃ θ, ℵ₀ ≤ θ ∧ θ < ρ ∧ #(DegCode ρ) ≤ θ ∧ (∀ i, A.ν i ≠ θ) ∧
      ExactPower (ProductOrder d) θ (succ θ) ∧ Bank (ProductOrder d) θ (succ θ) := by
  obtain ⟨α,he,lt⟩ := nonfixed_index hr nf
  let a := α.card + ℵ₀
  have cut : ∃ θ, a ≤ θ ∧ θ < ρ ∧ ∀ i, A.ν i ≠ θ := by
    by_cases h : ∃ i, A.ν i = a
    · obtain ⟨i,hi⟩ := h
      refine ⟨succ a,le_succ _,hr.isSuccLimit.succ_lt lt,?_⟩
      intro j hj
      exact A.no_consecutive i j (by rw [hi,hj])
    exact ⟨a,le_rfl,lt,not_exists.mp h⟩
  obtain ⟨θ,hθ,below,ordinary⟩ := cut
  have inf : ℵ₀ ≤ θ := (self_le_add_left _ _).trans hθ
  exact ⟨θ,inf,below,(deg_size he).trans hθ,ordinary,pc.powers.2 θ inf ordinary,
    ordinary_bank (A := A) hκ d g θ inf ordinary⟩

/-- The single receiver attains the positive lower bound. -/
theorem Wood.one_of_cover {ρ : Cardinal.{u}} {P : Type u} [Preorder P]
    {l : Levels ρ} {c : PosetRO P} (lo : 1 ≤ Wood.number l c)
    (cov : Wood.Cover l (ULift.{u} Unit) c) : Wood.number l c = 1 := by
  apply le_antisymm _ lo
  apply csInf_le'
  exact ⟨ULift.{u} Unit,by simp,cov⟩

#check ProductConclusions.body_cut
#check Wood.one_of_cover
#print axioms ProductConclusions.body_cut
#print axioms Wood.one_of_cover
end MixedBV
end
