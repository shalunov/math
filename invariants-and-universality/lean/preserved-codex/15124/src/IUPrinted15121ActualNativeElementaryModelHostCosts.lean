import Mathlib.ModelTheory.Bundled

open FirstOrder
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector

universe u v w

/-- Actual host rosters of nonempty models of one fixed native
first-order theory. Both carrier bounds and the common roster
cardinal are independent; the arrows are genuine elementary embeddings. -/
def ActualElementaryModelHostCosts {L : Language.{v,w}} (T : L.Theory)
    («λ» κ : Cardinal.{u}) : Set Cardinal.{u} :=
  {c | ∃ (I : Type u) (f : I → Language.Theory.ModelType.{v,w,u} T), #I = c ∧
    (∀ i, #(f i).Carrier ≤ κ) ∧
    ∀ N : Language.Theory.ModelType.{v,w,u} T, #N.Carrier ≤ «λ» →
      ∃ i, Nonempty (N ↪ₑ[L] f i)}

theorem actualElementaryModelHostCosts_one_le {L : Language.{v,w}} (T : L.Theory)
    {«λ» κ c : Cardinal.{u}} (N : Language.Theory.ModelType.{v,w,u} T) (hN : #N.Carrier ≤ «λ»)
    (hc : c ∈ ActualElementaryModelHostCosts T «λ» κ) : 1 ≤ c := by
  obtain ⟨I,f,rfl,_,hits⟩ := hc
  obtain ⟨i,_⟩ := hits N hN
  exact Cardinal.one_le_iff_ne_zero.2 (Cardinal.mk_ne_zero_iff.2 ⟨i⟩)

end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actualElementaryModelHostCosts_one_le
