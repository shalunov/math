import IUMarkedOrbitKechrisLouveauStock

namespace InvariantsUniversality
open Set Function Topology TopologicalSpace

theorem gdelta_polish_subtype {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {S : Set X} (hS : IsGδ S) : PolishSpace S := by
  obtain ⟨U,hU,rfl⟩ := hS.eq_iInter_nat
  let (n : ℕ) : PolishSpace (U n) := (hU n).polishSpace
  let W : Set (∀ n,U n) := {z | ∀ n,(z n).val=(z 0).val}
  have hW : IsClosed W := by
    rw [show W=⋂ n,{z : (∀ n,U n) | (z n).val=(z 0).val} by ext z; simp [W]]
    exact isClosed_iInter fun n=>isClosed_eq
       (continuous_subtype_val.comp (continuous_apply n))
       (continuous_subtype_val.comp (continuous_apply 0))
  let : PolishSpace W := hW.polishSpace
  let e : (⋂ n,U n) ≃ₜ W := {
    toFun := fun x=>⟨fun n=>⟨x.val,mem_iInter.mp x.property n⟩,fun _=>rfl⟩
    invFun := fun z=>⟨(z.val 0).val,mem_iInter.mpr fun n=>(z.property n) ▸ (z.val n).property⟩
    left_inv := fun _=>rfl
    right_inv := fun z=>Subtype.ext (funext fun n=>Subtype.ext (z.property n).symm)
    continuous_toFun := (continuous_pi fun _=>continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp ((continuous_apply 0).comp
      continuous_subtype_val)).subtype_mk _
  }
  exact e.isClosedEmbedding.polishSpace

end InvariantsUniversality

#print axioms InvariantsUniversality.gdelta_polish_subtype
