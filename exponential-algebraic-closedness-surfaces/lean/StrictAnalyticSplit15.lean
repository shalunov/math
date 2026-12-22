module
public import StrictAnalyticImplicit14
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- A rectangular linear map has a continuous generalized inverse. -/
theorem generalized_inverse (L : E →L[ℂ] F) :
    ∃ P : F →L[ℂ] E, (∀ x, L (P (L x))=L x) ∧ ∀ z,P (L (P z))=P z := by
  let T := L.toLinearMap
  obtain ⟨j,hj⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨q,hq⟩ := T.range.subtype.exists_leftInverse_of_injective T.range.ker_subtype
  have jl (u : T.range) : T (j u)=u := congrArg Subtype.val (LinearMap.congr_fun hj u)
  have qj (u : T.range) : q u.val=u := LinearMap.congr_fun hq u
  refine ⟨(j.comp q).toContinuousLinearMap,fun x=>?_,fun z=>?_⟩
  · change T (j (q (T.rangeRestrict x).val))=_
    rw [qj,jl]; rfl
  · change j (q (T (j (q z)))) = j (q z)
    rw [jl,qj]

def linearRank (L : E →L[ℂ] F) : ℕ := finrank ℂ L.toLinearMap.range

theorem composite_kernel {L : E →L[ℂ] F} {P : F →L[ℂ] E}
    (noLoss : linearRank L ≤ linearRank (P.comp L)) :
    (P.comp L).toLinearMap.ker = L.toLinearMap.ker := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact LinearMap.ker_le_ker_comp _ _
  have a := L.toLinearMap.finrank_range_add_finrank_ker
  have b := (P.comp L).toLinearMap.finrank_range_add_finrank_ker
  change finrank ℂ L.toLinearMap.range ≤ finrank ℂ (P.comp L).toLinearMap.range at noLoss
  omega

theorem generalized_linearRank {L : E →L[ℂ] F} {P : F →L[ℂ] E} (idL : ∀ x,L (P (L x)) = L x) :
    linearRank (P.comp L) = linearRank L := by
  have eq : (P.comp L).toLinearMap.ker = L.toLinearMap.ker := by
    apply le_antisymm _ (LinearMap.ker_le_ker_comp _ _)
    intro x hx
    change P (L x)=0 at hx
    change L x=0
    rw [←idL x,hx,map_zero]
  have a := L.toLinearMap.finrank_range_add_finrank_ker
  have b := (P.comp L).toLinearMap.finrank_range_add_finrank_ker
  rw [eq] at b
  exact Nat.add_right_cancel (b.trans a.symm)

theorem linearRank_comp_le {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] (A : F →L[ℂ] G) (B : E →L[ℂ] F) : linearRank (A.comp B) ≤ linearRank A :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

end EAC.ResultI.StrictCone
end
