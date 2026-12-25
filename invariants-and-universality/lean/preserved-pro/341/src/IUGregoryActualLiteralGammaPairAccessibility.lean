import IUGregoryActualCanonicalSharedTypedRawShape

namespace InvariantsUniversality.GregoryFragment
universe gammaLiteralWellFounded

theorem ModelsSetPair.gammaLiteral_accessible_of_components
    {D : Type gammaLiteralWellFounded} {R : D→D→Prop} {p x y : D}
    (h : ModelsSetPair R p x y) (hx : Acc R x) (hy : Acc R y) :
    Acc R p := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  have hS : Acc R s := by
    refine .intro _ ?_
    intro z hz
    exact ((hs z).mp hz).symm ▸ hx
  have hT : Acc R t := by
    refine .intro _ ?_
    intro z hz
    rcases (ht z).mp hz with rfl|rfl
    · exact hx
    · exact hy
  refine .intro _ ?_
  intro z hz
  rcases (hp z).mp hz with rfl|rfl
  · exact hS
  · exact hT

end InvariantsUniversality.GregoryFragment
