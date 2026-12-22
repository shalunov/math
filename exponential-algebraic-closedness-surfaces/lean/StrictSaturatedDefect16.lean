module
public import StrictDefectEnlargement16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

variable {W:Set (Point n)} {R:Point n→Prop} {X:Set (Vec n)}
theorem choose_saturated (hq:Generic V q)(sf:Surface V)(M:FiberModel V R W)(bad:FiberDefect W X):
    ∃m,∃C:Rows m n,Sat C ∧ DefRows W X C ∧∀r, r < m → ∀D:Rows r n,¬DefRows W X D:=by
  obtain ⟨m,B,hb,low⟩:=minimal_rows M bad
  obtain ⟨F,pf,ker,_⟩:=original_minimal_equation hq sf M B hb low
  obtain ⟨r,D,C,eq,sat,din⟩:=split_range B
  obtain ⟨p,lt,bi,ann,_⟩:=hb
  have di:Indep D:=by
    intro y;obtain ⟨x,hx⟩:=bi y;rw [eq,add_comp] at hx;exact ⟨_,hx⟩
  have size:r=m:=by
    have hl:=LinearMap.finrank_le_finrank_of_injective (f:=D.mulVecLin) din
    have hr:=LinearMap.finrank_le_finrank_of_surjective (complex_surj di)
    simp at hl hr;exact le_antisymm hl hr
  subst r
  have dc:Function.Injective (addMap D):=Matrix.mulVec_injective_of_isUnit (Matrix.mulVec_surjective_iff_isUnit.mp (complex_surj di))
  obtain ⟨Z,cz⟩:=sat
  have ci:Indep C:=fun y=>⟨addMap Z y,(add_comp C Z y).symm.trans (cz ▸ add_one y)⟩
  have z:= (ker F).mpr (dvd_refl F)
  rw [eq] at z
  obtain ⟨_,hi⟩:=enlarged_rank hq sf M C ci p lt D (integral_inj D di) F pf.ne_zero z
  refine ⟨m,C,⟨Z,cz⟩,⟨p,lt,ci,?_,mt (M.ranks m C m).mp hi⟩,low⟩
  intro x xs;apply dc
  have zz:=ann x xs
  rw [eq,add_comp] at zz
  rw [zz];funext i;simp [addMap,lin]
end EAC.ResultI.Weighted15.Block16
end
