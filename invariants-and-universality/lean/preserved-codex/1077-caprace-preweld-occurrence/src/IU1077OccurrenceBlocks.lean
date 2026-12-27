import IU1077PreWeldReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Advance within the block of origin. An exterior position here is
numbered in the rendered order of the turned boundary. -/
def indexTurn : Equiv.Perm D.BlockIndex where
  toFun
    | .inl ⟨u,j⟩ => .inl ⟨u,D.localNext u j⟩
    | .inr k => .inr (cyclicNext k)
  invFun
    | .inl ⟨u,j⟩ => .inl ⟨u,cyclicPrev j⟩
    | .inr k => .inr (cyclicPrev k)
  left_inv := by
    rintro (⟨u,j⟩|k) <;> simp only [localNext,prev_next]
  right_inv := by
    rintro (⟨u,j⟩|k) <;> simp only [localNext,next_prev]

def blockNext : Equiv.Perm D.Occ :=
  D.blockIndexEquiv.symm.trans (D.indexTurn.trans D.blockIndexEquiv)

theorem blockNext_face (u : D.Face) (j : D.LocalCorner u) :
    D.blockNext (D.localOcc u j) = D.localOcc u (D.localNext u j) ∧
    D.blockNext.symm (D.localOcc u j) = D.localOcc u (cyclicPrev j) := by
  change D.blockOcc (D.indexTurn (D.blockOrigin (D.localOcc u j))) = _ ∧
    D.blockOcc (D.indexTurn.symm (D.blockOrigin (D.localOcc u j))) = _
  rw [D.blockOrigin_local]
  exact ⟨rfl,rfl⟩

theorem blockNext_exterior (k : Fin D.perimeter.length) :
    D.blockNext (D.site (D.onExterior k)) = D.site (D.onExterior (cyclicNext k)) ∧
    D.blockNext.symm (D.site (D.onExterior k)) = D.site (D.onExterior (cyclicPrev k)) := by
  change D.blockOcc (D.indexTurn (D.blockOrigin (D.site (.inr k.rev)))) = _ ∧
    D.blockOcc (D.indexTurn.symm (D.blockOrigin (D.site (.inr k.rev)))) = _
  rw [D.blockOrigin_exterior]
  exact ⟨rfl,rfl⟩

theorem blockNext_border (k : Fin D.perimeter.length) :
    D.blockNext (D.site (.inr k)) = D.site (.inr (cyclicPrev k)) ∧
    D.blockNext.symm (D.site (.inr k)) = D.site (.inr (cyclicNext k)) := by
  have h : ∀ i : Fin D.perimeter.length,
      D.blockNext (D.site (.inr i)) = D.site (.inr (cyclicPrev i)) := by
    intro i
    have he := (D.blockNext_exterior i.rev).1
    simpa only [onExterior,← prev_rev,Fin.rev_rev] using he
  refine ⟨h k,D.blockNext.injective ?_⟩
  rw [Equiv.apply_symm_apply,h,prev_next]

theorem blockNext_border_wrap (hp : 0 < D.perimeter.length) :
    let first : Fin D.perimeter.length := ⟨0,hp⟩
    let last : Fin D.perimeter.length := ⟨D.perimeter.length-1,by omega⟩
    D.blockNext (D.site (.inr first)) = D.site (.inr last) ∧
    D.blockNext.symm (D.site (.inr last)) = D.site (.inr first) := by
  intro first last
  have e : D.blockNext (D.site (.inr first)) = D.site (.inr last) :=
    (D.blockNext_border first).1
  exact ⟨e,by rw [← e,Equiv.symm_apply_apply]⟩

theorem blockNext_border_singleton (hp : D.perimeter.length = 1) (k : Fin D.perimeter.length) :
    D.blockNext (D.site (.inr k)) = D.site (.inr k) ∧
    D.blockNext.symm (D.site (.inr k)) = D.site (.inr k) := by
  have e : cyclicPrev k = k := by
    apply Fin.ext
    have h := k.isLt
    simp only [cyclicPrev]
    split <;> omega
  have h := (D.blockNext_border k).1
  rw [e] at h
  exact ⟨h,D.blockNext.injective (by rw [Equiv.apply_symm_apply,h])⟩

theorem normalAfter_blockNext (i : D.Occ) :
    D.normalAfter i = D.normalBefore (D.blockNext i) := by
  obtain ⟨⟨u,j⟩|k,rfl⟩ := D.blockOcc_surjective i
  · rw [blockOcc,(D.blockNext_face u j).1,(D.normal_face u j).2,(D.normal_face u _).1]
  rw [blockOcc,(D.blockNext_exterior k).1,(D.normal_exterior k).2,(D.normal_exterior _).1]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
