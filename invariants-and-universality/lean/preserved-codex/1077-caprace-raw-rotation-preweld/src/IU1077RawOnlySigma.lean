import IU1077RawOnly
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem pre_sigma_rim (u : D.Face) (j : Fin 3) :
    D.normalAfter (D.site (D.onRim u j)) =
      D.normalBefore (D.site (D.sigma (D.onRim u j))) := by
  rw [onRim,D.sigma_triangle,site,site,← D.local_rim_pos,← D.local_rim_pos,
    (D.normal_face u _).2,(D.normal_face u _).1]
  exact congrArg (fun q : D.LocalVertex u => (Sum.inl ⟨u,q⟩ : D.NormalCorner))
    (D.local_triangle_edge u j)

theorem pre_sigma_border (k : Fin D.perimeter.length) :
    D.normalAfter (D.site (.inr k)) =
      D.normalBefore (D.site (D.sigma (.inr k))) := by
  rw [D.sigma_exterior,(D.normal_border k).2,(D.normal_border _).1]
  have h := prev_rev k.rev
  rw [Fin.rev_rev] at h
  rw [h,Fin.rev_rev]

/-- The successor equation holds in the disjoint sum itself. -/
theorem pre_sigma (a : D.Address) :
    D.normalAfter (D.site a) = D.normalBefore (D.site (D.sigma a)) := by
  rcases a with ⟨u,j⟩|k
  · exact D.pre_sigma_rim u j
  exact D.pre_sigma_border k

theorem pre_rim_wrap (u : D.Face) :
    D.normalAfter (D.site (D.onRim u 2)) = D.normalBefore (D.site (D.onRim u 0)) :=
  D.pre_sigma_rim u 2

theorem pre_border_wrap (h : 0 < D.perimeter.length) :
    let last : Fin D.perimeter.length := ⟨D.perimeter.length-1,by omega⟩
    D.normalAfter (D.site (.inr ⟨0,h⟩)) = D.normalBefore (D.site (.inr last)) ∧
    D.normalBefore (D.site (.inr last)) = D.exteriorTag ⟨0,h⟩ := by
  intro last
  constructor
  · rw [D.pre_sigma_border,D.exterior_wrap h]
  rw [(D.normal_border last).1]
  apply congrArg D.exteriorTag
  apply Fin.ext
  rw [Fin.val_rev]
  dsimp only [last]
  omega

theorem pre_border_singleton (h : D.perimeter.length = 1) (k : Fin D.perimeter.length) :
    D.normalAfter (D.site (.inr k)) = D.normalBefore (D.site (.inr k)) := by
  rw [D.pre_sigma_border,D.exterior_singleton h]

theorem pre_no_border (h : D.perimeter.length = 0) :
    IsEmpty (Fin D.perimeter.length) ∧
    ∀ a : D.Address, ∃ u j, a = D.onRim u j ∧
      D.normalAfter (D.site a) = D.normalBefore (D.site (D.onRim u (following j))) := by
  refine ⟨(D.empty_exterior h).1,?_⟩
  intro a
  obtain ⟨u,j,rfl⟩ := (D.empty_exterior h).2 a
  exact ⟨u,j,rfl,D.pre_sigma_rim u j⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
