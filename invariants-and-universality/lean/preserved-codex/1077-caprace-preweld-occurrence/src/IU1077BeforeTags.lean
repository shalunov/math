import IU1077OccurrenceMoves
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem before_nonroot (v : D.NormalCorner) :
    (∃ i : D.Occ, D.normalBefore i = v) ↔ v ≠ D.rootTag := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (D.normal_ends_ne_root i).1
  intro h
  rcases v with ⟨u,q⟩|k|⟨⟩
  · induction q using Quot.inductionOn with
    | _ j => exact ⟨D.localOcc u j,(D.normal_face u j).1⟩
  · exact ⟨D.site (D.onExterior k),(D.normal_exterior k).1⟩
  exact (h rfl).elim

theorem before_cross_face {u v : D.Face} (hne : u ≠ v)
    (i : D.LocalCorner u) (j : D.LocalCorner v) :
    D.normalBefore (D.localOcc u i) ≠ D.normalBefore (D.localOcc v j) := by
  rw [(D.normal_face u i).1,(D.normal_face v j).1]
  exact fun h => hne (Sigma.mk.inj (Sum.inl.inj h)).1

theorem before_cross_exterior (u : D.Face) (j : D.LocalCorner u) (k : Fin D.perimeter.length) :
    D.normalBefore (D.localOcc u j) ≠ D.normalBefore (D.site (.inr k)) := by
  rw [(D.normal_face u j).1,(D.normal_border k).1]
  exact Sum.inl_ne_inr

theorem before_local_eq (u : D.Face) (j k : D.LocalCorner u) :
    D.normalBefore (D.localOcc u j) = D.normalBefore (D.localOcc u k) ↔
    D.z u j = D.z u k := by
  rw [(D.normal_face u j).1,(D.normal_face u k).1,← D.local_class_iff]
  constructor
  · exact fun h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
  exact fun h => congrArg (fun q : D.LocalVertex u => (Sum.inl ⟨u,q⟩ : D.NormalCorner)) h

theorem before_exterior_iff (k : Fin D.perimeter.length) (i : D.Occ) :
    D.normalBefore i = D.exteriorTag k ↔ i = D.site (D.onExterior k) := by
  constructor
  · intro e
    obtain ⟨⟨u,j⟩|l,rfl⟩ := D.blockOcc_surjective i
    · rw [blockOcc,(D.normal_face u j).1] at e
      exact (Sum.inl_ne_inr e).elim
    rw [blockOcc,(D.normal_exterior l).1] at e
    have h : l = k := Sum.inl.inj (Sum.inr.inj e)
    rw [h]
    rfl
  rintro rfl
  exact (D.normal_exterior k).1

theorem before_border_iff (k : Fin D.perimeter.length) (i : D.Occ) :
    D.normalBefore i = D.normalBefore (D.site (.inr k)) ↔ i = D.site (.inr k) := by
  rw [(D.normal_border k).1,D.before_exterior_iff,onExterior,Fin.rev_rev]

theorem before_face_iff (u : D.Face) (q : D.LocalVertex u) (i : D.Occ) :
    D.normalBefore i = .inl ⟨u,q⟩ ↔
    ∃ j : D.LocalCorner u, i = D.localOcc u j ∧ D.z u j = D.localEquiv u q := by
  constructor
  · intro h
    obtain ⟨⟨v,j⟩|k,rfl⟩ := D.blockOcc_surjective i
    · rw [blockOcc,(D.normal_face v j).1] at h
      have e := Sigma.mk.inj (Sum.inl.inj h)
      obtain ⟨rfl,he⟩ := e
      exact ⟨j,rfl,congrArg (D.localEquiv v) (eq_of_heq he)⟩
    rw [blockOcc,(D.normal_exterior k).1] at h
    exact (Sum.inl_ne_inr h.symm).elim
  rintro ⟨j,rfl,hj⟩
  have he : D.localClass u j = q := (D.localEquiv u).injective hj
  rw [(D.normal_face u j).1,faceTag,he]

theorem before_eq_iff (i j : D.Occ) :
    D.normalBefore i = D.normalBefore j ↔
    (∃ u : D.Face, ∃ a b : D.LocalCorner u, D.blockOrigin i = .inl ⟨u,a⟩ ∧
      D.blockOrigin j = .inl ⟨u,b⟩ ∧ D.z u a = D.z u b) ∨
    (∃ k : Fin D.perimeter.length, i = D.site (.inr k.rev) ∧ j = D.site (.inr k.rev)) := by
  constructor
  · intro h
    obtain ⟨⟨u,b⟩|k,rfl⟩ := D.blockOcc_surjective j
    · rw [blockOcc,(D.normal_face u b).1] at h
      obtain ⟨a,rfl,e⟩ := (D.before_face_iff u (D.localClass u b) i).mp h
      exact .inl ⟨u,a,b,D.blockOrigin_local u a,D.blockOrigin_local u b,e⟩
    rw [blockOcc,(D.normal_exterior k).1] at h
    exact .inr ⟨k,(D.before_exterior_iff k i).mp h,rfl⟩
  rintro (⟨u,a,b,hi,hj,h⟩|⟨k,rfl,rfl⟩)
  · rw [← D.blockOrigin_occ i,← D.blockOrigin_occ j,hi,hj]
    exact (D.before_local_eq u a b).mpr h
  rfl

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
