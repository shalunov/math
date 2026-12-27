import IU1077JointCoverReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Unquotiented occurrences, indexed by face and local position, or by
the rendered position in the turned exterior block. -/
abbrev BlockIndex := (Σ u : D.Face, D.LocalCorner u) ⊕ Fin D.perimeter.length

def blockOcc : D.BlockIndex → D.Occ
  | .inl ⟨u,j⟩ => D.localOcc u j
  | .inr k => D.site (D.onExterior k)

theorem blockOcc_injective : Function.Injective D.blockOcc := by
  rintro (⟨u,i⟩|k) (⟨v,j⟩|l) he
  · by_cases h : u = v
    · subst v
      have e : i = j := D.local_injective u he
      rw [e]
    exact (D.local_disjoint u h i j he).elim
  · exact ((D.local_before_border u i l.rev).ne he).elim
  · exact ((D.local_before_border v j k.rev).ne he.symm).elim
  have e : (D.site (D.onExterior k)).val = (D.site (D.onExterior l)).val :=
    congrArg Fin.val he
  rw [(D.joint_exterior_site k).2.1,(D.joint_exterior_site l).2.1] at e
  exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel e))

theorem blockOcc_surjective : Function.Surjective D.blockOcc := by
  intro i
  rcases lt_or_ge i.val (D.offset D.faces.length) with h|h
  · obtain ⟨u,_,j,hj⟩ := D.joint_before_offset i _ le_rfl h
    exact ⟨.inl ⟨u,j⟩,hj⟩
  obtain ⟨k,_,hk⟩ := D.joint_after_offset i h
  exact ⟨.inr k,hk⟩

def blockIndexEquiv : D.BlockIndex ≃ D.Occ :=
  Equiv.ofBijective D.blockOcc ⟨D.blockOcc_injective,D.blockOcc_surjective⟩

def blockOrigin (i : D.Occ) : D.BlockIndex := D.blockIndexEquiv.symm i

theorem blockOrigin_occ (i : D.Occ) : D.blockOcc (D.blockOrigin i) = i :=
  D.blockIndexEquiv.apply_symm_apply i

theorem blockOrigin_local (u : D.Face) (j : D.LocalCorner u) :
    D.blockOrigin (D.localOcc u j) = .inl ⟨u,j⟩ :=
  D.blockIndexEquiv.symm_apply_apply (.inl ⟨u,j⟩)

theorem blockOrigin_exterior (k : Fin D.perimeter.length) :
    D.blockOrigin (D.site (.inr k.rev)) = .inr k :=
  D.blockIndexEquiv.symm_apply_apply (.inr k)

theorem blockOrigin_interval (i : D.Occ) (u : D.Face) :
    (∃ j, D.blockOrigin i = .inl ⟨u,j⟩) ↔
    D.offset u.val ≤ i.val ∧ i.val < D.offset (u.val+1) := by
  constructor
  · rintro ⟨j,h⟩
    have he := D.blockOrigin_occ i
    rw [h] at he
    rw [← he]
    exact D.local_bounds u j
  intro h
  obtain ⟨j,rfl,_⟩ := (D.local_range u i).mpr h
  exact ⟨j,D.blockOrigin_local u j⟩

theorem blockOrigin_final (i : D.Occ) :
    (∃ k, D.blockOrigin i = .inr k) ↔ D.offset D.faces.length ≤ i.val := by
  constructor
  · rintro ⟨k,h⟩
    have he := D.blockOrigin_occ i
    rw [h,blockOcc] at he
    rw [← he,(D.joint_exterior_site k).2.1]
    exact Nat.le_add_right ..
  intro h
  obtain ⟨k,_,rfl⟩ := D.joint_after_offset i h
  exact ⟨k,D.blockOrigin_exterior k⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
