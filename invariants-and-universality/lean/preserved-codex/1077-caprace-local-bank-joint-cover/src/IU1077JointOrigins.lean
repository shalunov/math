import IU1077JointExterior
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Locate an occurrence strictly before the nth block start in one
of the preceding half-open face blocks. No assumptions on the labels. -/
theorem joint_before_offset (i : D.Occ) (n : ℕ) (hn : n ≤ D.faces.length)
    (h : i.val < D.offset n) :
    ∃ u : D.Face, u.val < n ∧ ∃ j : D.LocalCorner u, D.localOcc u j = i := by
  induction n with
  | zero => simp [offset] at h
  | succ n ih =>
    by_cases he : i.val < D.offset n
    · obtain ⟨u,hu,hj⟩ := ih (Nat.le_of_succ_le hn) he
      exact ⟨u,Nat.lt_succ_of_lt hu,hj⟩
    let u : D.Face := ⟨n,hn⟩
    exact ⟨u,Nat.lt_succ_self n,((D.local_range u i).mpr ⟨le_of_not_gt he,h⟩).exists⟩

theorem joint_after_offset (i : D.Occ) (h : D.offset D.faces.length ≤ i.val) :
    ∃ k : Fin D.perimeter.length, k.val = i.val - D.offset D.faces.length ∧
      D.site (D.onExterior k) = i := by
  have hi := i.isLt
  have hp := D.ports_length
  have hb := D.border_size
  let k : Fin D.perimeter.length := ⟨i.val - D.offset D.faces.length,by omega⟩
  refine ⟨k,rfl,Fin.ext ?_⟩
  rw [(D.joint_exterior_site k).2.1]
  exact Nat.add_sub_of_le h

theorem joint_occ_origin (i : D.Occ) :
    (∃ u : D.Face, ∃ j : D.LocalCorner u, D.localOcc u j = i ∧
      D.joint i.val = D.rankJoint u (D.z u j) ∧
      (D.z u j).val = if j.val ≤ D.stemWidth u + 2 then j.val else 2*D.stemWidth u+3-j.val) ∨
    (∃ k : Fin D.perimeter.length, D.site (.inr k.rev) = i ∧
      D.joint i.val = D.orbitCorner (D.orbit (D.onExterior k))) := by
  rcases lt_or_ge i.val (D.offset D.faces.length) with h|h
  · obtain ⟨u,_,j,rfl⟩ := D.joint_before_offset i _ le_rfl h
    exact .inl ⟨u,j,rfl,D.local_joint_normal u j⟩
  obtain ⟨k,_,rfl⟩ := D.joint_after_offset i h
  exact .inr ⟨k,rfl,(D.orbit_corner _).1.symm⟩

/-- The final cut wraps to a real occurrence only for a nonempty contour. -/
theorem joint_has_occ (h : D.ports ≠ []) (y : D.Joint) :
    ∃ i : D.Occ, y = D.joint i.val := by
  obtain ⟨n,hn,rfl⟩ := D.joint_represent y
  rcases hn.eq_or_lt with rfl|lt
  · exact ⟨⟨0,List.length_pos_iff.mpr h⟩,D.joint_wrap⟩
  exact ⟨⟨n,lt⟩,rfl⟩

theorem joint_empty_ports (h : D.ports = []) :
    IsEmpty D.Occ ∧ IsEmpty D.Face ∧ IsEmpty (Fin D.perimeter.length) ∧
    IsEmpty D.RhoOrbit ∧ ∀ y : D.Joint, y = D.joint 0 := by
  have hem : IsEmpty D.Occ :=
    ⟨fun i => Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt) (congrArg List.length h)⟩
  refine ⟨hem,⟨fun u => hem.false (D.localOcc u 0)⟩,⟨fun k => hem.false (D.site (.inr k))⟩,
    (D.empty_contour_orbits h).1,?_⟩
  intro y
  obtain ⟨n,hn,rfl⟩ := D.joint_represent y
  rw [h,List.length_nil] at hn
  rw [Nat.eq_zero_of_le_zero hn]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
