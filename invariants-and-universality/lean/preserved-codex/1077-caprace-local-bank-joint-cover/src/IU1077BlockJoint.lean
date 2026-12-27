import IU1077LocalBankReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable (u : D.Face)

/-- The initial and terminal cuts of this face are two of the original
block offsets. The second offset may start the exterior. -/
theorem block_joint_ends :
    D.joint (D.offset u.val + 0) = D.joint 0 ∧
    D.joint (D.offset u.val + (2 * D.stemWidth u + 3)) = D.joint 0 := by
  rw [Nat.add_zero,← D.local_size u,← D.offset_next u]
  exact ⟨D.joint_offset u.isLt.le,D.joint_offset u.isLt⟩

theorem block_joint_wrap (j : D.LocalCorner u) (h : j.val+1 = 2 * D.stemWidth u + 3) :
    D.joint (D.localOcc u (D.localNext u j)).val = D.joint 0 ∧
    D.joint ((D.localOcc u j).val+1) = D.joint 0 := by
  rw [(D.local_wrap u j h).1,D.local_val,D.local_val,Nat.add_assoc,h]
  exact D.block_joint_ends u

/-- Local cyclic successor reads the actual next cut, including the wrap. -/
theorem block_joint_step (j : D.LocalCorner u) :
    D.joint (D.localOcc u (D.localNext u j)).val = D.joint ((D.localOcc u j).val+1) := by
  by_cases h : j.val+1 < 2 * D.stemWidth u + 3
  · rw [D.local_val,D.local_next_val,ite_eq_left h,D.local_val,Nat.add_assoc]
  have he := D.block_joint_wrap u j (by omega)
  exact he.1.trans he.2.symm

theorem bank_joint_wrap (t : D.Along u) (ht : t.val = 0) :
    D.localNext u (D.localRear u t) = 0 ∧
    (D.rearPos u t).val+1 = D.offset (u.val+1) ∧
    D.joint (D.frontPos u t).val = D.joint ((D.rearPos u t).val+1) ∧
    D.joint ((D.rearPos u t).val+1) = D.joint 0 := by
  have he : (D.rearPos u t).val+1 = D.offset (u.val+1) := by
    rw [(D.local_rear_index u t).2,ht,Nat.sub_zero,D.offset_next,D.local_size,Nat.add_assoc]
  have hr := D.joint_stem (D.local_bank_ranks u t).2.2.1
  exact ⟨(D.local_rear_wrap u t ht).1,he,hr.1,(congrArg D.joint he).trans (D.joint_offset u.isLt)⟩

/-- Both generators use the actual matched occurrences. In particular,
the tip on the rendered rear must use its local cyclic successor. -/
theorem local_joint_sound (i j : D.LocalCorner u) (h : D.LocalJoin u i j) :
    D.joint (D.offset u.val + i.val) = D.joint (D.offset u.val + j.val) := by
  change D.joint (D.localOcc u i).val = D.joint (D.localOcc u j).val
  obtain ⟨a,b,⟨_,hm⟩,e⟩ := (D.local_join_iff u i j).mp h
  have hbank := D.joint_stem hm
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hbank.1.trans (D.block_joint_step u b).symm
  exact (D.block_joint_step u a).trans hbank.2

def localToJoint : D.LocalVertex u → D.Joint :=
  Quot.lift (fun j : D.LocalCorner u => D.joint (D.offset u.val + j.val)) (D.local_joint_sound u)

theorem localToJoint_class (j : D.LocalCorner u) :
    D.localToJoint u (D.localClass u j) = D.joint (D.offset u.val + j.val) := rfl

theorem localToJoint_ends (j : D.LocalCorner u) :
    D.localToJoint u (D.localClass u j) = D.joint (D.localOcc u j).val ∧
    D.localToJoint u (D.localClass u (D.localNext u j)) = D.joint ((D.localOcc u j).val+1) :=
  ⟨rfl,D.block_joint_step u j⟩

theorem localToJoint_root : D.localToJoint u (D.localClass u 0) = D.joint 0 :=
  (D.block_joint_ends u).1

theorem localToJoint_rim (i : Fin 3) :
    D.localToJoint u (D.localTriangle u i) = D.orbitCorner (D.orbit (D.onRim u i)) := by
  have e := (D.localToJoint_ends u (D.localRim u i)).1
  rw [D.local_rim_pos] at e
  exact e.trans (D.orbit_corner (D.onRim u i)).1.symm

theorem localToJoint_rim_tip (i : Fin 3) :
    D.localToJoint u (D.localTriangle u (following i)) =
      D.orbitCorner (D.orbit (D.sigma (D.onRim u i))) := by
  rw [← D.local_triangle_edge u i,(D.localToJoint_ends u _).2,D.local_rim_pos]
  exact (D.orbit_corner (D.onRim u i)).2.2.symm

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
