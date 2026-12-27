import IU1077BlockJoint
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable (u : D.Face)

/-- Read the literal rank via the inverse of the checked local equivalence. -/
def rankJoint (k : D.LocalRank u) : D.Joint :=
  D.localToJoint u ((D.localEquiv u).symm k)

theorem rankJoint_val (k : D.LocalRank u) :
    D.rankJoint u k = D.joint (D.offset u.val + k.val) := rfl

theorem rankJoint_local (q : D.LocalVertex u) :
    D.rankJoint u (D.localEquiv u q) = D.localToJoint u q := by
  rw [rankJoint,Equiv.symm_apply_apply]

theorem rankJoint_zero : D.rankJoint u 0 = D.joint 0 := D.localToJoint_root u

theorem rankJoint_front (t : D.Along u) :
    D.rankJoint u ⟨t.val,by have := t.isLt; omega⟩ =
      D.localToJoint u (D.localClass u (D.localFront u t)) ∧
    D.localToJoint u (D.localClass u (D.localFront u t)) = D.joint (D.frontPos u t).val :=
  ⟨rfl,rfl⟩

theorem rankJoint_rim (i : Fin 3) :
    D.rankJoint u ⟨D.stemWidth u + i.val,by omega⟩ = D.orbitCorner (D.orbit (D.onRim u i)) :=
  D.localToJoint_rim u i

theorem rankJoint_width :
    D.rankJoint u ⟨D.stemWidth u,by omega⟩ = D.orbitCorner (D.orbit (D.onRim u 0)) :=
  D.rankJoint_rim u 0

theorem rankJoint_zero_width (h : D.stemWidth u = 0) :
    D.orbitCorner (D.orbit (D.onRim u 0)) = D.joint 0 := by
  have e : (⟨D.stemWidth u,by omega⟩ : D.LocalRank u) = 0 := Fin.ext h
  rw [← D.rankJoint_width,e,D.rankJoint_zero]

/-- At a rear occurrence the local normal form is the rank after
the corresponding front occurrence. Its next cut returns to rank t. -/
theorem rankJoint_rear (t : D.Along u) :
    let a : D.LocalRank u := ⟨t.val,by have := t.isLt; omega⟩
    let b : D.LocalRank u := ⟨t.val+1,by have := t.isLt; omega⟩
    (D.rearPos u t).val = D.offset u.val + (2 * D.stemWidth u + 2 - t.val) ∧
    D.z u (D.localRear u t) = b ∧
    D.localRep u b = D.localNext u (D.localFront u t) ∧
    D.joint (D.rearPos u t).val = D.rankJoint u b ∧
    D.joint ((D.rearPos u t).val+1) = D.rankJoint u a := by
  dsimp only
  have he : D.z u (D.localRear u t) =
      (⟨t.val+1,by have := t.isLt; omega⟩ : D.LocalRank u) := Fin.ext (D.local_z_rear u t).1
  have hp := D.local_rep_rear u t
  rw [he] at hp
  have h := D.joint_stem (D.local_bank_ranks u t).2.2.1
  refine ⟨(D.local_rear_index u t).2,he,hp,h.2.symm.trans ?_,h.1.symm⟩
  rw [D.front_val,Nat.add_assoc]
  rfl

theorem local_joint_normal (j : D.LocalCorner u) :
    D.joint (D.offset u.val+j.val) = D.rankJoint u (D.z u j) ∧
    (D.z u j).val = if j.val ≤ D.stemWidth u+2 then j.val else 2*D.stemWidth u+3-j.val :=
  ⟨(D.rankJoint_local u (D.localClass u j)).symm,D.local_z_value u j⟩

/-- These cases cover the ranks before applying rankJoint. Their
images can overlap. In width zero the initial rank also reads rim zero. -/
theorem rankJoint_cases (k : D.LocalRank u) :
    (k.val = 0 ∧ D.rankJoint u k = D.joint 0) ∨
    (∃ i : Fin 3, k.val = D.stemWidth u + i.val ∧
      D.rankJoint u k = D.orbitCorner (D.orbit (D.onRim u i))) ∨
    (∃ t : D.Along u, 0 < t.val ∧ k.val = t.val ∧
      D.rankJoint u k = D.localToJoint u (D.localClass u (D.localFront u t))) := by
  by_cases h0 : k.val = 0
  · exact .inl ⟨h0,(congrArg (D.rankJoint u) (Fin.ext h0 : k = 0)).trans (D.rankJoint_zero u)⟩
  by_cases h : k.val < D.stemWidth u
  · let t : D.Along u := ⟨k.val,h⟩
    exact .inr (.inr ⟨t,Nat.pos_of_ne_zero h0,rfl,rfl⟩)
  let i : Fin 3 := ⟨k.val-D.stemWidth u,by omega⟩
  have e : k.val = D.stemWidth u + i.val := (Nat.add_sub_of_le (le_of_not_gt h)).symm
  have he : k = (⟨D.stemWidth u + i.val,by omega⟩ : D.LocalRank u) := Fin.ext e
  exact .inr (.inl ⟨i,e,(congrArg (D.rankJoint u) he).trans (D.rankJoint_rim u i)⟩)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
