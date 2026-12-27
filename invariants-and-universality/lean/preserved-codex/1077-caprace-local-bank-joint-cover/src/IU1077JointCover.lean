import IU1077JointOrigins
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- An interior rank has both a front occurrence and the corresponding
rendered rear occurrence from the preceding stem edge. -/
theorem interior_joint_read (u : D.Face) (t : D.Along u) (ht : 0 < t.val) :
    let y := D.localToJoint u (D.localClass u (D.localFront u t))
    y = D.joint (D.frontPos u t).val ∧
    y = D.joint (D.offset u.val+t.val) ∧
    ∃ b : D.Along u, b.val+1 = t.val ∧
      (D.rearPos u b).val = D.offset u.val + (2*D.stemWidth u + 3 - t.val) ∧
      y = D.joint (D.rearPos u b).val := by
  have hlt : t.val < D.stemWidth u := t.isLt
  let b : D.Along u := ⟨t.val-1,by omega⟩
  have he : b.val+1 = t.val := Nat.sub_add_cancel ht
  refine ⟨(D.rankJoint_front u t).2,rfl,b,he,?_,?_⟩
  · rw [(D.local_rear_index u b).2]
    omega
  rw [(D.rankJoint_rear u b).2.2.2.1,D.rankJoint_val]
  change D.joint (D.offset u.val+t.val) = D.joint (D.offset u.val+(b.val+1))
  rw [he]

/-- Each actual joint has one of the displayed representatives. The
three images are allowed to overlap, including at the root. -/
theorem joint_cover (y : D.Joint) :
    (∃ a : D.Address, y = D.orbitCorner (D.orbit a)) ∨
    y = D.joint 0 ∨
    (∃ u : D.Face, ∃ t : D.Along u, 0 < t.val ∧ t.val < D.stemWidth u ∧
      y = D.localToJoint u (D.localClass u (D.localFront u t))) := by
  by_cases h : D.ports = []
  · exact .inr (.inl ((D.joint_empty_ports h).2.2.2.2 y))
  obtain ⟨i,rfl⟩ := D.joint_has_occ h y
  rcases D.joint_occ_origin i with ⟨u,j,_,eq,_⟩|⟨k,_,eq⟩
  · rcases D.rankJoint_cases u (D.z u j) with ⟨_,e⟩|⟨m,_,e⟩|⟨t,ht,_,e⟩
    · exact .inr (.inl (eq.trans e))
    · exact .inl ⟨D.onRim u m,eq.trans e⟩
    exact .inr (.inr ⟨u,t,ht,t.isLt,eq.trans e⟩)
  exact .inl ⟨D.onExterior k,eq⟩

/-- Keep the original side orbits and include a root even if no
sides exist. Stem representatives are strictly between the ends. -/
abbrev JointRep := D.RhoOrbit ⊕ Unit ⊕ (Σ u : D.Face, {t : D.Along u // 0 < t.val})

def readJoint : D.JointRep → D.Joint
  | .inl q => D.orbitCorner q
  | .inr (.inl _) => D.joint 0
  | .inr (.inr ⟨u,t⟩) => D.localToJoint u (D.localClass u (D.localFront u t.val))

theorem joint_rep_finite : Finite D.JointRep := by infer_instance

theorem readJoint_surjective : Function.Surjective D.readJoint := by
  intro y
  rcases D.joint_cover y with ⟨a,h⟩|h|⟨u,t,ht,_,h⟩
  · exact ⟨.inl (D.orbit a),h.symm⟩
  · exact ⟨.inr (.inl ()),h.symm⟩
  exact ⟨.inr (.inr ⟨u,⟨t,ht⟩⟩),h.symm⟩

theorem joint_rep_orbit (q : D.RhoOrbit) :
    D.readJoint (.inl q) = D.orbitCorner q ∧
    ∃ a : D.Address, D.tail (D.atSide a) = (D.cornerEquiv (D.readJoint (.inl q))).val :=
  ⟨rfl,(D.orbit_image _).mp ⟨q,rfl⟩⟩

theorem joint_rep_root : D.readJoint (.inr (.inl ())) = D.joint 0 := rfl

theorem joint_rep_stem (u : D.Face) (t : D.Along u) (ht : 0 < t.val) :
    D.readJoint (.inr (.inr ⟨u,⟨t,ht⟩⟩)) = D.joint (D.offset u.val+t.val) :=
  (D.interior_joint_read u t ht).2.1

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
