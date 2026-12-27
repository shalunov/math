import IU1077NormalEquiv
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Allow any actual address of the given orbit. No choice of orbit
representative is built into the comparison. -/
inductive RepTag : D.JointRep → D.NormalCorner → Prop
  | orbit (a : D.Address) : RepTag (.inl (D.orbit a)) (D.normalBefore (D.site a))
  | root : RepTag (.inr (.inl ())) D.rootTag
  | stem (u : D.Face) (t : D.Along u) (ht : 0 < t.val) :
      RepTag (.inr (.inr ⟨u,⟨t,ht⟩⟩)) (D.faceTag u (D.localFront u t))

theorem repTag_exists (r : D.JointRep) : ∃ v, D.RepTag r v := by
  rcases r with q|⟨⟩|⟨u,t,ht⟩
  · induction q using Quotient.inductionOn with
    | _ a => exact ⟨_,.orbit a⟩
  · exact ⟨_,.root⟩
  exact ⟨_,.stem u t ht⟩

theorem repTag_read {r : D.JointRep} {v : D.NormalCorner} (h : D.RepTag r v) :
    D.readJoint r = D.normalRead v := by
  cases h with
  | orbit a => exact (D.orbit_corner a).1.trans (D.normalRead_ends (D.site a)).1.symm
  | root => rfl
  | stem => rfl

theorem repTag_inverse {r : D.JointRep} {v : D.NormalCorner} (h : D.RepTag r v) :
    D.jointToNormal (D.readJoint r) = D.normalClass v := by
  rw [D.repTag_read h,D.jointToNormal_read]

theorem repTag_eq_iff {r s : D.JointRep} {v w : D.NormalCorner}
    (h : D.RepTag r v) (k : D.RepTag s w) :
    D.readJoint r = D.readJoint s ↔ Relation.EqvGen D.NormalJoin v w := by
  rw [D.repTag_read h,D.repTag_read k,D.normal_eq_iff]

theorem jointRep_eq_iff (r s : D.JointRep) :
    D.readJoint r = D.readJoint s ↔
    ∃ v w : D.NormalCorner, D.RepTag r v ∧ D.RepTag s w ∧ Relation.EqvGen D.NormalJoin v w := by
  constructor
  · intro e
    obtain ⟨v,h⟩ := D.repTag_exists r
    obtain ⟨w,k⟩ := D.repTag_exists s
    exact ⟨v,w,h,k,(D.repTag_eq_iff h k).mp e⟩
  rintro ⟨v,w,h,k,e⟩
  exact (D.repTag_eq_iff h k).mpr e

theorem normal_rep_rim (u : D.Face) (k : Fin 3) :
    D.RepTag (.inl (D.orbit (D.onRim u k))) (D.faceTag u (D.localRim u k)) := by
  have h := RepTag.orbit (D := D) (D.onRim u k)
  rw [onRim,site,← D.local_rim_pos,(D.normal_face u _).1] at h
  exact h

theorem normal_rep_exterior (k : Fin D.perimeter.length) :
    D.RepTag (.inl (D.orbit (.inr k))) (D.exteriorTag k.rev) := by
  rw [← (D.normal_border k).1]
  exact .orbit _

theorem normal_orbit_eq_iff (a b : D.Address) :
    D.orbitCorner (D.orbit a) = D.orbitCorner (D.orbit b) ↔
    Relation.EqvGen D.NormalJoin (D.normalBefore (D.site a)) (D.normalBefore (D.site b)) :=
  D.repTag_eq_iff (.orbit a) (.orbit b)

theorem normal_rep_stem (u : D.Face) (t : D.Along u) (ht : 0 < t.val) :
    D.jointToNormal (D.readJoint (.inr (.inr ⟨u,⟨t,ht⟩⟩))) =
      D.normalClass (D.faceTag u (D.localFront u t)) :=
  D.repTag_inverse (.stem u t ht)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
