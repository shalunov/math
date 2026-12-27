import IU1077WeldJoint
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- The original representative type evaluated before the start weld. -/
def preRep : D.JointRep → D.PreWeld
  | .inl q => D.preOrbit q
  | .inr (.inl _) => D.preClass D.rootTag
  | .inr (.inr ⟨u,t⟩) => D.preClass (D.faceTag u (D.localFront u t.val))

theorem preRep_tag {s : D.JointRep} {v : D.NormalCorner} (h : D.RepTag s v) :
    D.preRep s = D.preClass v := by
  cases h with
  | orbit a => exact (D.preOrbit_read a).1
  | root => rfl
  | stem => rfl

theorem afterWeld_rep (s : D.JointRep) :
    D.afterWeld (D.preRep s) = D.readJoint s := by
  obtain ⟨v,h⟩ := D.repTag_exists s
  rw [D.preRep_tag h,D.afterWeld_class,D.repTag_read h]

theorem rep_weld_split {s t : D.JointRep} {v w : D.NormalCorner}
    (hs : D.RepTag s v) (ht : D.RepTag t w) :
    D.readJoint s = D.readJoint t ↔
    Relation.EqvGen D.RawOnly v w ∨ (D.WeldReach v ∧ D.WeldReach w) :=
  (D.repTag_eq_iff hs ht).trans (D.raw_weld_split v w)

theorem rep_outside_weld {s t : D.JointRep} {v w : D.NormalCorner}
    (hs : D.RepTag s v) (ht : D.RepTag t w) (h : ¬ D.WeldReach v ∨ ¬ D.WeldReach w) :
    (D.readJoint s = D.readJoint t ↔ Relation.EqvGen D.RawOnly v w) ∧
    (D.readJoint s = D.readJoint t ↔ D.preRep s = D.preRep t) := by
  rw [D.repTag_read hs,D.repTag_read ht,D.preRep_tag hs,D.preRep_tag ht,D.preClass_eq]
  exact ⟨D.joint_outside_weld h,D.joint_outside_weld h⟩

theorem readJoint_outside {s t : D.JointRep}
    (h : D.readJoint s ≠ D.joint 0 ∨ D.readJoint t ≠ D.joint 0) :
    D.readJoint s = D.readJoint t ↔ D.preRep s = D.preRep t := by
  rw [← D.afterWeld_rep s,← D.afterWeld_rep t,D.afterWeld_eq,D.afterWeld_rep s,D.afterWeld_rep t]
  exact or_iff_left (fun e => h.elim (fun hs => hs e.1) (fun ht => ht e.2))

theorem orbit_outside_weld (a b : D.Address)
    (h : ¬ D.WeldReach (D.normalBefore (D.site a)) ∨
      ¬ D.WeldReach (D.normalBefore (D.site b))) :
    D.orbitCorner (D.orbit a) = D.orbitCorner (D.orbit b) ↔
    Relation.EqvGen D.RawOnly (D.normalBefore (D.site a)) (D.normalBefore (D.site b)) :=
  (D.rep_outside_weld (.orbit a) (.orbit b) h).1

theorem preWeld_empty (h : D.ports = []) :
    IsEmpty D.RhoOrbit ∧ (∀ v : D.NormalCorner, v = D.rootTag ∧ D.WeldReach v) ∧
    ∀ y : D.PreWeld, y = D.preClass D.rootTag := by
  have he := (D.normal_empty h).1
  refine ⟨(D.empty_contour_orbits h).1,fun v => ⟨he v,?_⟩,?_⟩
  · rw [he v]
    exact D.weldReach_start .root
  intro y
  induction y using Quot.inductionOn with
  | _ v => exact congrArg D.preClass (he v)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
