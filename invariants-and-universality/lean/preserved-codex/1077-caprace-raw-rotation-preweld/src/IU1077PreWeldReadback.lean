import IU1077WeldRepresentatives
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- The certified crossing and the signed successor produce an actual
forward descent of rho using only raw seams on the local bank quotient. -/
theorem pre_weld_rotation :
    (∀ a : D.Address,
      Relation.EqvGen D.RawOnly (D.normalBefore (D.site a)) (D.normalAfter (D.site (D.pair a))) ∧
      Relation.EqvGen D.RawOnly (D.normalAfter (D.site a)) (D.normalBefore (D.site (D.pair a)))) ∧
    (∀ a : D.Address, D.normalAfter (D.site a) = D.normalBefore (D.site (D.sigma a))) ∧
    (∀ a : D.Address, Relation.EqvGen D.RawOnly (D.normalBefore (D.site a))
      (D.normalBefore (D.site (D.rho a)))) ∧
    (∀ a b : D.Address, D.rho.SameCycle a b →
      Relation.EqvGen D.RawOnly (D.normalBefore (D.site a)) (D.normalBefore (D.site b))) ∧
    (∀ a : D.Address,
      D.preOrbit (D.orbit a) = D.preClass (D.normalBefore (D.site a)) ∧
      D.preOrbit (D.orbit (D.pair a)) = D.preClass (D.normalAfter (D.site a)) ∧
      D.preOrbit (D.orbit (D.sigma a)) = D.preClass (D.normalAfter (D.site a))) ∧
    (∀ q : D.RhoOrbit, D.afterWeld (D.preOrbit q) = D.orbitCorner q) :=
  ⟨D.rawOnly_pair,D.pre_sigma,D.rawOnly_rho,fun _ _ h => D.rawOnly_cycle h,
    D.preOrbit_read,D.afterWeld_orbit⟩

/-- The exact effect of adding the face starts and possible exterior
start to the root. RawOnly contains precisely the raw stroke generator. -/
theorem joint_raw_decomposition :
    (∀ v w : D.NormalCorner, D.RawOnly v w ↔
      ∃ i j : D.Occ, D.Stroke .raw i j ∧ v = D.normalBefore i ∧ w = D.normalAfter j) ∧
    (∀ v w : D.NormalCorner, Relation.EqvGen D.NormalJoin v w ↔
      Relation.EqvGen D.RawOnly v w ∨ (D.WeldReach v ∧ D.WeldReach w)) ∧
    (∀ v w : D.NormalCorner, D.normalRead v = D.normalRead w ↔
      Relation.EqvGen D.RawOnly v w ∨ (D.WeldReach v ∧ D.WeldReach w)) ∧
    (∀ v : D.NormalCorner, D.WeldReach v ↔ D.normalRead v = D.joint 0) ∧
    (D.perimeter.length = 0 → ∀ v : D.NormalCorner,
      D.WeldReach v ↔ Relation.EqvGen D.RawOnly v D.rootTag ∨
        ∃ u : D.Face, Relation.EqvGen D.RawOnly v (D.faceTag u 0)) ∧
    Function.Surjective D.afterWeld ∧
    (∀ y z : D.PreWeld, D.afterWeld y = D.afterWeld z ↔ y = z ∨
      (D.afterWeld y = D.joint 0 ∧ D.afterWeld z = D.joint 0)) :=
  ⟨D.rawOnly_iff,D.raw_weld_split,D.joint_weld_split,D.weldReach_joint,
   D.weldReach_no_exterior,D.afterWeld_surjective,D.afterWeld_eq⟩

theorem representative_weld_readback :
    (∀ s : D.JointRep, D.afterWeld (D.preRep s) = D.readJoint s) ∧
    (∀ s t : D.JointRep, ∀ v w : D.NormalCorner, D.RepTag s v → D.RepTag t w →
      (D.readJoint s = D.readJoint t ↔
        Relation.EqvGen D.RawOnly v w ∨ (D.WeldReach v ∧ D.WeldReach w))) ∧
    (∀ s t : D.JointRep, ∀ v w : D.NormalCorner, D.RepTag s v → D.RepTag t w →
      (¬ D.WeldReach v ∨ ¬ D.WeldReach w) →
      ((D.readJoint s = D.readJoint t ↔ Relation.EqvGen D.RawOnly v w) ∧
       (D.readJoint s = D.readJoint t ↔ D.preRep s = D.preRep t))) ∧
    (D.ports = [] → IsEmpty D.RhoOrbit ∧
      (∀ v : D.NormalCorner, v = D.rootTag ∧ D.WeldReach v) ∧
      ∀ y : D.PreWeld, y = D.preClass D.rootTag) :=
  ⟨D.afterWeld_rep,fun _ _ _ _ h k => D.rep_weld_split h k,
   fun _ _ _ _ h k => D.rep_outside_weld h k,D.preWeld_empty⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
