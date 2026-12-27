import IU1077NormalReps
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Exhaustion of the generating relation before taking EqvGen. -/
theorem normal_generators (v w : D.NormalCorner) :
    D.NormalJoin v w ↔
    (∃ i j : D.Occ, D.Stroke .raw i j ∧ v = D.normalBefore i ∧ w = D.normalAfter j) ∨
    (v = D.rootTag ∧ ∃ u : D.Face, w = D.faceTag u 0) ∨
    (v = D.rootTag ∧ ∃ h : 0 < D.perimeter.length, w = D.exteriorTag ⟨0,h⟩) := by
  constructor
  · intro h
    cases h with
    | seam i j e => exact .inl ⟨i,j,e,rfl,rfl⟩
    | face u => exact .inr (.inl ⟨rfl,u,rfl⟩)
    | exterior hp => exact .inr (.inr ⟨rfl,hp,rfl⟩)
  rintro (⟨i,j,h,rfl,rfl⟩|⟨rfl,u,rfl⟩|⟨rfl,h,rfl⟩)
  · exact .seam i j h
  · exact .face u
  exact .exterior h

theorem normal_occurrence_readback :
    (∀ u : D.Face, ∀ j : D.LocalCorner u,
      D.normalBefore (D.localOcc u j) = D.faceTag u j ∧
      D.normalAfter (D.localOcc u j) = D.faceTag u (D.localNext u j)) ∧
    (∀ k : Fin D.perimeter.length,
      D.normalBefore (D.site (.inr k)) = D.exteriorTag k.rev ∧
      D.normalAfter (D.site (.inr k)) = D.exteriorTag (cyclicNext k.rev)) ∧
    (∀ i j : D.Occ, D.bankMate i = some j →
      D.normalBefore i = D.normalAfter j ∧ D.normalAfter i = D.normalBefore j) ∧
    (∀ i : D.Occ,
      (D.normalAfter i = D.cutTag (i.val+1) ∨
       (D.IsBlockStart (D.normalAfter i) ∧ D.IsBlockStart (D.cutTag (i.val+1)))) ∧
      D.jointToNormal (D.joint i.val) = D.normalClass (D.normalBefore i) ∧
      D.jointToNormal (D.joint (i.val+1)) = D.normalClass (D.normalAfter i)) ∧
    (∀ n, n ≤ D.faces.length → D.IsBlockStart (D.cutTag (D.offset n))) ∧
    (D.perimeter.length = 0 → D.cutTag (D.offset D.faces.length) = D.rootTag) ∧
    (∀ h : 0 < D.perimeter.length, D.cutTag (D.offset D.faces.length) = D.exteriorTag ⟨0,h⟩) ∧
    D.normalCut D.ports.length = D.normalCut 0 :=
  ⟨D.normal_face,D.normal_border,fun _ _ h => D.normal_bank h,
   fun i => ⟨D.cutTag_step i,D.jointToNormal_ends i⟩,
   fun _ h => D.cutTag_offset h,D.cutTag_no_exterior,D.cutTag_exterior_start,D.normalCut_wrap⟩

/-- Exact comparison on the disjoint corner tags and the original joint
representatives. Distinct tags can represent the same joint. -/
theorem joint_normal_form :
    (∀ v : D.NormalQuot, D.jointToNormal (D.normalToJoint v) = v) ∧
    (∀ y : D.Joint, D.normalToJoint (D.jointToNormal y) = y) ∧
    (∀ v : D.NormalCorner, D.normalEquiv (D.normalClass v) = D.normalRead v ∧
      D.jointToNormal (D.normalRead v) = D.normalClass v) ∧
    (∀ v w : D.NormalCorner,
      D.normalRead v = D.normalRead w ↔ Relation.EqvGen D.NormalJoin v w) ∧
    (∀ i j : ℕ, i ≤ D.ports.length → j ≤ D.ports.length →
      (D.joint i = D.joint j ↔ Relation.EqvGen D.NormalJoin (D.cutTag i) (D.cutTag j))) ∧
    (∀ s : D.JointRep, ∃ v, D.RepTag s v ∧ D.jointToNormal (D.readJoint s) = D.normalClass v) ∧
    (∀ s t : D.JointRep, D.readJoint s = D.readJoint t ↔
      ∃ v w : D.NormalCorner, D.RepTag s v ∧ D.RepTag t w ∧ Relation.EqvGen D.NormalJoin v w) ∧
    (D.ports = [] → (∀ v : D.NormalCorner, v = D.rootTag) ∧
      ∀ y : D.Joint, D.jointToNormal y = D.normalClass D.rootTag) := by
  refine ⟨D.normal_left_inverse,D.normal_right_inverse,
    fun v => ⟨D.normalEquiv_class v,D.jointToNormal_read v⟩,D.normal_eq_iff,
    fun _ _ h k => D.joint_cut_eq_iff h k,?_,D.jointRep_eq_iff,D.normal_empty⟩
  intro s
  obtain ⟨v,h⟩ := D.repTag_exists s
  exact ⟨v,h,D.repTag_inverse h⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
