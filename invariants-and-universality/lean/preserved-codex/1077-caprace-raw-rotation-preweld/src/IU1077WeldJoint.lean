import IU1077WeldReach
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem normal_ends_ne_root (i : D.Occ) :
    D.normalBefore i ≠ D.rootTag ∧ D.normalAfter i ≠ D.rootTag := by
  obtain ⟨⟨u,j⟩|k,rfl⟩ := D.blockOcc_surjective i
  · rw [blockOcc,(D.normal_face u j).1,(D.normal_face u j).2]
    simp [faceTag,rootTag]
  rw [blockOcc,(D.normal_exterior k).1,(D.normal_exterior k).2]
  simp [exteriorTag,rootTag]

/-- The isolated root tag cannot be introduced by a raw seam. -/
theorem rawOnly_root_test {v w : D.NormalCorner} (e : Relation.EqvGen D.RawOnly v w) :
    v = D.rootTag ↔ w = D.rootTag := by
  induction e with
  | rel _ _ h =>
    cases h with
    | seam i j _ => exact iff_of_false (D.normal_ends_ne_root i).1 (D.normal_ends_ne_root j).2
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

theorem preClass_root (v : D.NormalCorner) :
    D.preClass v = D.preClass D.rootTag ↔ v = D.rootTag := by
  rw [D.preClass_eq]
  exact ⟨fun e => (D.rawOnly_root_test e).mpr rfl,by rintro rfl; exact .refl _⟩

theorem joint_weld_split (v w : D.NormalCorner) :
    D.normalRead v = D.normalRead w ↔
    Relation.EqvGen D.RawOnly v w ∨ (D.WeldReach v ∧ D.WeldReach w) :=
  (D.joint_normal_form.2.2.2.1 v w).trans (D.raw_weld_split v w)

theorem joint_cut_weld_split {i j : ℕ} (hi : i ≤ D.ports.length) (hj : j ≤ D.ports.length) :
    D.joint i = D.joint j ↔ Relation.EqvGen D.RawOnly (D.cutTag i) (D.cutTag j) ∨
      (D.WeldReach (D.cutTag i) ∧ D.WeldReach (D.cutTag j)) :=
  (D.joint_normal_form.2.2.2.2.1 i j hi hj).trans (D.raw_weld_split _ _)

theorem joint_outside_weld {v w : D.NormalCorner} (h : ¬ D.WeldReach v ∨ ¬ D.WeldReach w) :
    D.normalRead v = D.normalRead w ↔ Relation.EqvGen D.RawOnly v w := by
  rw [D.joint_weld_split]
  exact or_iff_left (fun e => h.elim (fun hv => hv e.1) (fun hw => hw e.2))

theorem weldReach_joint (v : D.NormalCorner) :
    D.WeldReach v ↔ D.normalRead v = D.joint 0 := by
  rw [← D.normalRead_root,D.joint_weld_split]
  constructor
  · exact fun h => .inr ⟨h,D.weldReach_start .root⟩
  rintro (e|⟨h,_⟩)
  · exact ⟨_,.root,e⟩
  exact h

/-- The canonical projection which now performs the weld. -/
def afterWeld : D.PreWeld → D.Joint :=
  Quot.lift D.normalRead (fun v w e => (D.joint_weld_split v w).mpr (.inl (.rel v w e)))

theorem afterWeld_class (v : D.NormalCorner) :
    D.afterWeld (D.preClass v) = D.normalRead v := rfl

theorem afterWeld_eq (u v : D.PreWeld) :
    D.afterWeld u = D.afterWeld v ↔ u = v ∨
      (D.afterWeld u = D.joint 0 ∧ D.afterWeld v = D.joint 0) := by
  induction u using Quot.inductionOn with
  | _ a =>
    induction v using Quot.inductionOn with
    | _ b =>
      change D.normalRead a = D.normalRead b ↔ D.preClass a = D.preClass b ∨
        (D.normalRead a = D.joint 0 ∧ D.normalRead b = D.joint 0)
      rw [D.joint_weld_split,D.preClass_eq,← D.weldReach_joint,← D.weldReach_joint]

theorem afterWeld_orbit (q : D.RhoOrbit) : D.afterWeld (D.preOrbit q) = D.orbitCorner q := by
  induction q using Quotient.inductionOn with
  | _ a => exact (D.normalRead_ends (D.site a)).1.trans (D.orbit_corner a).1.symm

theorem afterWeld_surjective : Function.Surjective D.afterWeld := by
  intro y
  obtain ⟨q,rfl⟩ := D.normalEquiv.surjective y
  induction q using Quot.inductionOn with
  | _ v => exact ⟨D.preClass v,rfl⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
