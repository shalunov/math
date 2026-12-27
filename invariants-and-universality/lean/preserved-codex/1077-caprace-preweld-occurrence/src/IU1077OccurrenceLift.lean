import IU1077BeforeBoundary
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Lift one seam with arbitrary representatives on both sides. -/
theorem seam_moves {i j k l : D.Occ} (h : D.Stroke .raw k l)
    (hi : D.normalBefore i = D.normalBefore k) (hj : D.normalBefore j = D.normalAfter l) :
    Relation.EqvGen D.OccurrenceMove i j := by
  have e : D.normalBefore j = D.normalBefore (D.T k) := by
    rw [D.T_step h,← D.normalAfter_blockNext]
    exact hj
  exact .trans _ k _ (.rel _ _ (.same hi))
    (.trans _ (D.T k) _ (.rel _ _ (.turn k)) (.rel _ _ (.same e.symm)))

/-- A raw path from a represented tag never reaches the isolated
root. At a transitive step we may therefore take a real occurrence
at the intervening tag, with same-cut moves changing witnesses. -/
theorem rawOnly_lift {v w : D.NormalCorner} (h : Relation.EqvGen D.RawOnly v w) :
    ∀ i j : D.Occ, D.normalBefore i = v → D.normalBefore j = w →
      Relation.EqvGen D.OccurrenceMove i j := by
  induction h with
  | rel _ _ e =>
    cases e with
    | seam k l s => exact fun _ _ hi hj => D.seam_moves s hi hj
  | refl => exact fun _ _ hi hj => .rel _ _ (.same (hi.trans hj.symm))
  | symm _ _ _ ih => exact fun i j hi hj => .symm _ _ (ih j i hj hi)
  | trans _ z _ e _ ih ik =>
    intro i j hi hj
    have ne : z ≠ D.rootTag := by
      intro hz
      exact (D.normal_ends_ne_root i).1 (hi.trans ((D.rawOnly_root_test e).mpr hz))
    obtain ⟨k,hk⟩ := (D.before_nonroot z).mpr ne
    exact .trans i k j (ih i k hi hk) (ik k j hk hj)

theorem rawOnly_occurrence_iff (i j : D.Occ) :
    Relation.EqvGen D.RawOnly (D.normalBefore i) (D.normalBefore j) ↔
    Relation.EqvGen D.OccurrenceMove i j :=
  ⟨fun h => D.rawOnly_lift h i j rfl rfl,fun h => D.moves_raw h⟩

abbrev OccurrenceQuot := Quot D.OccurrenceMove

def occClass : D.Occ → D.OccurrenceQuot := Quot.mk _

theorem occClass_eq (i j : D.Occ) :
    D.occClass i = D.occClass j ↔ Relation.EqvGen D.OccurrenceMove i j :=
  ⟨Quot.eqvGen_exact,Quot.eqvGen_sound⟩

def occToPre : D.OccurrenceQuot → D.PreWeld :=
  Quot.lift (fun i => D.preClass (D.normalBefore i))
    (fun i j h => (D.preClass_eq _ _).mpr (D.moves_raw (.rel i j h)))

theorem occToPre_class (i : D.Occ) :
    D.occToPre (D.occClass i) = D.preClass (D.normalBefore i) := rfl

theorem occToPre_injective : Function.Injective D.occToPre := by
  intro q s
  induction q using Quot.inductionOn with
  | _ i =>
    induction s using Quot.inductionOn with
    | _ j =>
      change D.preClass (D.normalBefore i) = D.preClass (D.normalBefore j) →
        D.occClass i = D.occClass j
      rw [D.preClass_eq,D.rawOnly_occurrence_iff,D.occClass_eq]
      exact id

theorem occToPre_ne_root (q : D.OccurrenceQuot) :
    D.occToPre q ≠ D.preClass D.rootTag := by
  induction q using Quot.inductionOn with
  | _ i => exact fun h => (D.normal_ends_ne_root i).1 ((D.preClass_root _).mp h)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
