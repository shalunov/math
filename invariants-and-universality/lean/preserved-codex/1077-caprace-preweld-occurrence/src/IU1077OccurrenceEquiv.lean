import IU1077OccurrenceLift
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem occToPre_range (y : D.PreWeld) :
    (∃ q : D.OccurrenceQuot, D.occToPre q = y) ↔ y ≠ D.preClass D.rootTag := by
  constructor
  · rintro ⟨q,rfl⟩
    exact D.occToPre_ne_root q
  induction y using Quot.inductionOn with
  | _ v =>
    intro h
    have ne : v ≠ D.rootTag := fun e => h (congrArg D.preClass e)
    obtain ⟨i,hi⟩ := (D.before_nonroot v).mpr ne
    exact ⟨D.occClass i,congrArg D.preClass hi⟩

def nonrootEquiv : D.OccurrenceQuot ≃ {y : D.PreWeld // y ≠ D.preClass D.rootTag} :=
  Equiv.ofBijective (fun q => ⟨D.occToPre q,D.occToPre_ne_root q⟩) (by
    constructor
    · exact fun _ _ h => D.occToPre_injective (congrArg Subtype.val h)
    intro y
    obtain ⟨q,h⟩ := (D.occToPre_range y.val).mpr y.property
    exact ⟨q,Subtype.ext h⟩)

def occurrenceMap : D.OccurrenceQuot ⊕ Unit → D.PreWeld
  | .inl q => D.occToPre q
  | .inr _ => D.preClass D.rootTag

theorem occurrenceMap_bijective : Function.Bijective D.occurrenceMap := by
  constructor
  · rintro (q|⟨⟩) (s|⟨⟩) e
    · exact congrArg Sum.inl (D.occToPre_injective e)
    · exact (D.occToPre_ne_root q e).elim
    · exact (D.occToPre_ne_root s e.symm).elim
    rfl
  intro y
  by_cases h : y = D.preClass D.rootTag
  · exact ⟨.inr (),h.symm⟩
  obtain ⟨q,hq⟩ := (D.occToPre_range y).mpr h
  exact ⟨.inl q,hq⟩

/-- One isolated root is retained even when there are no occurrences. -/
def occurrenceEquiv : (D.OccurrenceQuot ⊕ Unit) ≃ D.PreWeld :=
  Equiv.ofBijective D.occurrenceMap D.occurrenceMap_bijective

theorem occurrenceEquiv_read (i : D.Occ) :
    D.occurrenceEquiv (.inl (D.occClass i)) = D.preClass (D.normalBefore i) ∧
    D.occurrenceEquiv.symm (D.preClass (D.normalBefore i)) = .inl (D.occClass i) ∧
    (D.nonrootEquiv (D.occClass i)).val = D.preClass (D.normalBefore i) :=
  ⟨rfl,D.occurrenceEquiv.symm_apply_apply (.inl (D.occClass i)),rfl⟩

theorem occurrenceEquiv_root :
    D.occurrenceEquiv (.inr ()) = D.preClass D.rootTag ∧
    D.occurrenceEquiv.symm (D.preClass D.rootTag) = .inr () :=
  ⟨rfl,D.occurrenceEquiv.symm_apply_apply (.inr ())⟩

theorem occurrenceQuot_finite : Finite D.OccurrenceQuot :=
  Finite.of_surjective D.occClass (by
    intro q
    induction q using Quot.inductionOn with
    | _ i => exact ⟨i,rfl⟩)

theorem occurrence_empty (h : D.ports = []) :
    IsEmpty D.Occ ∧ IsEmpty D.OccurrenceQuot ∧ IsEmpty D.Face ∧
    IsEmpty (Fin D.perimeter.length) ∧ ∀ y : D.PreWeld, D.occurrenceEquiv.symm y = .inr () := by
  obtain ⟨hi,hf,hp,_⟩ := D.joint_empty_ports h
  refine ⟨hi,⟨fun q => ?_⟩,hf,hp,?_⟩
  · induction q using Quot.inductionOn with
    | _ i => exact hi.false i
  intro y
  rw [(D.preWeld_empty h).2.2 y,D.occurrenceEquiv_root.2]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
