import IU1077OccurrenceSwitch
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem occurrence_rotation :
    (∀ u : D.Face, ∀ j : D.LocalCorner u,
      D.blockNext (D.localOcc u j) = D.localOcc u (D.localNext u j) ∧
      D.blockNext.symm (D.localOcc u j) = D.localOcc u (cyclicPrev j)) ∧
    (∀ k : Fin D.perimeter.length,
      D.blockNext (D.site (.inr k)) = D.site (.inr (cyclicPrev k)) ∧
      D.blockNext.symm (D.site (.inr k)) = D.site (.inr (cyclicNext k))) ∧
    (∀ i : D.Occ, D.normalAfter i = D.normalBefore (D.blockNext i)) ∧
    (∀ i : D.Occ, D.Stroke .raw i (D.rawMate i) ∧
      D.port (D.rawMate i) = mate (D.port i) ∧ D.rawMate (D.rawMate i) = i ∧
      D.T i = D.blockNext (D.rawMate i) ∧ D.T.symm i = D.rawMate (D.blockNext.symm i)) ∧
    (∀ i j : D.Occ, D.OccurrenceMove i j ↔ j = D.T i ∨ D.normalBefore i = D.normalBefore j) :=
  ⟨D.blockNext_face,D.blockNext_border,D.normalAfter_blockNext,
    fun i => ⟨(D.rawMate_read i).1,(D.rawMate_read i).2.1,(D.rawMate_read i).2.2.1,D.T_read i⟩,
    D.occurrenceMove_iff⟩

theorem before_fibers :
    (∀ u : D.Face, ∀ k : D.LocalRank u,
      (D.firstSlot u k).val = D.offset u.val + k.val ∧
      (∀ i : D.Occ, D.normalBefore i = D.rankTag u k ↔
        i = D.firstSlot u k ∨ ∃ h : 0 < k.val ∧ k.val ≤ D.stemWidth u, i = D.rearSlot u k h) ∧
      ((∃! i : D.Occ, D.normalBefore i = D.rankTag u k ∧ i ≠ D.firstSlot u k) ↔
        0 < k.val ∧ k.val ≤ D.stemWidth u) ∧
      (∀ h : 0 < k.val ∧ k.val ≤ D.stemWidth u,
        (D.rearSlot u k h).val = D.offset u.val + (2 * D.stemWidth u + 3 - k.val) ∧
        D.firstSlot u k < D.rearSlot u k h ∧
        D.normalBefore (D.rearSlot u k h) = D.rankTag u k)) ∧
    (∀ k : Fin D.perimeter.length, ∀ i : D.Occ,
      D.normalBefore i = D.normalBefore (D.site (.inr k)) ↔ i = D.site (.inr k)) ∧
    (∀ i j : D.Occ, D.normalBefore i = D.normalBefore j ↔ i = j ∨
      ∃ u : D.Face, ∃ t : D.Along u,
        (i = D.blockNext (D.frontPos u t) ∧ j = D.rearPos u t) ∨
        (i = D.rearPos u t ∧ j = D.blockNext (D.frontPos u t))) :=
  ⟨fun u k => ⟨(D.firstSlot_read u k).1,D.before_rank_iff u k,D.second_slot_iff u k,
    fun h => (D.rearSlot_read u k h).2.2⟩,D.before_border_iff,D.same_cut_bank⟩

/-- Exact occurrence presentation, with one separate isolated root. -/
theorem occurrence_presentation :
    Finite D.OccurrenceQuot ∧
    (∀ i j : D.Occ,
      Relation.EqvGen D.RawOnly (D.normalBefore i) (D.normalBefore j) ↔
      Relation.EqvGen D.OccurrenceMove i j) ∧
    (∀ v : D.NormalCorner, (∃ i : D.Occ, D.normalBefore i = v) ↔ v ≠ D.rootTag) ∧
    (∀ y : D.PreWeld, (∃ q : D.OccurrenceQuot, D.occToPre q = y) ↔ y ≠ D.preClass D.rootTag) ∧
    (∀ i : D.Occ,
      D.occurrenceEquiv (.inl (D.occClass i)) = D.preClass (D.normalBefore i) ∧
      D.occurrenceEquiv.symm (D.preClass (D.normalBefore i)) = .inl (D.occClass i) ∧
      (D.nonrootEquiv (D.occClass i)).val = D.preClass (D.normalBefore i)) ∧
    D.occurrenceEquiv (.inr ()) = D.preClass D.rootTag ∧
    D.occurrenceEquiv.symm (D.preClass D.rootTag) = .inr () ∧
    (D.ports = [] → IsEmpty D.Occ ∧ IsEmpty D.OccurrenceQuot ∧ IsEmpty D.Face ∧
      IsEmpty (Fin D.perimeter.length) ∧ ∀ y : D.PreWeld, D.occurrenceEquiv.symm y = .inr ()) :=
  ⟨D.occurrenceQuot_finite,D.rawOnly_occurrence_iff,D.before_nonroot,D.occToPre_range,
    D.occurrenceEquiv_read,D.occurrenceEquiv_root.1,D.occurrenceEquiv_root.2,D.occurrence_empty⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
