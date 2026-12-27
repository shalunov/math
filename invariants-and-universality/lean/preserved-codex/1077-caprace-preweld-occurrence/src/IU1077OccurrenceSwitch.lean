import IU1077OccurrenceEquiv
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- A nontrivial same-cut move has exactly the two slots of a
positive rank at most the width, in either order. -/
theorem same_cut_slots (i j : D.Occ) :
    D.normalBefore i = D.normalBefore j ↔ i = j ∨
    ∃ u : D.Face, ∃ k : D.LocalRank u, ∃ h : 0 < k.val ∧ k.val ≤ D.stemWidth u,
      (i = D.firstSlot u k ∧ j = D.rearSlot u k h) ∨
      (i = D.rearSlot u k h ∧ j = D.firstSlot u k) := by
  constructor
  · intro e
    obtain ⟨⟨u,a⟩|l,rfl⟩ := D.blockOcc_surjective j
    · rw [blockOcc] at e ⊢
      let k := D.localEquiv u (D.localClass u a)
      have he : D.normalBefore (D.localOcc u a) = D.rankTag u k := by
        rw [(D.normal_face u a).1,rankTag]
        dsimp only [k]
        rw [Equiv.symm_apply_apply]
        rfl
      rcases (D.before_rank_iff u k i).mp (e.trans he) with hi|⟨h,hi⟩ <;>
        rcases (D.before_rank_iff u k _).mp he with hj|⟨g,hj⟩
      · exact .inl (hi.trans hj.symm)
      · exact .inr ⟨u,k,g,.inl ⟨hi,hj⟩⟩
      · exact .inr ⟨u,k,h,.inr ⟨hi,hj⟩⟩
      exact .inl (hi.trans hj.symm)
    exact .inl ((D.before_border_iff l.rev i).mp e)
  rintro (rfl|⟨u,k,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
  · rfl
  · exact (D.firstSlot_read u k).2.trans (D.rearSlot_read u k h).2.2.2.2.symm
  exact (D.rearSlot_read u k h).2.2.2.2.trans (D.firstSlot_read u k).2.symm

/-- Use the actual bank edge t, whose tip has rank t+1. -/
theorem same_cut_bank (i j : D.Occ) :
    D.normalBefore i = D.normalBefore j ↔ i = j ∨
    ∃ u : D.Face, ∃ t : D.Along u,
      (i = D.blockNext (D.frontPos u t) ∧ j = D.rearPos u t) ∨
      (i = D.rearPos u t ∧ j = D.blockNext (D.frontPos u t)) := by
  constructor
  · intro e
    rcases (D.same_cut_slots i j).mp e with h|⟨u,k,h,slots⟩
    · exact .inl h
    let t : D.Along u := ⟨k.val-1,by omega⟩
    have ht := D.rearSlot_read u k h
    have ef : D.firstSlot u k = D.blockNext (D.frontPos u t) := by
      rw [← D.local_front_pos,(D.blockNext_face u _).1]
      exact ht.1
    have er : D.rearSlot u k h = D.rearPos u t := ht.2.1
    rw [ef,er] at slots
    exact .inr ⟨u,t,slots⟩
  rintro (rfl|⟨u,t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
  · rfl
  · rw [← D.normalAfter_blockNext]
    exact (D.normal_stem u t).2
  rw [← D.normalAfter_blockNext]
  exact (D.normal_stem u t).2.symm

theorem occurrenceMove_bank_iff (i j : D.Occ) :
    D.OccurrenceMove i j ↔ j = D.T i ∨ i = j ∨
    ∃ u : D.Face, ∃ t : D.Along u,
      (i = D.blockNext (D.frontPos u t) ∧ j = D.rearPos u t) ∨
      (i = D.rearPos u t ∧ j = D.blockNext (D.frontPos u t)) := by
  rw [D.occurrenceMove_iff,D.same_cut_bank]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
