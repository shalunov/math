import IU1077FirstFreeReturn
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- A bank switch leaves the occurrence itself unchanged precisely
when the rendered rear wraps to the first front slot. -/
theorem bank_wrap_iff (i : D.Occ) (hi : D.StemOcc i) :
    D.blockNext i = D.B i ↔
      ∃ u : D.Face, ∃ t : D.Along u, i = D.rearPos u t ∧ t.val = 0 := by
  constructor
  · intro h
    obtain ⟨u,t,⟨he,hb⟩|⟨he,hb⟩⟩ := (D.bank_some _ _).mp ((D.B_lookup i).mpr hi)
    · have bad := h.trans hb
      rw [he,← D.local_front_pos,← D.local_rear_pos,(D.blockNext_face u _).1] at bad
      have hv := congrArg Fin.val (D.local_injective u bad)
      have ht : t.val < D.stemWidth u := t.isLt
      simp only [D.local_next_val,localFront,localRear] at hv
      split_ifs at hv <;> omega
    refine ⟨u,t,he,?_⟩
    have eq := h.trans hb
    rw [he,← D.local_rear_pos,← D.local_front_pos,(D.blockNext_face u _).1] at eq
    have hv := congrArg Fin.val (D.local_injective u eq)
    have ht : t.val < D.stemWidth u := t.isLt
    simp only [D.local_next_val,localFront,localRear] at hv
    split_ifs at hv <;> omega
  rintro ⟨u,t,rfl,h⟩
  have e : D.BankStep (D.rearPos u t) (D.frontPos u t) := ⟨u,t,.inr ⟨rfl,rfl⟩⟩
  rw [(D.B_some ((D.bank_some _ _).mpr e)).1,← D.local_rear_pos,← D.local_front_pos,
    (D.blockNext_face u _).1,(D.local_rear_wrap u t h).1]
  exact congrArg (D.localOcc u) (Fin.ext h.symm)

/-- One internal step, using the literal bank crossing at the raw arrival. -/
theorem turn_bank {i j : D.Occ} (h : D.bankMate (D.rawMate i) = some j) :
    D.StemOcc (D.rawMate i) ∧ D.Stroke .bank (D.rawMate i) j ∧
    D.J i = j ∧ D.normalBefore (D.T i) = D.normalBefore j ∧
    D.OccurrenceMove i (D.T i) ∧ D.OccurrenceMove (D.T i) j ∧
    (D.T i = j ↔ ∃ u : D.Face, ∃ t : D.Along u, D.rawMate i = D.rearPos u t ∧ t.val = 0) := by
  obtain ⟨e,_,_,s,stem,_⟩ := D.B_some h
  have cut : D.normalBefore (D.T i) = D.normalBefore j := by
    rw [(D.T_read i).1,← D.normalAfter_blockNext]
    exact (D.normal_bank h).2
  refine ⟨stem,s,e,cut,.turn _,.same cut,?_⟩
  rw [(D.T_read i).1,← e]
  exact D.bank_wrap_iff _ stem

/-- The final raw arrival is free. The next cut belongs to its sigma
successor. No equality with the before-cut of the arrival is needed. -/
theorem turn_free {i : D.Occ} {b : D.Address} (e : D.rawMate i = D.site b) :
    D.FreeOcc (D.rawMate i) ∧ D.bankMate (D.rawMate i) = none ∧
    D.J i = D.site b ∧ D.normalBefore (D.T i) = D.normalBefore (D.site (D.sigma b)) ∧
    D.OccurrenceMove i (D.T i) ∧ D.OccurrenceMove (D.T i) (D.site (D.sigma b)) := by
  have cut : D.normalBefore (D.T i) = D.normalBefore (D.site (D.sigma b)) := by
    rw [(D.T_read i).1,← D.normalAfter_blockNext,e,D.pre_sigma]
  refine ⟨e.symm ▸ D.site_free b,?_,?_,cut,.turn _,.same cut⟩
  · rw [e,← D.B_fixed,D.B_site]
  rw [(D.J_read i).1,e,D.B_site]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
