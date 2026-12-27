import IU1077PassCurve
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem unit_cover_index (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 ((n : ℝ)+1)) :
    ∃ k : Fin (n+1), t ∈ Set.Icc (k.val : ℝ) ((k.val : ℝ)+1) := by
  induction n with
  | zero => exact ⟨0,by simpa using ht⟩
  | succ n ih =>
    by_cases h : t ≤ (n : ℝ)+1
    · obtain ⟨k,hk⟩ := ih ⟨ht.1,h⟩
      exact ⟨k.castSucc,hk⟩
    refine ⟨Fin.last (n+1),?_,ht.2⟩
    rw [Fin.val_last,Nat.cast_add_one]
    exact (lt_of_not_ge h).le

variable (s : D.Survivor)

/-- One unit of real time for each of the original passes. -/
def routeDuration : ℝ := ((D.routeOcc s).length : ℝ) + 1

def passInterval (k : D.RouteIndex s) : Set ℝ := Set.Icc (k.val : ℝ) ((k.val : ℝ)+1)

theorem routeDuration_eq : D.routeDuration s = ((Fintype.card (D.RouteIndex s) : ℕ) : ℝ) := by
  rw [routeDuration,Fintype.card_fin,Nat.cast_add_one]

theorem routeDuration_pos : 0 < D.routeDuration s :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

theorem passInterval_start (k : D.RouteIndex s) : (k.val : ℝ) ∈ D.passInterval s k :=
  ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩

theorem passInterval_end (k : D.RouteIndex s) : (k.val : ℝ)+1 ∈ D.passInterval s k :=
  ⟨le_add_of_nonneg_right zero_le_one,le_rfl⟩

theorem passInterval_iff (k : D.RouteIndex s) (t : ℝ) :
    t ∈ D.passInterval s k ↔ t - k.val ∈ Set.Icc (0 : ℝ) 1 := by
  change (↑k.val ≤ t ∧ t ≤ ↑k.val + 1) ↔ (0 ≤ t - ↑k.val ∧ t - ↑k.val ≤ 1)
  rw [sub_nonneg,sub_le_iff_le_add,add_comm (1 : ℝ)]

theorem passInterval_add (k : D.RouteIndex s) {u : ℝ} (h : u ∈ Set.Icc 0 1) :
    (k.val : ℝ) + u ∈ D.passInterval s k := by
  rw [D.passInterval_iff,add_sub_cancel_left]
  exact h

theorem passInterval_subset (k : D.RouteIndex s) :
    D.passInterval s k ⊆ Set.Icc 0 (D.routeDuration s) := by
  intro t h
  have le : (k.val : ℝ) ≤ ((D.routeOcc s).length : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
  exact ⟨(Nat.cast_nonneg k.val).trans h.1,h.2.trans (add_le_add le le_rfl)⟩

theorem passInterval_cover :
    Set.Icc 0 (D.routeDuration s) = ⋃ k : D.RouteIndex s, D.passInterval s k := by
  ext t
  rw [Set.mem_iUnion]
  exact ⟨unit_cover_index (D.routeOcc s).length,fun ⟨k,h⟩ => D.passInterval_subset s k h⟩

/-- Distinct intervals overlap exactly at a common integer joint. -/
theorem passInterval_overlap {i j : D.RouteIndex s} (h : i < j) (t : ℝ) :
    t ∈ D.passInterval s i ∧ t ∈ D.passInterval s j ↔
    i.val+1 = j.val ∧ t = (j.val : ℝ) := by
  have le : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    rw [← Nat.cast_add_one]
    exact Nat.cast_le.mpr h
  constructor
  · rintro ⟨hi,hj⟩
    have he := le_antisymm le (hj.1.trans hi.2)
    rw [← Nat.cast_add_one] at he
    exact ⟨Nat.cast_injective he,le_antisymm (hi.2.trans le) hj.1⟩
  rintro ⟨eq,rfl⟩
  refine ⟨?_,D.passInterval_start s j⟩
  rw [← eq,Nat.cast_add_one]
  exact D.passInterval_end s i

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
