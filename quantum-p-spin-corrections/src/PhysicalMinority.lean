module

public import Paper3.Occupation
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology
namespace Paper3.UnfrozenTwoFlip

/-- The duration away from the initial sign on an actual encoded path. -/
def away (L : ℝ) (b : Bool) (ω : Paper3.Loop) :=
  ∫ t in Icc (0:ℝ) L, (if Paper3.value ω t = b then (0:ℝ) else 1)

def minority (L : ℝ) (b : Bool) (ω : Paper3.Loop) :=
  min (away L b ω) (L - away L b ω)

theorem actual_twoClock_indicator (u : Fin 2 → ℝ) (b : Bool) (t : ℝ) :
    (if Paper3.value (Paper3.encode 1 b u) t = b then (0:ℝ) else 1) =
    (Ico (min (u 0) (u 1)) (max (u 0) (u 1))).indicator (fun _ => (1:ℝ)) t := by
  classical
  have hx : Paper3.value (Paper3.encode 1 b u) t =
      xor b (decide ((((if u 0 ≤ t then 1 else 0) + (if u 1 ≤ t then 1 else 0) : ℕ) % 2) = 1)) := by
    unfold Paper3.value
    change xor b (decide (((∑ j ∈ Finset.range (Nat.succ (Nat.succ 0)),
      if (Paper3.encode 1 b u).2.2 j ≤ t then 1 else 0 : ℕ) % 2) = 1)) = _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rfl
  rw [hx]
  by_cases h₀ : u 0 ≤ t <;> by_cases h₁ : u 1 ≤ t <;> cases b <;>
    simp [h₀,h₁,Set.indicator,Ico, min_le_iff,lt_max_iff, not_le.mp, *,not_lt.mpr]

theorem actual_twoClock_away {L : ℝ} (u : Fin 2 → ℝ) (b : Bool)
    (hu : ∀ i, u i ∈ Icc 0 L) :
    away L b (Paper3.encode 1 b u) = |u 1-u 0| := by
  let lo := min (u 0) (u 1)
  let hi := max (u 0) (u 1)
  have hsub : Ico lo hi ⊆ Icc 0 L := by
    intro x hx
    exact ⟨(le_min (hu 0).1 (hu 1).1).trans hx.1,
      hx.2.le.trans (max_le (hu 0).2 (hu 1).2)⟩
  unfold away
  simp_rw [actual_twoClock_indicator]
  rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub]
  simp only [setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
  rw [max_sub_min_eq_abs,abs_sub_comm, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem actual_twoClock_minority {L : ℝ} (u : Fin 2 → ℝ) (b : Bool)
    (hu : ∀ i, u i ∈ Icc 0 L) :
    minority L b (Paper3.encode 1 b u) = min |u 1-u 0| (L-|u 1-u 0|) := by
  simp [minority,actual_twoClock_away u b hu]

end Paper3.UnfrozenTwoFlip
