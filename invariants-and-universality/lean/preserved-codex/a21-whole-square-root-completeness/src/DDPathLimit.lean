import DDChains
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances)

theorem finite_mono (N : ℕ) : Monotone (fun h => (finitePaths T e N h)ᶜ) := by
  intro i k hik x hxi hxk
  obtain ⟨j,hj⟩ := hxk
  exact hxi ⟨j,fun n hl hh => hj n hl (hh.trans_le hik)⟩

def allowance (n : ℕ) : ℝ := 32*(1/2:ℝ)^n

theorem allowance_pos (n : ℕ) : 0 < allowance n := by unfold allowance; positivity

theorem allowance_vanish : Tendsto allowance atTop (𝓝 0) := by
  simpa only [mul_zero] using! (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (32:ℝ)

variable [MeasurableSpace Letter] [BorelSpace Letter]

theorem limit_paths {μ : ProbabilityMeasure (Tape Letter)}
    {ν : ℕ → ProbabilityMeasure (Tape Letter)} (ht : Tendsto ν atTop (𝓝 μ))
    (hv : ∀ N h, ∀ᶠ n in atTop,
      ((ν n : Measure _) (finitePaths T e N h)ᶜ).toReal ≤ allowance N) :
    ∀ᵐ x ∂(μ : Measure (Tape Letter)), paths T e x := by
  let m : Measure (Tape Letter) := μ
  let F := {x | ¬paths T e x}
  have b (N : ℕ) : (m F).toReal ≤ allowance N := by
    have sub : F ⊆ ⋃ h, (finitePaths T e N h)ᶜ := by
      intro x hx
      by_contra hn
      apply hx
      apply chains_path T e (N:=N)
      intro h
      by_contra hh
      exact hn (mem_iUnion.mpr ⟨h,hh⟩)
    rw [← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (allowance_pos N).le]
    apply (measure_mono sub).trans
    rw [(finite_mono T e N).measure_iUnion]
    refine iSup_le fun h => ?_
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (allowance_pos N).le]
    exact open_limit_bound ht (finite_closed T e N h).isOpen_compl (allowance_pos N).le (hv N h)
  have hzero : (m F).toReal = 0 :=
    le_antisymm (ge_of_tendsto allowance_vanish (Eventually.of_forall b)) ENNReal.toReal_nonneg
  exact ae_iff.mpr (((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top _ _))

end ToralAbC.Nested.Descent.Shift.Paired
