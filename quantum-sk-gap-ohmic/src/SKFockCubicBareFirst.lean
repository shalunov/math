module

public import SKFockBareCutoff

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology BigOperators

/-- The literal oscillator loading's bare first frequency moment is
the first moment of the actual active rounded spectral atoms. -/
theorem original_cutoff_bare_first_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    (∑ j : Fin ((n+1)^2), 2*cutoffGrid n j*(Real.sqrt (cutoffWeight μ n j))^2) =
      2*(∫ w,(cutoffActive n).indicator (cutoffRounded n) w ∂μ) := by
  have he (w : ℝ) : (cutoffActive n).indicator (cutoffRounded n) w =
      ∑ j : Fin ((n+1)^2),(cutoffCell n j).indicator (fun _ : ℝ=>cutoffGrid n j) w :=
    cutoff_partition_eq n id w
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun j _ =>
    (integrable_const _).indicator (cutoffCell_measurable n j)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator (cutoffCell_measurable n j),setIntegral_const]
  have hnn : 0≤cutoffWeight μ n j := measureReal_nonneg
  rw [Real.sq_sqrt hnn]
  change 2*cutoffGrid n j*cutoffWeight μ n j =
    2*(cutoffWeight μ n j*cutoffGrid n j)
  ring

/-- Physical bare first moment convergence in the original upward mesh;
the first source moment cannot be supplied by weak convergence alone. -/
theorem original_cutoff_bare_first_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ,0<w) (hI : Integrable (id : ℝ→ℝ) μ) :
    Tendsto (fun n : ℕ=>∑ j : Fin ((n+1)^2),
      2*cutoffGrid n j*(Real.sqrt (cutoffWeight μ n j))^2)
      atTop (𝓝 (2*∫ w,w ∂μ)) := by
  simp_rw [original_cutoff_bare_first_integral μ]
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun w : ℝ=>w+1)
  · exact .of_forall (fun n=>
      ((cutoffRounded_measurable n).indicator (cutoffActive_measurable n)).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro n
    filter_upwards [hpos] with w hw
    by_cases ha : w∈cutoffActive n
    · rw [indicator_of_mem ha,Real.norm_of_nonneg (hw.le.trans (cutoffRounded_bounds n w hw.le).1)]
      have hn : zeroClock n≤1 := by
        unfold zeroClock
        apply (div_le_one (by positivity : 0<(n:ℝ)+1)).mpr
        linarith only [Nat.cast_nonneg (α:=ℝ) n]
      linarith [(cutoffRounded_bounds n w hw.le).2]
    · rw [indicator_of_notMem ha,norm_zero]
      positivity
  · exact hI.add (integrable_const _)
  · filter_upwards [hpos] with w hw
    apply (cutoffRounded_tendsto w hw.le).congr'
    filter_upwards [cutoffActive_eventually w hw] with n hn
    rw [indicator_of_mem hn]

end SKFock

#print axioms SKFock.original_cutoff_bare_first_tendsto
