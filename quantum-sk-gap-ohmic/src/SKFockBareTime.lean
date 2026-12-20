module

public import SKFockBareCutoff
public import ProperTransfer

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology BigOperators

noncomputable def bareTime (μ : Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin ((n+1)^2), cutoffWeight μ n j * Transfer.free (cutoffGrid n j) t

theorem bareTime_eq_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (t : ℝ) :
    bareTime μ n t =
      ∫ w, (cutoffActive n).indicator (fun w => Transfer.free (cutoffRounded n w) t) w ∂μ := by
  unfold bareTime
  simp_rw [cutoff_partition_eq n (fun w => Transfer.free w t)]
  rw [integral_finsetSum Finset.univ (fun j _ =>
    (integrable_const _).indicator (cutoffCell_measurable n j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator (cutoffCell_measurable n j), setIntegral_const]
  rfl

theorem bareLine_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0 < w) (hχ : Integrable (fun w => 2/w) μ) :
    Integrable (Passive.line μ) := by
  have hj : Integrable (Function.uncurry Transfer.free) (μ.prod volume) := by
    apply (integrable_prod_iff (by unfold Function.uncurry Transfer.free; fun_prop)).mpr
    constructor
    · filter_upwards [hpos] with w hw
      exact (Transfer.free_integral w hw).1
    · apply hχ.congr
      filter_upwards [hpos] with w hw
      have hnorm (t : ℝ) : ‖Transfer.free w t‖ = Transfer.free w t :=
        Real.norm_of_nonneg (Real.exp_pos _).le
      simpa only [Function.uncurry, hnorm] using (Transfer.free_integral w hw).2.symm
  exact hj.integral_prod_right

theorem bareTime_integrable (μ : Measure ℝ) (n : ℕ) : Integrable (bareTime μ n) := by
  apply integrable_finsetSum
  intro j _
  exact ((Transfer.free_integral _ (cutoffGrid_pos n j)).1).const_mul _

theorem bareTime_nonneg (μ : Measure ℝ) (n : ℕ) (t : ℝ) : 0 ≤ bareTime μ n t := by
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le

theorem bareTime_le_line (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (t : ℝ)
    (hpos : ∀ᵐ w ∂μ, 0 < w) : bareTime μ n t ≤ Passive.line μ t := by
  rw [bareTime_eq_integral]
  have hI : Integrable (fun w : ℝ => Real.exp (-w*|t|)) μ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [hpos] with w hw
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) (abs_nonneg t)
  refine integral_mono_of_nonneg ?_ hI ?_
  · apply Eventually.of_forall
    intro w
    by_cases hw : w ∈ cutoffActive n
    · rw [indicator_of_mem hw]
      exact (Real.exp_pos _).le
    · simp [indicator_of_notMem hw]
  · filter_upwards [hpos] with w hw
    by_cases h : w ∈ cutoffActive n
    · rw [indicator_of_mem h, Transfer.free, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right
        (neg_le_neg (cutoffRounded_bounds n w hw.le).1) (abs_nonneg t)
    · rw [indicator_of_notMem h]
      exact (Real.exp_pos _).le

theorem bareTime_cosine (μ : Measure ℝ) (n : ℕ) (s : ℝ) :
    (∫ t, Real.cos (s*t) * bareTime μ n t) =
      ∑ j : Fin ((n+1)^2),
        2*cutoffGrid n j*(Real.sqrt (cutoffWeight μ n j))^2/((cutoffGrid n j)^2+s^2) := by
  have hjI (j : Fin ((n+1)^2)) :
      Integrable (fun t : ℝ => Real.cos (s*t) * Transfer.free (cutoffGrid n j) t) := by
    apply ((Transfer.free_integral _ (cutoffGrid_pos n j)).1).bdd_mul
      (f := fun t : ℝ => Real.cos (s*t)) (by fun_prop)
    exact Eventually.of_forall fun t => Real.abs_cos_le_one (s*t)
  have he (t : ℝ) : Real.cos (s*t) * bareTime μ n t =
      ∑ j : Fin ((n+1)^2), cutoffWeight μ n j *
        (Real.cos (s*t) * Transfer.free (cutoffGrid n j) t) := by
    unfold bareTime
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun j _ => (hjI j).const_mul _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, Transfer.free_cos (cutoffGrid_pos n j)]
  have hj : 0 ≤ cutoffWeight μ n j := measureReal_nonneg
  rw [Real.sq_sqrt hj]
  ring

/-- True finite exponential baths from the exact discretized oscillator
couplings converge in time L¹. Their real two-sided cosine transform has the
printed physical coefficient 2Ω g², including the static value. -/
theorem bareTime_L1 (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0 < w) (hχ : Integrable (fun w => 2/w) μ) :
    Tendsto (fun n => ∫ t, |Passive.line μ t - bareTime μ n t|) atTop (𝓝 0) := by
  have hI := bareLine_integrable μ hpos hχ
  have hfull := (Transfer.spectral_integral hpos hI).2.1
  have hlim := (original_bare_cutoff_axis μ hpos hχ 0 le_rfl).1
  have hbare := (integral_congr_ae (show (fun w => bareKernel 0 w) =ᵐ[μ] (fun w => 2/w) by
    filter_upwards [hpos] with w hw; exact bareKernel_zero w hw))
  rw [hbare, ← hfull] at hlim
  have htarget : Tendsto (fun n => ∫ t, bareTime μ n t) atTop (𝓝 (∫ t, Passive.line μ t)) := by
    refine hlim.congr fun n => ?_
    simpa only [zero_mul, Real.cos_zero, one_mul, zero_pow (by decide : 2 ≠ 0)] using
      (bareTime_cosine μ n 0).symm
  have hl := (tendsto_const_nhds (x := ∫ t, Passive.line μ t)).sub htarget
  have hr (n : ℕ) : (∫ t, |Passive.line μ t - bareTime μ n t|) =
    (∫ t, Passive.line μ t) - (∫ t, bareTime μ n t) := by
    rw [← integral_sub hI (bareTime_integrable μ n)]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => abs_of_nonneg (sub_nonneg.mpr (bareTime_le_line μ n t hpos))
  have hp := hl.congr fun n => (hr n).symm
  simpa only [sub_self] using hp

end SKFock

#print axioms SKFock.bareTime_cosine
#print axioms SKFock.bareTime_L1
