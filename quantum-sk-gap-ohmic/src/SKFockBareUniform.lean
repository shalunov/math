module

public import SKFockBareTime

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology

theorem oscillator_free_difference_bound (w q t : ℝ) (hw : 0 < w) (hq : w ≤ q) :
    Transfer.free w t - Transfer.free q t ≤ (q-w)/w := by
  let z := (q-w)*|t|
  have hz : 0 ≤ z := mul_nonneg (sub_nonneg.mpr hq) (abs_nonneg t)
  have hF : Transfer.free q t = Transfer.free w t * Real.exp (-z) := by
    rw [Transfer.free, Transfer.free, ← Real.exp_add]
    congr 1
    dsimp [z]
    ring
  rw [hF, ← mul_one_sub]
  apply (mul_le_mul_of_nonneg_left (show 1-Real.exp (-z) ≤ z by
    linarith [Real.one_sub_le_exp_neg z]) (Real.exp_pos _).le).trans
  have hU : w * |t| ≤ Real.exp (w*|t|) := by linarith [Real.add_one_le_exp (w*|t|)]
  have hB : Transfer.free w t * |t| ≤ 1/w := by
    rw [Transfer.free, neg_mul, Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) hw]
    simpa only [mul_comm |t| w, one_mul] using hU
  dsimp [z]
  calc
    _ = (q-w)*(Transfer.free w t * |t|) := by simp only [Transfer.free]; ring
    _ ≤ (q-w)*(1/w) := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hq)
    _ = _ := by ring

theorem cutoff_tail_mass_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0 < w) :
    Tendsto (fun n => μ.real (cutoffActive n)ᶜ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n => (cutoffActive n)ᶜ.indicator (fun _ => (1 : ℝ))) (f := fun _ => (0 : ℝ))
    (fun _ : ℝ => (1 : ℝ))
    (fun n => (measurable_const.indicator (cutoffActive_measurable n).compl).aestronglyMeasurable)
    (integrable_const 1) ?_ ?_
  · rw [integral_zero] at h
    refine h.congr (fun n => ?_)
    exact integral_indicator_one (cutoffActive_measurable n).compl
  · intro n
    apply Eventually.of_forall
    intro w
    by_cases hw : w ∈ (cutoffActive n)ᶜ
    · simp [indicator_of_mem hw]
    · simp [indicator_of_notMem hw]
  · filter_upwards [hpos] with w hw
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [cutoffActive_eventually w hw] with n hn
    exact (indicator_of_notMem (show w ∉ (cutoffActive n)ᶜ from not_not_intro hn) _).symm

/-- In fact the literal finite exponential kernels converge globally uniformly,
not merely locally uniformly as needed for the original cutoff. -/
theorem bareTime_global_uniform_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0 < w) (hχ : Integrable (fun w => 2/w) μ) :
    ∃ error : ℕ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ n t, |Passive.line μ t - bareTime μ n t| ≤ error n := by
  let T (n : ℕ) (w : ℝ) : ℝ := (cutoffActive n)ᶜ.indicator (fun _ => (1 : ℝ)) w
  let D (n : ℕ) (w : ℝ) : ℝ := (zeroClock n/2) * (2/w)
  let e (n : ℕ) : ℝ := μ.real (cutoffActive n)ᶜ + (zeroClock n/2) * (∫ w, 2/w ∂μ)
  have he : Tendsto e atTop (𝓝 0) := by
    have hh := ((zeroClock_tendsto.div_const 2).mul (tendsto_const_nhds (x := ∫ w, 2/w ∂μ)))
    have hl := (cutoff_tail_mass_tendsto μ hpos).add hh
    simpa only [zero_div, zero_mul, add_zero, e] using hl
  refine ⟨e,he,?_⟩
  intro n t
  rw [abs_of_nonneg (sub_nonneg.mpr (bareTime_le_line μ n t hpos))]
  have hL : Integrable (fun w : ℝ => Transfer.free w t) μ := by
    apply (integrable_const (1 : ℝ)).mono' (by unfold Transfer.free; fun_prop)
    filter_upwards [hpos] with w hw
    rw [Transfer.free, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) (abs_nonneg t)
  let I : ℝ → ℝ := (cutoffActive n).indicator (fun w => Transfer.free (cutoffRounded n w) t)
  have hI : Integrable I μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      have h := cutoffRounded_measurable n
      exact (show Measurable (fun w => Transfer.free (cutoffRounded n w) t) by unfold Transfer.free; fun_prop).indicator
        (cutoffActive_measurable n)
    · filter_upwards [hpos] with w hw
      by_cases h : w ∈ cutoffActive n
      · have hq := hw.trans_le (cutoffRounded_bounds n w hw.le).1
        rw [show I w = _ from indicator_of_mem h _, Transfer.free, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (abs_nonneg t)
      · rw [show I w = 0 from indicator_of_notMem h _, norm_zero]
        exact zero_le_one
  have hT : Integrable (T n) μ := (integrable_const _).indicator (cutoffActive_measurable n).compl
  have hD : Integrable (D n) μ := hχ.const_mul _
  calc
    _ = ∫ w, Transfer.free w t - I w ∂μ := by
      rw [bareTime_eq_integral, integral_sub hL hI]
      rfl
    _ ≤ ∫ w, T n w + D n w ∂μ := by
      apply integral_mono_ae (hL.sub hI) (hT.add hD)
      filter_upwards [hpos] with w hw
      have hDn : 0 ≤ D n w := by dsimp [D]; have := zeroClock_pos n; positivity
      change Transfer.free w t - I w ≤ T n w + D n w
      by_cases h : w ∈ cutoffActive n
      · rw [show I w = _ from indicator_of_mem h _, show T n w = 0 from
          indicator_of_notMem (show w ∉ (cutoffActive n)ᶜ from not_not_intro h) _, zero_add]
        have ⟨ha,hb⟩ := cutoffRounded_bounds n w hw.le
        have hh := oscillator_free_difference_bound w (cutoffRounded n w) t hw ha
        have hd : D n w = zeroClock n/w := by dsimp [D]; ring
        rw [hd]
        exact hh.trans (div_le_div_of_nonneg_right (by linarith) hw.le)
      · rw [show I w = 0 from indicator_of_notMem h _, sub_zero,
          show T n w = 1 from indicator_of_mem (show w ∈ (cutoffActive n)ᶜ from h) _]
        have hw₀ : Transfer.free w t ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) (abs_nonneg t))
        linarith
    _ = e n := by
      rw [integral_add hT hD, show (∫ w, T n w ∂μ) = μ.real (cutoffActive n)ᶜ from
        integral_indicator_one (cutoffActive_measurable n).compl,
        show (∫ w, D n w ∂μ) = _ from integral_const_mul _ _]

end SKFock

#print axioms SKFock.bareTime_global_uniform_bound
