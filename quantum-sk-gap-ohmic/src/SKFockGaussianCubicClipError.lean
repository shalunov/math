module

public import SKFockGaussianCubicTail
public import SKFockSpatialCubicDominated

@[expose] public section

namespace SKFock

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

/-- Pointwise identical inside the literal physical force window, and
the cubic sign and magnitude are preserved outside it by clipping. -/
theorem physical_cubic_clip_error_pointwise {R : ℝ} (hR : 0≤R) (x : ℝ) :
    |x^3-physicalCubicClipValue R x|≤ if R < |x| then |x|^3 else 0 := by
  by_cases h : R < |x|
  · rw [if_pos h]
    let a := max (-R) (min R x)
    change |x^3-a^3|≤|x|^3
    by_cases hx : 0≤x
    · have ha : a=min R x := max_eq_right ((neg_nonpos.mpr hR).trans (le_min hR hx))
      have ha₀ : 0≤a := by rw [ha]; exact le_min hR hx
      have hp : a^3≤x^3 := pow_le_pow_left₀ ha₀ (by rw [ha]; exact min_le_right _ _) _
      rw [abs_of_nonneg (sub_nonneg.mpr hp),abs_of_nonneg hx]
      linarith [pow_nonneg ha₀ 3]
    · have hx' : x≤0 := (lt_of_not_ge hx).le
      have ha : a=max (-R) x := by unfold a; rw [min_eq_right (hx'.trans hR)]
      have ha₀ : a≤0 := by rw [ha]; exact max_le (neg_nonpos.mpr hR) hx'
      have hax : x≤a := by rw [ha]; exact le_max_right _ _
      have hp : (-a)^3≤(-x)^3 := pow_le_pow_left₀ (neg_nonneg.mpr ha₀) (neg_le_neg hax) _
      have hp' : x^3≤a^3 := by nlinarith only [hp]
      rw [abs_of_nonpos (sub_nonpos.mpr hp'),abs_of_nonpos hx']
      nlinarith only [pow_nonneg (neg_nonneg.mpr ha₀) 3]
  · rw [if_neg h]
    have h' := abs_le.mp (le_of_not_gt h)
    rw [physicalCubicClipValue,min_eq_right h'.2,max_eq_right h'.1,sub_self,abs_zero]

theorem gaussian_continuous_cubic_clip_error (m : ℝ) (v : ℝ≥0) {χ V R : ℝ}
    (hm : |m|≤χ) (hv : (v:ℝ)≤V) (hR : 0<R) :
    |(∫ x,x^3 ∂gaussianReal m v)-(∫ x,physicalCubicClipValue R x ∂gaussianReal m v)|≤
      48*Real.exp (χ+V/2)/R := by
  let μ := gaussianReal m v
  have h₃ : Integrable (fun x : ℝ=>x^3) μ :=
    integrable_pow_of_mem_interior_integrableExpSet (X:=fun x : ℝ=>x) (by simp [μ]) 3
  have hM : Measurable (physicalCubicClipValue R) := by unfold physicalCubicClipValue; fun_prop
  have hR₃ : Integrable (physicalCubicClipValue R) μ := by
    apply (integrable_const (R^3)).mono' hM.aestronglyMeasurable
    exact ae_of_all _ (fun x=>by
      unfold physicalCubicClipValue
      rw [Real.norm_eq_abs,abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩)
  have ht : Integrable (fun x : ℝ=>if R < |x| then |x|^3 else 0) μ := by
    have ha : Integrable (fun x : ℝ=>|x|^3) μ := by simpa only [abs_pow] using h₃.abs
    exact ha.indicator (measurableSet_lt measurable_const (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable)
  rw [← integral_sub h₃ hR₃,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (h₃.sub hR₃).norm ht (fun x=>?_)).trans
    (gaussian_absolute_cubic_tail m v hm hv hR)
  change ‖x^3-physicalCubicClipValue R x‖≤_
  rw [Real.norm_eq_abs]
  exact physical_cubic_clip_error_pointwise hR.le x

end SKFock

#print axioms SKFock.gaussian_continuous_cubic_clip_error
