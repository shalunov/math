module
public import SKStrictLastHeatGap

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
namespace SK.ScalarCascade

theorem zero_step_translation (f : ℝ→ℝ) (hf : Measurable f) (v : ℝ≥0) :
    tiltedStat v (fun _=>1) f = fun x=>∫ y, f (x+y) ∂gaussianReal 0 v := by
  funext x
  simp only [tiltedStat,one_mul,integral_const,probReal_univ,smul_eq_mul,mul_one,div_one]
  have h := (integral_map (μ:=gaussianReal 0 v) (f:=f)
    (show Measurable (fun y : ℝ=>x+y) by fun_prop).aemeasurable
    hf.aestronglyMeasurable)
  rw [gaussianReal_map_const_add,zero_add] at h
  exact h

/-- The artificial predecessor at zero has zero hierarchy mass.
    Its exact Gaussian step differentiates by a simple average, so
    the same uniform terminal slope cap applies at this predecessor. -/
theorem zero_step_mean_deriv {f df : ℝ→ℝ} (hf : Measurable f) (hdm : Measurable df)
    (hd : ∀ x,HasDerivAt f (df x) x) (hF : ∀ x, |f x|≤1)
    {U : ℝ} (hU : ∀ x, |df x|≤U) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (tiltedStat v (fun _=>1) f) (∫ y,df (x+y) ∂gaussianReal 0 v) x := by
  rw [zero_step_translation f hf]
  let F := fun (z y : ℝ)=>f (z+y)
  let G := fun (z y : ℝ)=>df (z+y)
  have hfz (z : ℝ) : Measurable (F z) := hf.comp (by fun_prop)
  have hgz (z : ℝ) : Measurable (G z) := hdm.comp (by fun_prop)
  have hi : Integrable (F x) (gaussianReal 0 v) := Integrable.of_bound
    (hfz x).aestronglyMeasurable 1
    (Eventually.of_forall fun y=>by simpa only [F,Real.norm_eq_abs] using hF (x+y))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (s:=univ) univ_mem
    (Eventually.of_forall fun z=>(hfz z).aestronglyMeasurable) hi (hgz x).aestronglyMeasurable
    (Eventually.of_forall fun y z _=>?_ ) (integrable_const U)
    (Eventually.of_forall fun y z _=>?_ )).2
  · exact (by simpa only [G,Real.norm_eq_abs] using hU (z+y))
  · simpa only [F,G,Function.comp_def,id_eq,mul_one] using
      (hd (z+y)).comp z ((hasDerivAt_id z).add_const y)

theorem zero_step_slope_cap {f df : ℝ→ℝ} (hf : Measurable f) (hdm : Measurable df)
    (hd : ∀ x,HasDerivAt f (df x) x) (hF : ∀ x, |f x|≤1)
    {U : ℝ} (hU : ∀ x, |df x|≤U) (v : ℝ≥0) (x : ℝ) :
    deriv (tiltedStat v (fun _=>1) f) x ≤ U := by
  rw [(zero_step_mean_deriv hf hdm hd hF hU v x).deriv]
  exact (integral_mono (Integrable.of_bound
    (hdm.comp (by fun_prop : Measurable fun y : ℝ=>x+y)).aestronglyMeasurable U
      (Eventually.of_forall fun y=>by simpa only [Real.norm_eq_abs,Function.comp_apply] using hU (x+y)))
    (integrable_const U) (fun y=>(le_abs_self _).trans (hU (x+y)))).trans_eq (by simp)

end SK.ScalarCascade
end
end
#print axioms SK.ScalarCascade.zero_step_mean_deriv
#print axioms SK.ScalarCascade.zero_step_slope_cap
