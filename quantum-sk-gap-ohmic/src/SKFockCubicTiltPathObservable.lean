module

public import SKFockOneRootPhysicalForce
public import SKFockSpatialCubicDominated

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open Filter MeasureTheory Set Marked ProbabilityTheory SKFock
open scoped ENNReal NNReal

/-- The bounded normalized one-time path observable with the exact
Gaussian conditional law. The sign is -signP because the original
Hamiltonian uses the opposite spin reading to Marked's. -/
def clippedCubicOnSpinPath (β : ℝ) (K : ℝ→ℝ) (R : ℝ) (y : PathP) : ℝ :=
  -signP y 0*(∫ z,physicalCubicClipValue R z ∂gaussianReal
    (originalSourceLinearForce β K y) (Real.toNNReal (K 0)))/(2*(1+R^3))

theorem clippedCubicOnSpinPath_measurable {β R : ℝ} {K : ℝ→ℝ} (hK : Measurable K) :
    Measurable (clippedCubicOnSpinPath β K R) := by
  unfold clippedCubicOnSpinPath
  apply Measurable.div_const ((signCoordP 0).neg.mul ?_)
  let μ := gaussianReal 0 (Real.toNNReal (K 0))
  let F := originalSourceLinearForce β K
  let clip := physicalCubicClipValue R
  have hclip : Measurable clip := by unfold clip physicalCubicClipValue; fun_prop
  have hf : Measurable F := originalSourceLinearForce_measurable β hK
  have hJ : Measurable (fun p : PathP×ℝ=>clip (p.2+F p.1)) :=
    hclip.comp (measurable_snd.add (hf.comp measurable_fst))
  have hM (y : PathP) :
      (∫ z,clip z ∂gaussianReal (F y) (Real.toNNReal (K 0))) =
       ∫ z,clip (z+F y) ∂μ := by
    have h := gaussianReal_map_add_const (μ:=0) (v:=Real.toNNReal (K 0)) (F y)
    rw [zero_add] at h
    change Measure.map (fun z=>z+F y) μ = _ at h
    rw [←h]
    exact integral_map (show AEMeasurable (fun z : ℝ=>z+F y) μ from
      (measurable_id.add_const (F y)).aemeasurable) hclip.aestronglyMeasurable
  change Measurable (fun y=>∫ z,clip z ∂gaussianReal (F y) (Real.toNNReal (K 0)))
  simp_rw [hM]
  exact hJ.stronglyMeasurable.integral_prod_right'.measurable

theorem clippedCubicOnSpinPath_abs_le {β R : ℝ} {K : ℝ→ℝ} (hR : 0<R) (y : PathP) :
    |clippedCubicOnSpinPath β K R y|≤1/2 := by
  let P := gaussianReal (originalSourceLinearForce β K y) (Real.toNNReal (K 0))
  have hd : 0<2*(1+R^3) := by positivity
  have hB (x : ℝ) : |physicalCubicClipValue R x|≤R^3 := by
    unfold physicalCubicClipValue
    rw [abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact abs_le.mpr ⟨le_max_left ..,max_le (neg_le_self hR.le) (min_le_left ..)⟩
  have hi : |(∫ z,physicalCubicClipValue R z ∂P)|≤R^3 := by
    rw [←Real.norm_eq_abs]
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=P) (f:=physicalCubicClipValue R)
        (C:=R^3) (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hB x)))
  unfold clippedCubicOnSpinPath
  rw [abs_div,abs_mul,abs_neg,signUnitP,one_mul,abs_of_pos hd]
  exact (div_le_iff₀ hd).mpr (hi.trans (by linarith))

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.clippedCubicOnSpinPath_measurable
#print axioms SK.PhysicalRenewal.Mehl.clippedCubicOnSpinPath_abs_le
