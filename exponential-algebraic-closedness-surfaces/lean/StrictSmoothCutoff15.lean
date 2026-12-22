module
public import StrictTrueAnnulus15
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
namespace EAC.ResultI.StrictCone

def unitCut (z : ℂ) : ℝ := Real.smoothTransition ((Complex.normSq z - 1)/3)
def radialCut (e : ℝ) (z : ℂ) : ℝ := unitCut (e⁻¹ • z)

theorem unitCut_c1 : ContDiff ℝ 1 unitCut := by
  have sq : ContDiff ℝ 1 (fun z : ℂ => Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (Real.smoothTransition.contDiff (n:=1)).comp ((sq.sub contDiff_const).div_const 3)

theorem unitCut_low (z : ℂ) (h : ‖z‖ ≤ 1) : unitCut z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [←Complex.sq_norm]; nlinarith [norm_nonneg z]

theorem unitCut_high (z : ℂ) (h : 2 ≤ ‖z‖) : unitCut z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [←Complex.sq_norm]; nlinarith

theorem radialCut_c1 (e : ℝ) : ContDiff ℝ 1 (radialCut e) :=
  unitCut_c1.comp ((e⁻¹ • ContinuousLinearMap.id ℝ ℂ) : ℂ →L[ℝ] ℂ).contDiff

theorem radialCut_bounds (e : ℝ) (z : ℂ) : 0 ≤ radialCut e z ∧ radialCut e z ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem radialCut_low {e : ℝ} (he : 0 < e) (z : ℂ) (h : ‖z‖ ≤ e) : radialCut e z = 0 := by
  apply unitCut_low
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),inv_mul_eq_div]
  exact (div_le_one he).mpr h

theorem radialCut_high {e : ℝ} (he : 0 < e) (z : ℂ) (h : 2*e ≤ ‖z‖) : radialCut e z = 1 := by
  apply unitCut_high
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),inv_mul_eq_div]
  exact (le_div_iff₀ he).mpr h

theorem radialCut_fderiv_outside {e : ℝ} (he : 0 < e) (z : ℂ) (h : z ∉ cutoffRing e) :
    fderiv ℝ (radialCut e) z = 0 := by
  by_cases low : ‖z‖ < e
  · have hz : radialCut e =ᶠ[𝓝 z] fun _ => 0 :=
      (continuous_norm.continuousAt.eventually_lt continuousAt_const low).mono
        fun y hy => radialCut_low he y hy.le
    rw [hz.fderiv_eq]; exact (hasFDerivAt_const ..).fderiv
  · have hi : 2*e < ‖z‖ := lt_of_not_ge (fun hh => h ⟨le_of_not_gt low,hh⟩)
    have hz : radialCut e =ᶠ[𝓝 z] fun _ => 1 :=
      (continuousAt_const.eventually_lt continuous_norm.continuousAt hi).mono
        fun y hy => radialCut_high he y hy.le
    rw [hz.fderiv_eq]; exact (hasFDerivAt_const ..).fderiv

theorem radialCut_uniform : ∃ A : ℝ, 0 ≤ A ∧ ∀ e : ℝ, 0 < e → ∀ z v : ℂ,
    ‖fderiv ℝ (radialCut e) z v‖ ≤ A * ‖v‖ / e := by
  obtain ⟨M,b⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn
    (unitCut_c1.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro e ep z v
  by_cases hz : z ∈ cutoffRing e
  · let L : ℂ →L[ℝ] ℂ := e⁻¹ • ContinuousLinearMap.id ℝ ℂ
    have inb : L z ∈ closedBall 0 2 := by
      change e⁻¹ • z ∈ closedBall 0 2
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ep.le),inv_mul_eq_div]
      exact (div_le_iff₀ ep).mpr hz.2
    have h := ((unitCut_c1.differentiable (by simp) (L z)).hasFDerivAt.comp z L.hasFDerivAt).fderiv
    change ‖fderiv ℝ (unitCut ∘ L) z v‖ ≤ _
    rw [h]
    calc
      _ ≤ ‖fderiv ℝ unitCut (L z)‖ * ‖L v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max 0 M * ‖L v‖ := by gcongr; exact (b _ inb).trans (le_max_right _ _)
      _ = _ := by
        change max 0 M * ‖e⁻¹ • v‖ = _
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ep.le)]; ring
  · rw [radialCut_fderiv_outside ep z hz]; simpa using div_nonneg (mul_nonneg (le_max_left _ _) (norm_nonneg v)) ep.le

end EAC.ResultI.StrictCone
end
