module
public import SKColdPhysicalLinePositive
public import SKColdActualCircleSamples

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Current
open scoped ENNReal Classical
namespace SKCold

private theorem signP_mark_abs_sub (y : PathP) (t u : ℝ) :
    |signP y t-signP y u|=1-signP y t*signP y u := by
  unfold signP
  cases bitP y t <;> cases bitP y u <;> norm_num [sg]

private theorem signP_pair_integrable {μ : Measure PathP} [IsFiniteMeasure μ] (t u : ℝ) :
    Integrable (fun y=>signP y t*signP y u) μ := by
  refine (integrable_const (1:ℝ)).mono' ((signCoordP t).mul (signCoordP u)).aestronglyMeasurable
    (Eventually.of_forall fun y=>by rw [Real.norm_eq_abs,abs_mul,signUnitP,signUnitP,one_mul])

private theorem signP_mark_abs_sub_integrable {μ : Measure PathP} [IsFiniteMeasure μ] (t u : ℝ) :
    Integrable (fun y=>|signP y t-signP y u|) μ := by
  refine ((integrable_const (1:ℝ)).sub (signP_pair_integrable t u)).congr ?_
  exact Eventually.of_forall fun y=>(signP_mark_abs_sub y t u).symm

/-- Exact ordinary telegraph probability of a change between two
literal pins, including arbitrary small increments from either side. -/
theorem physical_prior_mark_displacement {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (t u : ℝ) :
    (∫ y,|signP y t-signP y u| ∂μ)=1-rho Γ |u-t| := by
  simp_rw [signP_mark_abs_sub]
  rw [integral_sub (integrable_const _) (signP_pair_integrable t u),
    freePriorPair_abs prior t u,integral_const,probReal_univ,smul_eq_mul,mul_one]

/-- The same finite cap on an actual conditioned circle. A path need
not be assumed left-continuous: the estimate uses the original Markov
coupling and literal normalizing probability of the closing event. -/
theorem physicalLoop_mark_displacement_le {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (t u : ℝ) :
    (∫ y,|signP y t-signP y u| ∂physicalLoopPrior μ β) ≤
      ((μ (physicalLoopEvent β))⁻¹).toReal*(1-rho Γ |u-t|) := by
  rw [physicalLoopPrior,integral_smul_measure,smul_eq_mul,
    ←physical_prior_mark_displacement prior t u]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  exact setIntegral_le_integral (signP_mark_abs_sub_integrable t u)
    (Eventually.of_forall fun y=>abs_nonneg _)

/-- Two-sided physical pin modulus under any bounded measurable genuine
Gibbs weight, with its actual normalizing denominator. -/
theorem physicalLoop_weighted_pin_modulus {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {W : PathP→ℝ} {B : ℝ} (hW : Measurable W) (hWB : ∀ y, |W y|≤B)
    (hZ : 0<∫ y,W y ∂physicalLoopPrior μ β) (s t u : ℝ) :
    |ratioP (physicalLoopPrior μ β) W (fun y=>signP y s*signP y t)-
      ratioP (physicalLoopPrior μ β) W (fun y=>signP y s*signP y u)| ≤
      (B*(((μ (physicalLoopEvent β))⁻¹).toReal*(1-rho Γ |u-t|)))/
        (∫ y,W y ∂physicalLoopPrior μ β) := by
  let P := physicalLoopPrior μ β
  let _ : IsProbabilityMeasure P := physicalLoopPrior_probability prior hΓ hβ
  have hB : 0≤B := by
    obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hWB y)
  have hi (v : ℝ) : Integrable (fun y=>W y*(signP y s*signP y v)) P := by
    apply (integrable_const B).mono' (hW.mul ((signCoordP s).mul (signCoordP v))).aestronglyMeasurable
    exact Eventually.of_forall fun y=>by
      change ‖W y*(signP y s*signP y v)‖≤B
      rw [Real.norm_eq_abs,abs_mul,abs_mul,signUnitP,signUnitP,one_mul,mul_one]
      exact hWB y
  have hiM : Integrable (fun y=>B*|signP y t-signP y u|) P :=
    (signP_mark_abs_sub_integrable t u).const_mul B
  unfold ratioP
  rw [←sub_div,abs_div,abs_of_pos hZ,←integral_sub (hi t) (hi u)]
  apply div_le_div_of_nonneg_right _ hZ.le
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hiM (Eventually.of_forall fun y=>?_)).trans ?_
  · rw [←mul_sub,←mul_sub,Real.norm_eq_abs,abs_mul,abs_mul,signUnitP,one_mul]
    exact mul_le_mul_of_nonneg_right (hWB y) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (physicalLoop_mark_displacement_le (β:=β) prior t u) hB

end SKCold
end
#print axioms SKCold.physical_prior_mark_displacement
#print axioms SKCold.physicalLoop_mark_displacement_le
#print axioms SKCold.physicalLoop_weighted_pin_modulus
