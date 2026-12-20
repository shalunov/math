module
public import SKClonePhysicalBridgeGridMass
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators

namespace SK

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For an actually jointly Gaussian endpoint and weighted path score,
the residual after subtracting its exact regression coefficient is
independent of that endpoint. This is just a two-variable computation:
there is no need to construct a regular conditional law of the full
trajectory in order to control its weighted density. -/
theorem clone_bridge_gaussian_residual_independent {Z S : Ω→ℝ} {a : ℝ}
    (h : HasGaussianLaw (fun ω=>(Z ω,S ω)) μ)
    (ha : cov[Z,S;μ]=a*Var[Z;μ]) :
    Z ⟂ᵢ[μ] (fun ω=>S ω-a*Z ω) := by
  let L : (ℝ×ℝ)→L[ℝ](ℝ×ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ)-a • (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have h' : HasGaussianLaw (fun ω=>(Z ω,S ω-a*Z ω)) μ := by
    exact h.map_fun L
  have hZ : HasGaussianLaw Z μ := h.map_fun (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hS : HasGaussianLaw S μ := h.map_fun (ContinuousLinearMap.snd ℝ ℝ ℝ)
  apply h'.indepFun_of_covariance_eq_zero
  rw [covariance_fun_sub_right hZ.memLp_two hS.memLp_two (hZ.memLp_two.const_mul a),
    covariance_const_mul_right,covariance_self hZ.aemeasurable,ha,sub_self]

set_option maxHeartbeats 1800000 in
/-- A finite Gaussian path weight that is dominated by one absolute
linear score has an exponentially decreasing endpoint envelope.
Only the actual independent Gaussian regression residual is needed;
the whole conditional trajectory need not be separately disintegrated. -/
theorem clone_weighted_bridge_gaussian_envelope {Z R : Ω→ℝ} {W : Ω→ℝ≥0∞}
    (hZ : Measurable Z) (hR : Measurable R) (_hW : Measurable W)
    (hInd : Z ⟂ᵢ[μ] R) {a C : ℝ} (ha : 0≤a) (hC : 0≤C)
    (hWb : ∀ ω,W ω≤ENNReal.ofReal (C*Real.exp (-|R ω+a*Z ω|))) :
    (μ.withDensity W).map Z ≤
      (μ.map Z).withDensity (fun z=>ENNReal.ofReal (C*Real.exp (-a*|z|)) *
        (∫⁻ r,ENNReal.ofReal (Real.exp |r|) ∂μ.map R)) := by
  rw [Measure.le_iff]
  intro U hU
  let f := fun z : ℝ=>ENNReal.ofReal (C*Real.exp (-a*|z|))
  let g := fun r : ℝ=>ENNReal.ofReal (Real.exp |r|)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hm : μ.map (fun ω=>(Z ω,R ω)) = (μ.map Z).prod (μ.map R) :=
    hInd.map_prod_eq_prod_map_map hZ.aemeasurable hR.aemeasurable
  rw [Measure.map_apply hZ hU,withDensity_apply _ (hZ hU),withDensity_apply _ hU]
  calc
    _ ≤ ∫⁻ ω in Z ⁻¹' U,f (Z ω)*g (R ω) ∂μ := by
      apply lintegral_mono
      intro ω
      refine (hWb ω).trans ?_
      have hh : a*|Z ω|≤|R ω+a*Z ω|+|R ω| := by
        have h₁ := abs_add_le (R ω+a*Z ω) (-R ω)
        have he : R ω+a*Z ω+(-R ω)=a*Z ω := by ring
        rw [he,abs_neg,abs_mul,abs_of_nonneg ha] at h₁
        exact h₁
      change _ ≤ ENNReal.ofReal (C*Real.exp (-a*|Z ω|))*ENNReal.ofReal (Real.exp |R ω|)
      rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_pos _).le),mul_assoc,← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hh])) hC
    _ = ∫⁻ ω,U.indicator f (Z ω)*g (R ω) ∂μ := by
      rw [← lintegral_indicator (hZ hU)]
      apply lintegral_congr
      intro ω
      by_cases he : Z ω∈U <;> simp [he]
    _ = ∫⁻ p : ℝ×ℝ,U.indicator f p.1*g p.2 ∂(μ.map (fun ω=>(Z ω,R ω))) :=
      (lintegral_map ((hf.indicator hU).comp measurable_fst |>.mul (hg.comp measurable_snd))
        (hZ.prodMk hR)).symm
    _ = (∫⁻ z,U.indicator f z ∂μ.map Z)*(∫⁻ r,g r ∂μ.map R) := by
      rw [hm,lintegral_prod_mul (hf.indicator hU).aemeasurable hg.aemeasurable]
    _ = _ := by
      rw [lintegral_indicator hU,← lintegral_mul_const _ hf]

end SK
end
end
#print axioms SK.clone_bridge_gaussian_residual_independent
#print axioms SK.clone_weighted_bridge_gaussian_envelope
