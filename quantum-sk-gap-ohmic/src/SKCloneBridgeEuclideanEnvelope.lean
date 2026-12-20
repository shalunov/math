module
public import SKClonePhysicalBridgeGaussianEnvelope
public import SKGaussLaplaceSlope
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators RealInnerProductSpace
namespace SK

theorem clone_gaussian_real_abs_lintegral_cap (m : ℝ) (v : ℝ≥0) :
    (∫⁻ z,ENNReal.ofReal (Real.exp |z|) ∂gaussianReal m v)≤
    ENNReal.ofReal (2*Real.exp (|m|+v/2)) := by
  have h : Integrable (fun z=>Real.exp |z|) (gaussianReal m v) := by
    simpa only [zero_add,one_mul] using
      ScalarCascade.exp_abs_const_integrable 0 1 zero_le_one m v
  have hp : Integrable (fun z=>Real.exp z) (gaussianReal m v) := by
    simpa only [one_mul] using integrable_exp_mul_gaussianReal (μ:=m) (v:=v) 1
  have hn : Integrable (fun z=>Real.exp (-z)) (gaussianReal m v) := by
    simpa only [neg_one_mul] using integrable_exp_mul_gaussianReal (μ:=m) (v:=v) (-1)
  rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _=>(Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have hp' : (∫ z,Real.exp z ∂gaussianReal m v)=Real.exp (m+v/2) := by
    simpa only [mgf,id_eq,one_mul,one_pow,mul_one] using
      congrFun (mgf_fun_id_gaussianReal (μ:=m) (v:=v)) 1
  have hn' : (∫ z,Real.exp (-z) ∂gaussianReal m v)=Real.exp (-m+v/2) := by
    have e := congrFun (mgf_fun_id_gaussianReal (μ:=m) (v:=v)) (-1)
    simpa [mgf] using e
  calc
    _ ≤ ∫ z,Real.exp z+Real.exp (-z) ∂gaussianReal m v := integral_mono h (hp.add hn) fun z=>by
      by_cases hz : 0≤z
      · rw [abs_of_nonneg hz]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_neg (lt_of_not_ge hz)]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ = Real.exp (m+v/2)+Real.exp (-m+v/2) := by rw [integral_add hp hn,hp',hn']
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (Real.exp_le_exp.mpr (add_le_add (le_abs_self _) le_rfl))
        (Real.exp_le_exp.mpr (add_le_add (neg_le_abs _) le_rfl))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem clone_std_gaussian_cov_linear (u v : E) :
    cov[fun p=>(inner ℝ (u) (p)),fun p=>(inner ℝ (v) (p));stdGaussian E]=(inner ℝ (u) (v)) := by
  have hL : MemLp (id : E→E) 2 (stdGaussian E) :=
    IsGaussian.memLp_id (stdGaussian E) 2 (by simp)
  rw [← covarianceBilin_apply_eq_cov hL,covarianceBilin_stdGaussian,innerSL_apply_apply]

theorem clone_std_gaussian_linear_law (c : E) :
    (stdGaussian E).map (fun p=>(inner ℝ (c) (p)))=gaussianReal 0 (Real.toNNReal (‖c‖^2)) := by
  let L : E→L[ℝ]ℝ := innerSL ℝ c
  have h : HasGaussianLaw (fun p=>(inner ℝ (c) (p))) (stdGaussian E) :=
    (IsGaussian.hasGaussianLaw_id (μ:=stdGaussian E)).map_fun L
  have hm : (∫ p,(inner ℝ (c) (p)) ∂stdGaussian E)=0 := integral_strongDual_stdGaussian L
  have hv : Var[fun p=>(inner ℝ (c) (p));stdGaussian E]=‖c‖^2 := by
    rw [← covariance_self h.aemeasurable,clone_std_gaussian_cov_linear,real_inner_self_eq_norm_sq]
  rw [h.map_eq_gaussianReal,hm,hv]

set_option maxHeartbeats 1800000 in
/-- Actual standard-Gaussian weighted affine endpoint. Both the
Gaussian variance and coefficient of exponential decay are kept
literal; the remaining residual moment is bounded by its exact
normal variance and affine offset. -/
theorem clone_std_gaussian_weighted_endpoint_envelope
    (v c : E) (a u d C : ℝ) (ha : 0≤a) (hC : 0≤C) (hcov : (inner ℝ (v) (c))=a*‖v‖^2)
    (W : E→ℝ≥0∞) (hW : Measurable W)
    (hWb : ∀ p,W p≤ENNReal.ofReal (C*Real.exp (-|d+(inner ℝ (c) (p))|))) :
    ((stdGaussian E).withDensity W).map (fun p=>u+(inner ℝ (v) (p))) ≤
      (gaussianReal u (Real.toNNReal (‖v‖^2))).withDensity
        (fun z=>ENNReal.ofReal (C*Real.exp (-a*|z|))*
          ENNReal.ofReal (2*Real.exp (|d-a*u|+‖c-a • v‖^2/2))) := by
  let μ := stdGaussian E
  let Z := fun p=>u+(inner ℝ (v) (p))
  let R := fun p=>d-a*u+(inner ℝ (c-a • v) (p))
  have hZ : Measurable Z := by unfold Z; fun_prop
  have hR : Measurable R := by unfold R; fun_prop
  let L : E→L[ℝ](ℝ×ℝ) := (innerSL ℝ v).prod (innerSL ℝ c)
  have hG : HasGaussianLaw (fun p=>((inner ℝ (v) (p)),(inner ℝ (c) (p)))) μ :=
    (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun L
  have hCv : cov[fun p=>(inner ℝ (v) (p)),fun p=>(inner ℝ (c) (p));μ]=a*Var[fun p=>(inner ℝ (v) (p));μ] := by
    have hV : HasGaussianLaw (fun p=>(inner ℝ (v) (p))) μ :=
      (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun (innerSL ℝ v)
    rw [← covariance_self hV.aemeasurable,clone_std_gaussian_cov_linear,
      clone_std_gaussian_cov_linear,real_inner_self_eq_norm_sq,hcov]
  have hi := clone_bridge_gaussian_residual_independent hG hCv
  have hI : Z ⟂ᵢ[μ] R := by
    have k := hi.comp (measurable_const_add u) (measurable_const_add (d-a*u))
    convert k using 1
    · rfl
    · funext p
      simp [R,inner_sub_left,real_inner_smul_left]
  have hZlaw : μ.map Z=gaussianReal u (Real.toNNReal (‖v‖^2)) := by
    change μ.map ((u+·) ∘ (fun p=>(inner ℝ (v) (p))))=_
    rw [← Measure.map_map (by fun_prop) (by fun_prop),clone_std_gaussian_linear_law,
      gaussianReal_map_const_add,zero_add]
  have hRlaw : μ.map R=gaussianReal (d-a*u) (Real.toNNReal (‖c-a • v‖^2)) := by
    change μ.map (((d-a*u)+·) ∘ (fun p=>(inner ℝ (c-a • v) (p))))=_
    rw [← Measure.map_map (by fun_prop) (by fun_prop),clone_std_gaussian_linear_law,
      gaussianReal_map_const_add,zero_add]
  have hWB (p : E) : W p≤ENNReal.ofReal (C*Real.exp (-|R p+a*Z p|)) := by
    have e : R p+a*Z p=d+(inner ℝ (c) (p)) := by
      simp only [R,Z,inner_sub_left,real_inner_smul_left]
      ring
    rw [e]
    exact hWb p
  change (μ.withDensity W).map Z≤_
  refine (clone_weighted_bridge_gaussian_envelope hZ hR hW hI ha hC hWB).trans ?_
  rw [hZlaw,hRlaw]
  apply withDensity_mono
  apply ae_of_all
  intro z
  apply mul_le_mul_of_nonneg_left _ bot_le
  have h := clone_gaussian_real_abs_lintegral_cap (d-a*u) (Real.toNNReal (‖c-a • v‖^2))
  rw [Real.coe_toNNReal (‖c-a • v‖^2) (sq_nonneg (‖c-a • v‖))] at h
  exact h

end SK
end
end
#print axioms SK.clone_gaussian_real_abs_lintegral_cap
#print axioms SK.clone_std_gaussian_cov_linear
#print axioms SK.clone_std_gaussian_linear_law
#print axioms SK.clone_std_gaussian_weighted_endpoint_envelope
