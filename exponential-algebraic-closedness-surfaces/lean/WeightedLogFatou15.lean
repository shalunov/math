module
public import WeightedLogSlope15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff ENNReal
namespace EAC.ResultI.Weighted15
variable {X:Type*} [MeasurableSpace X]

/-- Fatou on an arbitrary measured parameter space, for a uniform L1 estimate. -/
theorem integrable_of_uniform_norm_mass (μ:Measure X) (F:ℕ→X→ℝ) (f:X→ℝ)
    (mi:∀m,Integrable (F m) μ) (lim:∀ᵐ x ∂μ,Tendsto (fun m=>F m x) atTop (𝓝 (f x)))
    (C:ℝ) (bd:∀m,(∫x,‖F m x‖ ∂μ)≤C):Integrable f μ:=by
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun m=>(mi m).aestronglyMeasurable) lim,?_⟩
  have z:∫⁻x,‖f x‖ₑ ∂μ≤liminf (fun m=>∫⁻x,‖F m x‖ₑ ∂μ) atTop:=by
    calc _=∫⁻x,liminf (fun m=>‖F m x‖ₑ) atTop ∂μ:=lintegral_congr_ae (lim.mono fun x hx=>hx.enorm.liminf_eq.symm)
         _≤_:=lintegral_liminf_le' (fun m=>(mi m).aestronglyMeasurable.aemeasurable.enorm)
  apply lt_of_le_of_lt z
  apply lt_of_le_of_lt (b:=ENNReal.ofReal C) _ ENNReal.ofReal_lt_top
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently;apply Eventually.of_forall
  intro m;rw [←ofReal_integral_norm_eq_lintegral_enorm (mi m)];exact ENNReal.ofReal_le_ofReal (bd m)

/-- Choose the width of the wall mollifier after choosing the denominator
regularization. Neither a uniform convergence rate nor no wall mass is needed. -/
theorem inverse_square_of_log_estimate (μ:Measure X) (T ρ E:X→ℝ) (ep:∀ᵐ x ∂μ,0≤E x)
    (mi:∀q δ,0<q→0<δ→Integrable (fun x=>(logSlope q δ (T x))^2*((ρ x)^2*E x)) μ)
    (K:ℕ→ℝ) (kl:Tendsto K atTop (𝓝 0)) (C A:ℝ) (ap:0≤A)
    (bound:∀m δ,0<δ→(∫x,(logSlope (Fan.width m) δ (T x))^2*((ρ x)^2*E x) ∂μ)≤A*(K m/δ)+C):
    Integrable (fun x=>((ρ x)^2*E x)/(T x)^2) μ:=by
  have chooseWidth (j:ℕ):∃m:ℕ,Fan.width m<Fan.width j ∧ K m<Fan.width j:=
    ((Fan.width_lim.eventually (gt_mem_nhds (Fan.width_pos j))).and (kl.eventually (gt_mem_nhds (Fan.width_pos j)))).exists
  choose k hq hk using chooseWidth
  let q:=fun j=>Fan.width (k j)
  have ql:Tendsto q atTop (𝓝 0):=tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _:ℕ=>(0:ℝ)) tendsto_const_nhds Fan.width_lim (fun j=>(Fan.width_pos _).le) (fun j=>(hq j).le)
  let F:=fun (m:ℕ) (x:X)=>(logSlope (q m) (Fan.width m) (T x))^2*((ρ x)^2*E x)
  refine integrable_of_uniform_norm_mass μ F _ (fun m=>mi _ _ (Fan.width_pos _) (Fan.width_pos _)) ?_ (A+C) ?_
  · apply ae_of_all;intro x
    simpa only [F,one_div,div_eq_inv_mul,mul_one] using (logSlope_sq_limit q Fan.width (fun m=>Fan.width_pos _) Fan.width_pos ql Fan.width_lim (T x)).mul_const ((ρ x)^2*E x)
  · intro m
    have e:∀ᵐ x ∂μ,‖F m x‖=F m x:=ep.mono fun x hx=>Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hx))
    rw [integral_congr_ae e]
    apply (bound (k m) _ (Fan.width_pos m)).trans
    linarith [mul_le_of_le_one_right ap ((div_le_one (Fan.width_pos _)).mpr (hk m).le)]

end EAC.ResultI.Weighted15
end
