module
public import WeightedLogFatou15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15
variable {X:Type*} [MeasurableSpace X]

/-- Scalar Caccioppoli estimate after testing the closed time row. A compactly
localized nonnegative diagonal with zero curvature has finite inverse-square
mass. Width and denominator regularization tend to zero independently. -/
theorem log_energy_integrable (μ:Measure X) (T W:X→ℝ) (wp:∀ᵐ x ∂μ,0≤W x)
    (mi:∀h:ℝ→ℝ,Continuous h→Integrable (fun x=>h (T x)*W x) μ)
    (zero:Tendsto (fun m=>∫x,thinKernel absKernel (Fan.width m) (T x)*W x ∂μ) atTop (𝓝 0))
    (C:ℝ) (absorption:∀g:ℝ→ℝ,ContDiff ℝ ∞ g→
      |∫x,deriv g (T x)*W x ∂μ|≤(1/2)*(∫x,(g (T x))^2*W x ∂μ)+C):
    Integrable (fun x=>W x/(T x)^2) μ:=by
  have main:=inverse_square_of_log_estimate μ T (fun _=>1) W wp (fun q δ qp dp=>by
    simpa only [one_pow,one_mul,Pi.pow_apply] using mi _ ((logSlope_smooth qp dp).continuous.pow 2))
  rw [show (fun x=>(1:ℝ)^2*W x/(T x)^2)=(fun x=>W x/(T x)^2) by simp] at main
  apply main _ zero (2*C) 4 (by norm_num)
  intro m δ dp;simp only [one_pow,one_mul]
  let q:=Fan.width m;have qp:0<q:=Fan.width_pos _
  let g:=logSlope q δ;let k:=thinKernel absKernel q;let d:=fun t=>absApprox q t+δ
  have gs:ContDiff ℝ ∞ g:=logSlope_smooth qp dp
  have kc:Continuous k:=continuous_const.mul (absKernel_smooth.continuous.comp (continuous_id.div_const _))
  have dp' (x):0<d x:=add_pos_of_nonneg_of_pos (absApprox_nonneg qp x) dp
  have kc':Continuous (fun y=>2*k y/d y):=(continuous_const.mul kc).div ((absApprox_smooth _).continuous.add continuous_const) (fun x=>(dp' x).ne')
  let K:=∫x,k (T x)*W x ∂μ;let A:=∫x,(g (T x))^2*W x ∂μ;let H:=∫x,(2*k (T x)/d (T x))*W x ∂μ
  have eq:(∫x,deriv g (T x)*W x ∂μ)=H-A:=by
    dsimp only [H,A];rw [←integral_sub (mi _ kc') (mi (fun t=>g t^2) (gs.continuous.pow 2))]
    apply integral_congr_ae;apply ae_of_all;intro x
    dsimp only [g,k,d];rw [logSlope_deriv qp dp];ring
  have b:H≤(2/δ)*K:=by
    rw [←integral_const_mul]
    apply integral_mono_ae (mi _ kc') ((mi _ kc).const_mul _)
    filter_upwards [wp] with x hx
    rw [←mul_assoc];gcongr
    have p:0≤k (T x):=mul_nonneg (inv_nonneg.mpr qp.le) (absKernel_nonneg _)
    dsimp only [d] at *
    rw [div_mul_eq_mul_div];apply div_le_div_of_nonneg_left (mul_nonneg (by norm_num) p) dp
    linarith [absApprox_nonneg qp (T x)]
  have z:=absorption g gs;rw [eq] at z
  change |H-A|≤1/2*A+C at z
  change A≤4*(K/δ)+2*C;rw [div_mul_eq_mul_div,mul_div_assoc] at b
  linarith [neg_le_abs (H-A)]
end EAC.ResultI.Weighted15
end
