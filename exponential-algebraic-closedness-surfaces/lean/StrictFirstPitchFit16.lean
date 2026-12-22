module
public import StrictFirstTimeSeparation16
public import StrictFirstPencilPitch16
public import WeightedFixedCollar16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Leaf16.First StrictCone Freeze15 Divisor16
theorem pencil_dist (c u x s:ℂ):dist (pencilLift c u x) (pencilLift c u (x+s))≤(1+‖c‖)*‖s‖:=by
  change max (dist (u-c*x) (u-c*(x+s))) (dist x (x+s))≤_
  rw [dist_eq_norm_sub,dist_eq_norm_sub,show u-c*x-(u-c*(x+s))=c*s by ring,show x-(x+s)=-s by ring,norm_mul,norm_neg,add_mul,one_mul]
  apply max_le <;> linarith [norm_nonneg s,mul_nonneg (norm_nonneg c) (norm_nonneg s)]
theorem clock_fits {a b:ℕ}(ap:0<a)(A γ:ℝ)(pa:0<A)(pg:0<γ):
    ∀ᶠt:ℂ in 𝓝[≠] 0,∀e≥A,exp (-e*lineScale a t)≤γ*‖t‖^b:=by
  let K:=|log γ|+b+1
  obtain ⟨_,_,later⟩:=time_separation ap (K/A)
  filter_upwards [later] with t fit e ee
  have ts:0<‖t‖:=norm_pos_iff.mpr fit.1
  have d:0≤log ‖t‖⁻¹:=log_nonneg ((one_le_inv₀ ts).mpr fit.2.1)
  have sp:0≤lineScale a t:=inv_nonneg.mpr (pow_nonneg ts.le _)
  have lim:(K/A*depth t)*A≤lineScale a t*A:=mul_le_mul_of_nonneg_right fit.2.2 pa.le
  rw [show K/A*depth t*A=K*depth t by field_simp] at lim
  have rhs:γ*‖t‖^b=exp (log γ-(b:ℝ)*log ‖t‖⁻¹):=by rw [Real.log_inv,mul_neg,sub_neg_eq_add,exp_add,exp_nat_mul,exp_log pg,exp_log ts]
  rw [rhs];apply exp_le_exp.mpr
  have ea:=mul_le_mul_of_nonneg_right ee sp
  have bd:0≤|log γ| * log ‖t‖⁻¹:=mul_nonneg (abs_nonneg _) d
  have kg:-(|log γ|)≤log γ:=neg_abs_le _
  dsimp only [depth,K] at lim;nlinarith [show 0≤(b:ℝ) by positivity]
end EAC.ResultI.Weighted15.Block16
end
