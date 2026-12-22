module
public import ECCountPriorProduct16
public import StrictOriginalClockBudget16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Real
namespace EAC.ResultI.Weighted15.Block16
theorem depth_lower {c a g z : ℝ} (low:exp (-(g*a)) ≤ z*exp (c*a)):
    exp (-((g+c)*a))≤z:=by
  apply (mul_le_mul_iff_left₀ (exp_pos (c*a))).mp
  rw [←exp_add];convert low using 2 <;>ring
theorem minor_lower {c a g z : ℝ} (low:exp (-(g*a)) ≤ exp (c*a)^2*z):
    exp (-((g+2*c)*a))≤z:=by
  apply (depth_lower (c:=2*c))
  rw [mul_comm z,show (2*c)*a=2*(c*a) by ring,show (2:ℝ)*(c*a)=c*a+c*a by ring,exp_add,←sq];exact low
theorem depth_to_budget {B a γ y:ℝ} (h:γ≤B)(na:0≤a)(lo:exp (-(γ*a))≤y):(exp (B*a))⁻¹≤y:=by
  rw [←exp_neg];exact (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h na))).trans lo
end EAC.ResultI.Weighted15.Block16
end
