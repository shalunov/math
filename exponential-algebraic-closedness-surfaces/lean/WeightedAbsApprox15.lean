module
public import WeightedAbsMollifier15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff Interval
namespace EAC.ResultI.Weighted15

theorem absBase_size (y:ℝ):|absBase y|≤|y|:=by
  simpa [absBase,Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=y) (C:=1) (fun x _=>show ‖wallSlope x‖≤1 from wallSlope_bound x)

theorem absBase_error (y:ℝ):abs (absBase y-|y|)≤2:=by
  have hb (v:ℝ) (hv:|v|≤1):abs (absBase v-|v|)≤2:=by
    have h:=abs_sub (absBase v) |v|;rw [abs_abs] at h;linarith [absBase_size v]
  rcases lt_or_ge y (-1) with lo|lo
  · have add:=intervalIntegral.integral_add_adjacent_intervals (wallSlope_smooth.continuous.intervalIntegrable (μ:=volume) 0 (-1)) (wallSlope_smooth.continuous.intervalIntegrable (μ:=volume) (-1) y)
    have eq:(∫s in (-1:ℝ)..y,wallSlope s)=∫s in (-1:ℝ)..y,(-1:ℝ):=intervalIntegral.integral_congr (fun x hx=>wallSlope_lo ((uIcc_of_ge lo.le ▸ hx).2))
    rw [eq,intervalIntegral.integral_const] at add
    change absBase (-1)+(y- -1)* -1=absBase y at add
    rw [←add,abs_of_neg (by linarith:y<0)]
    convert hb (-1) (by norm_num) using 1 <;>congr 1 <;>norm_num <;>ring
  rcases le_or_gt y 1 with hi|hi
  · exact hb y (abs_le.mpr ⟨lo,hi⟩)
  · have add:=intervalIntegral.integral_add_adjacent_intervals (wallSlope_smooth.continuous.intervalIntegrable (μ:=volume) 0 1) (wallSlope_smooth.continuous.intervalIntegrable (μ:=volume) 1 y)
    have eq:(∫s in (1:ℝ)..y,wallSlope s)=∫s in (1:ℝ)..y,(1:ℝ):=intervalIntegral.integral_congr (fun x hx=>wallSlope_hi ((uIcc_of_le hi.le ▸ hx).1))
    rw [eq,intervalIntegral.integral_const] at add
    change absBase 1+(y-1)*1=absBase y at add
    rw [←add,abs_of_pos (by linarith:0<y)]
    convert hb 1 (by norm_num) using 1 <;>congr 1 <;>norm_num <;>ring

def absApprox (q y:ℝ):ℝ:=q*absBase (y/q)
theorem absApprox_error {q:ℝ} (qp:0<q) (y:ℝ):abs (absApprox q y-|y|)≤2*q:=by
  have eq:q*(absBase (y/q)-|y/q|)=absApprox q y-|y|:=by rw [mul_sub,abs_div,abs_of_pos qp];unfold absApprox;field_simp
  rw [←eq,abs_mul,abs_of_pos qp,mul_comm 2 q];gcongr;exact absBase_error (y/q)
theorem absApprox_smooth (q:ℝ):ContDiff ℝ ∞ (absApprox q):=contDiff_const.mul (absBase_smooth.comp (contDiff_id.div_const _))
theorem absApprox_grad {q:ℝ} (qp:0<q) (y:ℝ):HasDerivAt (absApprox q) (wallSlope (y/q)) y:=by
  convert (((absBase_deriv (y/q)).comp y ((hasDerivAt_id y).div_const q)).const_mul q) using 1 <;>try rfl
  field_simp
theorem absApprox_hess {q:ℝ} (qp:0<q) (y:ℝ):HasDerivAt (fun z=>wallSlope (z/q)) (2*(q⁻¹*absKernel (y/q))) y:=by
  convert (((wallSlope_smooth.differentiable (by simp) (y/q)).hasDerivAt).comp y ((hasDerivAt_id y).div_const q)) using 1 <;>try rfl
  simp [absKernel];ring
end EAC.ResultI.Weighted15
end
