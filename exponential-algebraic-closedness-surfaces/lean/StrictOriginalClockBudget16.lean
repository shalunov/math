module
public import StrictPriorClockRadii16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Real
open scoped Classical
namespace EACJensen16.Raw16
theorem clock_budget {a b:ℕ}(ap:0<a)(ab:a<b){c r u:ℝ}(cp:0≤c)(rp:0<r)(up:0<u)(J:ℕ)(requested D₀:ℝ)(ε:ℝ)(ep:0<ε):
    ∃B>max requested 0,∀ᶠX:ℝ in atTop,let K:=exp (B*X^a);let D:=X^b;let E:=exp (c*X^a);let S:=4*K^3;let T:=2*S^2
      2≤K ∧ K⁻¹≤r/2 ∧ D₀≤D ∧ E≤K ∧ E/r≤K ∧ 2*E/r^2≤K ∧
      exp (-(min 1 u)*D)≤priorDiscRadius S J ∧ S≤exp D ∧ exp (-D)≤1/(2*S^(J+1)) ∧ 2*T*exp (-u*D)≤ε/D:=by
  let M:=3+2/r+2/r^2
  have mp:2≤M:=by dsimp [M];linarith [show 0≤2/r by positivity,show 0≤2/r^2 by positivity]
  have pm:0<M:=by linarith
  have logm:0≤log M:=log_nonneg (by linarith)
  let B:=max requested 0+c+log M+1
  have pb:0<B:=by dsimp [B];linarith [le_max_right requested 0]
  let H:=log 4+3*B
  let H₂:=log 2+2*H
  have l4:0≤log 4:=log_nonneg (by norm_num)
  have l2:0≤log 2:=log_nonneg (by norm_num)
  refine ⟨B,by dsimp [B];linarith,?_⟩
  filter_upwards [clock_disc_cost ab H (min 1 u) (lt_min zero_lt_one up) J,charge_pitch ap ab H₂ u ε up ep,eventually_ge_atTop (max D₀ 1)] with X hc hp xx
  dsimp only at hc hp ⊢
  have xp:1≤X:=(le_max_right D₀ 1).trans xx
  have xa:1≤X^a:=one_le_pow₀ xp
  have boost:M*exp (c*X^a)≤exp (B*X^a):=by
    rw [←exp_log pm,←exp_add];apply exp_le_exp.mpr
    dsimp [B];nlinarith [mul_le_mul_of_nonneg_right (le_max_right requested 0) (zero_le_one.trans xa),mul_le_mul_of_nonneg_left xa logm]
  have ee:1≤exp (c*X^a):=one_le_exp (mul_nonneg cp (zero_le_one.trans xa))
  have mk:M≤exp (B*X^a):=(by nlinarith [mul_le_mul_of_nonneg_left ee pm.le] : M≤M*exp (c*X^a)).trans boost
  have sdom:4*exp (B*X^a)^3≤exp (H*X^a):=by
    rw [←exp_log (by norm_num :(0:ℝ)<4),←exp_nat_mul,←exp_add];apply exp_le_exp.mpr;dsimp [H];push_cast;nlinarith [mul_le_mul_of_nonneg_left xa l4]
  have tdom:2*(4*exp (B*X^a)^3)^2≤exp (H₂*X^a):=by
    calc _≤2*exp (H*X^a)^2:=by gcongr
         _≤_:=by rw [←exp_log (by norm_num :(0:ℝ)<2),←exp_nat_mul,←exp_add];apply exp_le_exp.mpr;dsimp [H₂];push_cast;nlinarith [mul_le_mul_of_nonneg_left xa l2]
  have margin:2/r≤M:=by dsimp [M];linarith [show 0≤2/r^2 by positivity]
  refine ⟨mp.trans mk,?_,?_,?_,?_,?_,?_,sdom.trans hc.2.1,?_,?_⟩
  · rw [inv_le_comm₀ (exp_pos _) (by positivity)];simpa [div_eq_mul_inv,mul_inv_rev] using margin.trans mk
  · have dom:X≤X^b:=by simpa only [pow_one] using pow_le_pow_right₀ xp (show 1≤b by omega)
    exact ((le_max_left D₀ 1).trans xx).trans dom
  · exact (le_mul_of_one_le_left (exp_nonneg _) (by linarith:M≥1)).trans boost
  · apply le_trans _ boost;rw [div_eq_mul_inv,mul_comm];gcongr;linarith [show 0≤r⁻¹ by positivity,show 2/r=2*r⁻¹ by ring]
  · apply le_trans _ boost;rw [mul_div_right_comm];gcongr;dsimp [M];linarith [show 0≤2/r by positivity]
  · apply hc.1.trans;dsimp [priorDiscRadius];gcongr
  · apply hc.2.2.trans;gcongr
  · apply le_trans _ hp.2;gcongr
end EACJensen16.Raw16
end
