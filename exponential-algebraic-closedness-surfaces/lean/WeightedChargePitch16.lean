module
public import WeightedPriorRadius16
public import WeightedOldGrowth16
@[expose] public section
noncomputable section
open Filter Metric Set Topology Real
open scoped Classical
namespace EACJensen16.Raw16
open EAC EAC.ResultI EAC.ResultI.StrictCone
theorem scale_absorb {a b:ℕ}(ab:a<b)(C J u:ℝ)(up:0<u):
    ∀ᶠX:ℝ in atTop,C*X^a+J≤u*X^b:=by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((|C|+|J|)/u)] with X xp h
  have le:X^(a+1)≤X^b:=pow_le_pow_right₀ xp ab
  have amt:|C|+|J|≤u*X:=by linarith [(div_le_iff₀ up).mp h]
  have aa:1≤X^a:=one_le_pow₀ xp
  calc C*X^a+J≤(|C|+|J|)*X^a:=by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans aa),le_abs_self J,mul_le_mul_of_nonneg_left aa (abs_nonneg J)]
       _≤(u*X)*X^a:=mul_le_mul_of_nonneg_right amt (by positivity)
       _=u*X^(a+1):=by ring
       _≤_:=mul_le_mul_of_nonneg_left le up.le
/-- Explicit polynomial pole clocks make all original good-chart radius and
ambient pitch losses negligible at the faster exponential scale. -/
theorem charge_pitch {a b:ℕ}(ap:0<a)(ab:a<b)(C u ε:ℝ)(up:0<u)(ep:0<ε):
    ∀ᶠX:ℝ in atTop,let T:=exp (C*X^a);let D:=X^b
    exp (-D)≤1/(16*T^3) ∧ 2*T*exp (-u*D)≤ε/D:=by
  have h₁:=scale_absorb ab (3*C) (log 16) 1 zero_lt_one
  have h₂:=scale_absorb ab (C+b) (log 2-log ε) u up
  filter_upwards [h₁,h₂,eventually_ge_atTop (1:ℝ)] with X h₁ h₂ xp
  dsimp only
  have x0:0<X:=zero_lt_one.trans_le xp
  have xa:X≤X^a:=by simpa only [pow_one] using pow_le_pow_right₀ xp ap
  have xlog:log X≤X^a:=(log_le_self x0.le).trans xa
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    calc exp (-(X^b))*(16*exp (C*X^a)^3)=exp (-(X^b)+log 16+3*(C*X^a)):=by
          rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<16),show (3:ℝ)*(C*X^a)=(3:ℕ)*(C*X^a) by norm_num,exp_nat_mul];ring
         _≤1:=exp_le_one_iff.mpr (by linarith)
  · apply (le_div_iff₀ (pow_pos x0 _)).mpr
    calc 2*exp (C*X^a)*exp (-u*X^b)*X^b=exp (log 2+C*X^a+-u*X^b+(b:ℝ)*log X):=by
          rw [exp_add,exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<2),exp_nat_mul,exp_log x0]
         _≤exp (log ε):=exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left xlog (Nat.cast_nonneg (α:=ℝ) b)])
         _=ε:=exp_log ep
end EACJensen16.Raw16
end
