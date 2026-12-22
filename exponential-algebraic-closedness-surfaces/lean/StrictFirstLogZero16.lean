module
public import StrictFirstTimeSeparation16
public import ECCountDeficitZero16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Real
open scoped Classical NNReal ENNReal
namespace EAC.ResultI.Weighted15.Leaf16.First
theorem first_log_zero {a:ℕ}(ap:0<a)(J:ℕ)(ε:ℝ)(ep:0<ε):∃δ>0,∀C:ℝ,∀ᶠt:ℂ in 𝓝[≠]0,∀(f:ℂ→ℂ)(r:ℝ≥0),
      exp (-(C*depth t))≤(r:ℝ)→AnalyticOnNhd ℂ f (closedBall 0 r)→‖f 0‖≤exp (-(ε*lineScale a t))→
      (∀x∈sphere (0:ℂ) r,‖f x‖≤exp (C*depth t))→(∃i:Fin (J+1),exp (-(C*depth t))≤‖iteratedDeriv i.val f 0/(i.val.factorial:ℂ)‖)→
      ∃z∈closedBall (0:ℂ) (exp (-(δ*lineScale a t))),f z=0 ∧analyticOrderAt f z≠⊤:=by
  obtain ⟨A,pa,q,pp,charge⟩:=EACJensen16.scalar_charge J
  let δ:=ε/q;have dp:0<δ:=div_pos ep pp;refine ⟨δ,dp,?_⟩;intro C
  obtain ⟨_,td,rate⟩:=time_separation ap (C/δ)
  have big:=td.const_mul_atTop dp
  filter_upwards [rate,big.eventually charge] with t rate charge
  intro f r rad an sm bd hi
  let D:=δ*lineScale a t
  have pos:0≤D:=mul_nonneg dp.le (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
  have small:=mul_le_mul_of_nonneg_right rate.2.2 dp.le
  rw [show C/δ*depth t*δ=C*depth t by field_simp,mul_comm (lineScale a t) δ] at small
  have ed:exp (-D)≤exp (-(C*depth t)):=exp_le_exp.mpr (neg_le_neg small)
  have qr:q*D=ε*lineScale a t:=by dsimp [D,δ];field_simp
  obtain ⟨j,ji,pd⟩:=charge f r (ed.trans rad) an (by change ‖f 0‖≤exp (-q*D);simpa only [neg_mul,qr] using sm)
    (fun z hz=>(bd z hz).trans (exp_le_exp.mpr small)) (hi.imp fun i h=>ed.trans h)
  have jr:exp (-j*D)≤exp (-D):=exp_le_exp.mpr (by nlinarith [mul_nonneg (show 0≤j-1 by linarith [ji.1]) pos])
  obtain ⟨z,hz,fz,isol⟩:=EACJensen16.charge_root (an.mono (closedBall_subset_closedBall (jr.trans (ed.trans rad)))) pd
  exact ⟨z,closedBall_subset_closedBall jr hz,fz,isol⟩
end EAC.ResultI.Weighted15.Leaf16.First
end

