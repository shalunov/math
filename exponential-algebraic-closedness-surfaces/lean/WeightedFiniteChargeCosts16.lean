module
public import WeightedPhysicalEnvelopes16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}{x y:Fin k→R}
def GoodAt (B:DifferentialLeaf R)(P:LaurentRing (T B.L) b)(p:OldArc x y)(s:ℂ)(D:ℝ):Prop:=
  ∀a∈P.coeff.support,let v:=displayTime B (P.coeff a); ‖p.poly v.num s‖≤exp D ∧ exp (-D)≤‖p.poly v.den s‖
theorem form_cost (B:DifferentialLeaf R)(z:Fin b→R)(P:LaurentRing (T B.L) b)(H:ℝ)(hp:0≤H):
    ∃C>0,∀ᶠD:ℝ in atTop,∀(p:OldArc x y)(s:ℂ),GoodAt B P p s D→
      (∀i,‖p.η s (z i)‖≤H*D)→‖valF B z P p s‖≤exp (C*D):=by
  let a:=2+spanMax P*H
  have pa:0≤a:=by dsimp [a,spanMax];positivity
  refine ⟨a+1,by positivity,?_⟩
  filter_upwards [EACJensen16.eventual_absorb P.coeff.support.card a (a+1) (by linarith),eventually_gt_atTop (0:ℝ)] with D ab hd
  intro p s good bg
  have est:=cost_bound B z P p s (H*D) (exp D) (mul_nonneg hp hd.le) (exp_pos _) bg (by simpa only [GoodAt,←exp_neg] using good)
  refine est.trans (le_of_eq_of_le ?_ ab.le)
  rw [show a*D=2*D+spanMax P*(H*D) by dsimp [a];ring,exp_add,show 2*D=D+D by ring,exp_add];ring
theorem multiplier_cost (B:DifferentialLeaf R)(z:Fin b→R)(off:Row b)(v:T B.L)(m:ℕ)(H:ℝ)(hp:0≤H):
    ∃C>0,∀ᶠD:ℝ in atTop,∀(p:OldArc x y)(s:ℂ),let w:=displayTime B v
    ‖p.poly w.num s‖≤exp D→exp (-D)≤‖p.poly w.den s‖→(∀i,‖p.η s (z i)‖≤H*D)→
    ‖Complex.exp (p.η s (weightArg z off))*p.scalar w s^m‖≤exp (C*D):=by
  let a:= (∑i,‖(off i:ℂ)‖)*H+2*m+1
  refine ⟨a,by dsimp [a];positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with D hd
  intro p s w num den bg
  have b0:=scalar_bound w p s _ (exp_pos D) num (by simpa only [←exp_neg] using den)
  have sz:((p.η s (weightArg z off)).re)≤(∑i,‖(off i:ℂ)‖)*(H*D):=(Complex.re_le_norm _).trans (weight_norm p z _ _ _ bg)
  rw [norm_mul,Complex.norm_exp,norm_pow]
  calc _≤exp ((∑i,‖(off i:ℂ)‖)*(H*D))*(exp D^2)^m:=mul_le_mul (exp_le_exp.mpr sz) (pow_le_pow_left₀ (norm_nonneg _) b0 m) (by positivity) (exp_pos _).le
       _≤_:=by rw [←exp_nat_mul,←exp_nat_mul,←exp_add];push_cast;apply exp_le_exp.mpr;dsimp [a];nlinarith
theorem derivatives_cost (K:ℝ)(N:ℕ):
    ∃C>0,∀ᶠD:ℝ in atTop,∀(f:ℂ→ℂ)(r:ℝ),exp (-D)≤r→AnalyticOnNhd ℂ f (closedBall 0 (2*r))→
      (∀s∈closedBall (0:ℂ) (2*r),‖f s‖≤exp (K*D))→
      ∀j:Fin (N+1),∀s∈closedBall (0:ℂ) r,‖iteratedDeriv j.val f s‖≤exp (C*D):=by
  let C:=|K|+N+1
  have pos:0<C:=by dsimp [C];positivity
  have gap:K+N<C:=by dsimp [C];linarith [le_abs_self K]
  refine ⟨C,pos,?_⟩
  filter_upwards [EACJensen16.eventual_absorb N.factorial (K+N) C gap,eventually_gt_atTop (0:ℝ)] with D ab hd
  intro f r rp an bd j s hs
  have rp':0<r:=(exp_pos _).trans_le rp
  have ri:r⁻¹≤exp D:=by rw [←inv_inv (exp D),inv_le_inv₀ rp' (by positivity)];simpa only [←exp_neg] using rp
  have jp:(j.val:ℝ)≤N:=by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have de:=translated_cauchy rp' an bd j.val s hs
  rw [div_eq_mul_inv,←inv_pow] at de
  refine de.trans (le_trans ?_ ab.le)
  rw [add_mul,exp_add]
  rw [←mul_assoc]
  have fac:(j.val.factorial:ℝ)≤N.factorial:=by exact_mod_cast Nat.factorial_le (Nat.le_of_lt_succ j.isLt)
  apply mul_le_mul (mul_le_mul_of_nonneg_right fac (exp_pos _).le) _ (by positivity) (by positivity)
  calc r⁻¹^j.val≤exp D^j.val:=pow_le_pow_left₀ (inv_nonneg.mpr rp'.le) ri j.val
       _≤_:=by rw [←exp_nat_mul];gcongr
end EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
end
