module
public import ECCountPriorDeficitData16
@[expose] public section
noncomputable section
open Real Metric Set Filter Topology
open scoped Classical NNReal
namespace EACJensen16
theorem constant_cost (k A:ℝ)(hk:0≤k)(ha:1≤A):k≤exp (k*A):=
  (Real.add_one_le_exp k |> (le_add_of_nonneg_right zero_le_one).trans).trans
    (exp_le_exp.mpr (le_mul_of_one_le_right hk ha))
theorem shrink_cost (a b:ℕ)(ap:0<a)(K U:ℝ)(kp:0≤K)(up:0≤U):
    ∃C≥0,∀X:ℝ,1≤X→∀r:ℝ,exp (-(K*X^a))≤r→exp (-(C*X^a))≤r/(2*(U*X^b+1)):=by
  let c:=2*(U+1)
  have cp:0≤c:=by dsimp [c];positivity
  refine ⟨K+(c+b),by positivity,?_⟩
  intro X xp r rad
  have a1:1≤X^a:=one_le_pow₀ xp
  have b1:1≤X^b:=one_le_pow₀ xp
  have b0:0≤X^b:=zero_le_one.trans b1
  have pos:0<2*(U*X^b+1):=by positivity
  have bd:2*(U*X^b+1)≤exp ((c+b)*X^a):=calc
    _≤c*X^b:=by dsimp [c];nlinarith
    _≤exp (c*X^a)*exp ((b:ℝ)*X^a):=mul_le_mul (constant_cost _ _ cp a1) (OldGrowth.power_le_exp xp ap b) b0 (exp_pos _).le
    _=_:=by rw [←exp_add,add_mul]
  apply (le_div_iff₀ pos).mpr
  calc
    _≤exp (-((K+(c+b))*X^a))*exp ((c+b)*X^a):=by gcongr
    _=exp (-(K*X^a)):=by rw [←exp_add];congr 1;ring
    _≤r:=rad
theorem norm_jet_cost (N m:ℕ)(K:ℝ)(kp:0≤K):
    ∃C≥0,∀A:ℝ,1≤A→∀f:ℂ→ℂ,∀j:Fin N,
    1/(2*((N:ℝ)^2+1)*((exp (K*A))^(m+2))^2)<‖iteratedDeriv j.val f 0‖→
    exp (-(C*A))≤‖iteratedDeriv j.val f 0/(j.val.factorial:ℂ)‖:=by
  let h:=2*((N:ℝ)^2+1)
  let c:=h*(N.factorial:ℝ)
  have pos:0<h:=by dsimp [h];positivity
  have cp:0≤c:=by dsimp [c];positivity
  refine ⟨c+2*((m:ℝ)+2)*K,by positivity,?_⟩
  intro A ap f j low
  have fac:(j.val.factorial:ℝ)≤N.factorial:=by exact_mod_cast Nat.factorial_le j.isLt.le
  rw [norm_div,Complex.norm_natCast]
  have eq: ((exp (K*A))^(m+2))^2=exp ((2*((m:ℝ)+2)*K)*A):=by rw [←exp_nat_mul,←exp_nat_mul];push_cast;congr 1;ring
  let v:=((exp (K*A))^(m+2))^2
  have vp:0<v:=by dsimp [v];positivity
  have e:(h*v)*(j.val.factorial:ℝ)≤exp ((c+2*((m:ℝ)+2)*K)*A):=calc
    _≤c*v:=by dsimp [c];nlinarith [mul_le_mul_of_nonneg_left fac (mul_pos pos vp).le]
    _≤exp (c*A)*exp ((2*((m:ℝ)+2)*K)*A):=by change _≤_*_;rw [←eq];exact mul_le_mul_of_nonneg_right (constant_cost _ _ cp ap) vp.le
    _=_:=by rw [←exp_add,add_mul]
  have l:1/(h*v*(j.val.factorial:ℝ))≤‖iteratedDeriv j.val f 0‖/(j.val.factorial:ℝ):=by rw [←div_div];exact div_le_div_of_nonneg_right low.le (by positivity)
  apply le_trans _ l;rw [exp_neg,one_div];exact inv_anti₀ (by positivity) e
end EACJensen16
end
