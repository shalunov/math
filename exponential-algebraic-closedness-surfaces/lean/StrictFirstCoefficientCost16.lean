module
public import WeightedSurvivingCoefficient16
@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace EACJensen16
theorem remove_newton_normalization (N m:ℕ)(S:ℝ)(sp:0≤S):
    ∃E>0,∀ᶠD:ℝ in atTop,∀(f:ℂ→ℂ)(v:ℂ),-v.re≤S*D→∀j:Fin N,
      1/(2*((N:ℝ)^2+1)*(exp D^(m+2))^2)<‖iteratedDeriv j.val (fun s=>(exp (-v.re):ℂ)*f s) 0‖→
      exp (-E*D)<‖iteratedDeriv j.val f 0/(j.val.factorial:ℂ)‖:=by
  let L:=2*((N:ℝ)^2+1)
  have lp:0<L:=by dsimp [L];positivity
  let E:=2*((m:ℝ)+2)+S+1
  have ep:0<E:=by dsimp [E];positivity
  let K₀:=L*(N.factorial:ℝ)
  have absb:=EACJensen16.eventual_absorb K₀ (2*((m:ℝ)+2)+S-E) 0 (by dsimp [E];linarith)
  refine ⟨E,ep,?_⟩;filter_upwards [absb] with D absb
  simp only [zero_mul,exp_zero] at absb
  intro f v hsize j low
  by_contra! fail
  have fa:0<(j.val.factorial:ℝ):=by positivity
  rw [norm_div,Complex.norm_natCast] at fail
  have fac:(j.val.factorial:ℝ)≤N.factorial:=by exact_mod_cast Nat.factorial_le j.isLt.le
  have df:‖iteratedDeriv j.val f 0‖≤ exp (-E*D)*N.factorial:=((div_le_iff₀ fa).mp fail).trans (mul_le_mul_of_nonneg_left fac (exp_pos _).le)
  rw [iteratedDeriv_const_mul_field,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at low
  have bound:=mul_le_mul (exp_le_exp.mpr hsize) df (norm_nonneg _) (exp_pos _).le
  change 1/(L*(exp D^(m+2))^2)<exp (-v.re)*‖iteratedDeriv j.val f 0‖ at low
  have posD:0<L*(exp D^(m+2))^2:=by positivity
  have contra:1<exp (S*D)*(exp (-E*D)*(N.factorial:ℝ))*(L*(exp D^(m+2))^2):=(div_lt_iff₀ posD).mp (low.trans_le bound)
  have eq:exp (S*D)*(exp (-E*D)*(N.factorial:ℝ))*(L*(exp D^(m+2))^2)=K₀*exp ((2*((m:ℝ)+2)+S-E)*D):=by
    rw [←exp_nat_mul,←exp_nat_mul]
    push_cast;rw [show (2*((m:ℝ)+2)+S-E)*D=S*D+ -E*D+2*(((m:ℝ)+2)*D) by ring,exp_add,exp_add];dsimp [K₀];ring
  linarith
end EACJensen16
end
