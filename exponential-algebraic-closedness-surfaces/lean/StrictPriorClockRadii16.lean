module
public import WeightedChargePitch16
public import StrictPriorGuardCollar16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Real
open scoped Classical
namespace EACJensen16.Raw16
open EAC EAC.ResultI
def priorDiscRadius (K:ℝ)(N:ℕ):ℝ:=1/(256*K^(N+10))
theorem sizes_of_prior_disc (K:ℝ)(Kp:2≤K)(N:ℕ):
    let r:=priorDiscRadius K N;let T:=2*K^2
    0<r ∧2*r<1/(16*T^3) ∧2*T*(2*r)≤1/(4*K^(N+2)):=by
  intro r T
  have pos:0<K:=by linarith
  have p1:1≤K:=by linarith
  have large:K^6<K^(N+10):=pow_lt_pow_right₀ (by linarith) (by omega)
  refine ⟨by dsimp [r,priorDiscRadius];positivity,?_,?_⟩
  · calc 2*r=1/(128*K^(N+10)):=by dsimp [r,priorDiscRadius];field_simp;ring
         _<1/(128*K^6):=by gcongr
         _=1/(16*T^3):=by dsimp [T];ring
  · have small:K^2*K^(N+2)≤K^(N+10):=by rw [←pow_add];apply pow_le_pow_right₀ p1;omega
    dsimp [T,r,priorDiscRadius];rw [le_div_iff₀ (by positivity)]
    field_simp;nlinarith [show 0≤K^(N+10) by positivity]
theorem clock_disc_cost {a b:ℕ}(ab:a<b)(B u:ℝ)(up:0<u)(N:ℕ):∀ᶠX:ℝ in atTop,
    let K:=exp (B*X^a);let D:=X^b
    exp (-u*D)≤priorDiscRadius K N ∧ K≤exp D ∧ exp (-D)≤1/(2*K^(N+1)):=by
  have h₁:=scale_absorb ab (((N+10:ℕ):ℝ)*B) (log 256) u up
  have h₂:=scale_absorb ab B 0 1 zero_lt_one
  have h₃:=scale_absorb ab (((N+1:ℕ):ℝ)*B) (log 2) 1 zero_lt_one
  filter_upwards [h₁,h₂,h₃] with X h₁ h₂ h₃
  dsimp only
  have eu (n:ℕ):exp (B*X^a)^n=exp (((n:ℝ)*B)*X^a):=by rw [←exp_nat_mul];congr 1;ring
  refine ⟨?_, exp_le_exp.mpr (by linarith),?_⟩
  · unfold priorDiscRadius;rw [le_div_iff₀ (by positivity),eu,←exp_log (by norm_num : (0:ℝ)<256),←exp_add,←exp_add]
    exact exp_le_one_iff.mpr (by linarith)
  · rw [le_div_iff₀ (by positivity),eu,←exp_log (by norm_num : (0:ℝ)<2),←exp_add,←exp_add]
    exact exp_le_one_iff.mpr (by linarith)
end EACJensen16.Raw16
end
