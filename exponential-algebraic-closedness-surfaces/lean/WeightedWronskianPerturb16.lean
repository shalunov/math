module
public import WeightedSmallCoefficients16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open EAC.ResultI.Weighted15.Wronskian16
open scoped NNReal ENNReal
def zeroed {N:ℕ}(z:Fin N→ℂ→ℂ)(i:Fin N)(x:ℂ):ℂ:=z i x-z i 0
theorem zeroed_read {N:ℕ}(z:Fin N→ℂ→ℂ)(i)(r:ℕ)(x:ℂ):
    iteratedDeriv (r+1) (zeroed z i) x=iteratedDeriv (r+1) (z i) x:=by
  have e:zeroed z i=fun t=>-z i 0+z i t:=funext (fun t=>by unfold zeroed;ring)
  rw [e,iteratedDeriv_const_add (Nat.zero_lt_succ _)]
theorem wronskian_error {N:ℕ}(z:Fin (N+1)→ℂ→ℂ)(x:ℂ)(η L:ℝ)(lp:0≤L)
    (small:∀i,‖z i 0‖≤η)(up:∀i:Fin (N+1),∀r:Fin N,‖iteratedDeriv r.val.succ (z i) x‖≤L):
    ‖actual z x-actual (zeroed z) x‖≤Fintype.card (Equiv.Perm (Fin (N+1)))*η*L^N:=by
  let phase (σ:Equiv.Perm (Fin (N+1))):ℂ:=((Equiv.Perm.sign σ:ℤ):ℂ)
  let co (σ:Equiv.Perm (Fin (N+1))):ℂ:=∏j:Fin N,iteratedDeriv j.val.succ (z (σ j.succ)) x
  have err:actual z x-actual (zeroed z) x=∑σ,phase σ*z (σ 0) 0*co σ:=by
    rw [show actual z x=_ from Matrix.det_apply' _,show actual (zeroed z) x=_ from Matrix.det_apply' _,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro σ _;rw [Fin.prod_univ_succ,Fin.prod_univ_succ];simp only [Fin.val_zero,Fin.val_succ,iteratedDeriv_zero,zeroed_read]
    dsimp [phase,co,zeroed];ring
  have ch (σ):‖co σ‖≤L^N:=by
    dsimp [co];rw [norm_prod];calc
      _≤∏_j:Fin N,L:=Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>up _ j)
      _=_:=by simp
  have ph (σ):‖phase σ‖=1:=by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [phase,e]
  rw [err];apply (norm_sum_le _ _).trans
  calc
    _≤∑_σ:Equiv.Perm (Fin (N+1)),η*L^N:=Finset.sum_le_sum (fun σ _=>by simp only [norm_mul,ph,one_mul];exact mul_le_mul (small (σ 0)) (ch σ) (norm_nonneg _) ((norm_nonneg _).trans (small (σ 0))))
    _=_:=by simp;ring

theorem tiny_wronskian_coeff {N:ℕ}(z:Fin (N+1)→ℂ→ℂ)(u:ℂ→ℂ)(r:ℝ≥0)(rp:0<r)
    (an:∀i,AnalyticOnNhd ℂ (z i) (closedBall 0 r))(au:AnalyticOnNhd ℂ u (closedBall 0 r))
    (η L U:ℝ)(lp:0≤L)(small:∀i,‖z i 0‖≤η)
    (up:∀x∈sphere (0:ℂ) r,∀i:Fin (N+1),∀j:Fin N,‖iteratedDeriv j.val.succ (z i) x‖≤L)
    (uu:∀x∈sphere (0:ℂ) r,‖u x‖≤U)(j:ℕ)(jh:j<N+1):
    ‖(cauchyPowerSeries (fun x=>u x*actual z x) 0 r).coeff j‖≤
      (U*(Fintype.card (Equiv.Perm (Fin (N+1)))*η*L^N))*(r:ℝ)⁻¹^j:=by
  have az i:AnalyticOnNhd ℂ (zeroed z i) (closedBall 0 r):=(an i).sub analyticOnNhd_const
  have aA:AnalyticOnNhd ℂ (actual z) (closedBall 0 r):=fun x hx=>actual_analytic _ (fun i=>an i x hx)
  have aZ:AnalyticOnNhd ℂ (actual (zeroed z)) (closedBall 0 r):=fun x hx=>actual_analytic _ (fun i=>az i x hx)
  let c0: (0:ℂ)∈closedBall (0:ℂ) (r:ℝ):=mem_closedBall_self r.coe_nonneg
  have order:=common_zero_order (zeroed z) (fun i=>az i 0 c0) (fun i=>sub_self _)
  apply small_coeffs r rp (fun x=>u x*actual (zeroed z) x) (N+1) (au.mul aA) (au.mul aZ) _ _ _ j jh
  · change _≤analyticOrderAt (u*actual (zeroed z)) 0
    rw [analyticOrderAt_mul (au 0 c0) (aZ 0 c0)];exact order.trans (le_add_self)
  · intro x hx;rw [←mul_sub,norm_mul];exact mul_le_mul (uu _ hx) (wronskian_error z x η L lp small (up x hx)) (norm_nonneg _) ((norm_nonneg _).trans (uu _ hx))
end EACJensen16
end
