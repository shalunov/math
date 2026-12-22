module
public import WeightedWronskianPerturb16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open EAC.ResultI.Weighted15.Wronskian16
open scoped NNReal ENNReal
theorem wronskian_charge {N J:ℕ}(z:Fin (N+1)→ℂ→ℂ)(u:ℂ→ℂ)(r:ℝ≥0)(rp:0<r)
    (an:∀i,AnalyticOnNhd ℂ (z i) (closedBall 0 r))(au:AnalyticOnNhd ℂ u (closedBall 0 r))
    (η L U M:ℝ)(lp:0≤L)(mp:0≤M)(small:∀i,‖z i 0‖≤η)
    (jets:∀x∈sphere (0:ℂ) r,∀i:Fin (N+1),∀j:Fin N,‖iteratedDeriv j.val.succ (z i) x‖≤L)
    (uu:∀x∈sphere (0:ℂ) r,‖u x‖≤U)
    (full:∀x∈sphere (0:ℂ) r,‖u x*actual z x‖≤M)
    {D:ℝ}(hd:0<D)(a B:ℝ)(ha:0≤a)(scale:exp (-a*D)≤(r:ℝ)/2)
    (loss:((J+1:ℕ):ℝ)*exp (-gap J*D)*4^J≤1/4)
    (tiny:2*M*(r:ℝ)⁻¹^(J+1)*exp (-a*D)*4^J≤exp (-B*D)/4)
    (smallEnough:∀j:Fin (J+1),j.val<N+1→
      (U*(Fintype.card (Equiv.Perm (Fin (N+1)))*η*L^N))*(r:ℝ)⁻¹^j.val<exp (-(B+(J:ℝ)*(a+1))*D))
    (high:∃i:Fin (J+1),exp (-B*D)≤‖iteratedDeriv i.val (fun x=>u x*actual z x) 0/(i.val.factorial:ℂ)‖):
    ∃e∈Icc a (a+1),((N+1:ℕ):ℤ)≤∑ᶠ q,divisor (fun x=>u x*actual z x) (closedBall 0 (exp (-e*D))) q:=by
  let v:=fun x=>u x*actual z x
  have av:AnalyticOnNhd ℂ v (closedBall 0 r):=au.mul (fun x hx=>actual_analytic z fun i=>an i x hx)
  apply analytic_charge r rp M mp av full hd a B ha scale loss tiny
  · obtain ⟨i,hi⟩:=high;refine ⟨i,?_⟩; dsimp only; rw [coefficient_readout r rp av i.val];exact hi
  · intro i hi;exact (tiny_wronskian_coeff z u r rp an au η L U lp small jets uu i.val hi).trans_lt (smallEnough i hi)
end EACJensen16
end
