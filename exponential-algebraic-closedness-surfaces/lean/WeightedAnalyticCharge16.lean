module
public import WeightedCauchyJets16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open Complex
open scoped NNReal ENNReal
theorem analytic_charge {J N:ℕ}(rad:ℝ≥0)(hr:0<rad)(M:ℝ)(mp:0≤M)
    (an:AnalyticOnNhd ℂ f (closedBall c rad))(bounded:∀z∈sphere c rad,‖f z‖≤M)
    {D:ℝ}(hd:0<D)(a B:ℝ)(ha:0≤a)(scale:Real.exp (-a*D)≤(rad:ℝ)/2)
    (loss:((J+1:ℕ):ℝ)*Real.exp (-gap J*D)*4^J≤1/4)
    (tiny:2*M*(rad:ℝ)⁻¹^(J+1)*Real.exp (-a*D)*4^J≤Real.exp (-B*D)/4):
    let p:=fun i:Fin (J+1)=>(cauchyPowerSeries f c rad).coeff i.val
    (∃i,Real.exp (-B*D)≤‖p i‖)→
    (∀i:Fin (J+1),i.val<N→‖p i‖<Real.exp (-(B+(J:ℝ)*(a+1))*D))→
    ∃e∈Icc a (a+1),(N:ℤ)≤∑ᶠ u,divisor f (closedBall c (Real.exp (-e*D))) u:=by
  intro p high low
  apply charge_jet p hd a B (2*M*(rad:ℝ)⁻¹^(J+1)) ha (by positivity) high low loss tiny
  · apply an.mono (closedBall_subset_closedBall ?_);linarith [rad.coe_nonneg]
  · intro z hz;apply cauchy_tail rad hr M mp an bounded
    exact (mem_closedBall_iff_norm.mp hz).trans scale
end EACJensen16
end
