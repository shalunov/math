module
public import WeightedPhysicalChargeScale16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical NNReal ENNReal
namespace EACJensen16
open EAC.ResultI.Weighted15.Wronskian16
theorem inner_divisor {r d:ℝ}{f g:ℂ→ℂ}(hd:d<r)(fa:AnalyticOnNhd ℂ f (ball 0 r))(ga:AnalyticOnNhd ℂ g (ball 0 r))
    (e:EqOn f g (ball 0 r)):
    divisor f (closedBall 0 d)=divisor g (closedBall 0 d):=by
  have sub:closedBall (0:ℂ) d⊆ball 0 r:=closedBall_subset_ball hd
  ext s
  by_cases hs:s∈closedBall (0:ℂ) d
  · rw [divisor_apply ((fa.mono sub).meromorphicOn) hs,divisor_apply ((ga.mono sub).meromorphicOn) hs]
    congr 1;apply meromorphicOrderAt_congr
    have local_eq:f=ᶠ[𝓝 s]g:=by filter_upwards [isOpen_ball.mem_nhds (sub hs)] with w hw;exact e hw
    exact local_eq.filter_mono nhdsWithin_le_nhds
  · exact ((divisor f _).apply_eq_zero_of_notMem hs).trans ((divisor g _).apply_eq_zero_of_notMem hs).symm
theorem analytic_cluster (N J:ℕ)(B:ℝ)(bp:0≤B):
    ∃a>0,∃Q>0,∀ᶠD:ℝ in atTop,∀(z:Fin (N+1)→ℂ→ℂ)(u f:ℂ→ℂ)(r:ℝ≥0),
    exp (-D)≤(r:ℝ)→(∀i,AnalyticOnNhd ℂ (z i) (closedBall 0 r))→AnalyticOnNhd ℂ u (closedBall 0 r)→
    AnalyticOnNhd ℂ f (closedBall 0 r)→f=ᶠ[𝓝[≠] (0:ℂ)] (fun w=>u w*actual z w)→
    (∀i,‖z i 0‖≤exp (-Q*D))→
    (∀s∈sphere (0:ℂ) r,∀i:Fin (N+1),∀j:Fin N,‖iteratedDeriv j.val.succ (z i) s‖≤exp (B*D))→
    (∀s∈sphere (0:ℂ) r,‖u s‖≤exp (B*D))→ (∀s∈sphere (0:ℂ) r,‖f s‖≤exp (B*D))→
    (∃i:Fin (J+1),exp (-B*D)≤‖iteratedDeriv i.val f 0/(i.val.factorial:ℂ)‖)→
    ∃e∈Icc a (a+1),((N+1:ℕ):ℤ)≤∑ᶠq,divisor f (closedBall 0 (exp (-e*D))) q:=by
  obtain ⟨a,scale,Q,qp,ev⟩:=wide_charge N J (B+2) (by linarith)
  refine ⟨a,by linarith,Q,qp,?_⟩
  filter_upwards [ev,eventually_gt_atTop (0:ℝ)] with D hev hd
  intro z u f r rr hzg hu hf eq sm jt ub fb hi
  have rp:0<(r:ℝ):=(exp_pos _).trans_le rr
  have z0:(0:ℂ)∈closedBall (0:ℂ) (r:ℝ):=mem_closedBall_self r.coe_nonneg
  let g:=fun s=>u s*actual z s
  have hg:AnalyticOnNhd ℂ g (closedBall 0 r):=hu.mul fun s hs=>actual_analytic z fun i=>hzg i s hs
  have loc:f=ᶠ[𝓝 (0:ℂ)] g:=((hf 0 z0).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (hg 0 z0).continuousAt).mp eq
  have full:=hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_closedBall (0:ℂ) (r:ℝ)).isPreconnected z0 loc
  have bd:exp (B*D)≤exp ((B+2)*D):=exp_le_exp.mpr (by nlinarith)
  have low:exp (-(B+2)*D)≤exp (-B*D):=exp_le_exp.mpr (by nlinarith)
  obtain ⟨j,hj⟩:=hi
  have e₀:iteratedDeriv j.val f 0=iteratedDeriv j.val g 0:=loc.iteratedDeriv_eq j.val
  rw [e₀] at hj
  obtain ⟨e,mem,ok⟩:=hev z u r rr hzg hu sm (fun s hs i l=>(jt s hs i l).trans bd)
    (fun s hs=>(ub s hs).trans bd) (fun s hs=>by change ‖g s‖≤_;rw [←full (sphere_subset_closedBall hs)];exact (fb s hs).trans bd)
    ⟨j,low.trans hj⟩
  have er:exp (-e*D)<(r:ℝ):=(exp_lt_exp.mpr (by nlinarith [mem.1])).trans_le rr
  refine ⟨e,mem,?_⟩
  rw [inner_divisor er (hf.mono ball_subset_closedBall) (hg.mono ball_subset_closedBall) (full.mono ball_subset_closedBall)]
  exact ok
end EACJensen16
end
