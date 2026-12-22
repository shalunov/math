module
public import WeightedAnalyticContour16
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn MeromorphicAt Set Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
def moment (F:ℂ × ℂ → ℂ)(c:ℂ)(R:ℝ)(h:ℂ→ℂ)(b:ℂ):ℂ:=
    ∑u∈bank (fun z=>F (b,z)) c R,(orderAt (fun z=>F (b,z)) c R u:ℂ)*h u
/-- Holomorphic dependence of the true multiple-root moments on the
parameter on any actual separating annulus, with no assumption of a
labeling, analytic sections, or simple roots. -/
theorem analytic_moment {F:ℂ × ℂ → ℂ}{c:ℂ}{r R:ℝ}{U:Set ℂ}(op:IsOpen U)
    (rp:0<r)(lt:r<R)(an:AnalyticOnNhd ℂ F (U ×ˢ closedBall c R))
    (gap:∀b∈U,∀z∈closedBall c R,z∉ball c r→F (b,z)≠0)
    {h:ℂ→ℂ}(ah:AnalyticOnNhd ℂ h (closedBall c r)):
    AnalyticOnNhd ℂ (moment F c R h) U:=by
  let q:=fun p:ℂ × ℂ =>h p.2*(fderiv ℂ F p ((0:ℂ),(1:ℂ))/F p)
  have in0:sphere c r⊆closedBall c R:=sphere_subset_closedBall.trans (closedBall_subset_closedBall lt.le)
  have good(p)(hp:p∈U ×ˢ sphere c r):F p≠0:=gap p.1 hp.1 p.2 (in0 hp.2) (by intro neg;exact neg.ne hp.2)
  have aq:AnalyticOnNhd ℂ q (U ×ˢ sphere c r):=by
    intro p hp;have ap:=an p ⟨hp.1,in0 hp.2⟩
    exact ((ah p.2 (sphere_subset_closedBall hp.2)).comp analyticAt_snd).mul ((((ContinuousLinearMap.apply ℂ ℂ ((0:ℂ),(1:ℂ))).analyticAt _ |>.comp ap.fderiv)).div ap (good p hp))
  have qc:=analytic_contour op rp.le aq
  have eq(b)(hb:b∈U):(∮z in C(c,r),q (b,z))=(2*π*Complex.I:ℂ)*moment F c R h b:=by
    let f:=fun z:ℂ=>F (b,z)
    have af:AnalyticOnNhd ℂ f (closedBall c R):=fun z hz=>(an (b,z) ⟨hb,hz⟩).comp (analyticAt_const.prod analyticAt_id)
    have sf:∀z∈sphere c r,f z≠0:=fun z hz=>good (b,z) ⟨hb,hz⟩
    have no:∀z∈closedBall c R,meromorphicOrderAt f z≠⊤:=by
      let w:=circleMap c r 0
      have hw:w∈sphere c r:=circleMap_mem_sphere c rp.le 0
      apply fun z hz=>af.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected (in0 hw) hz ?_
      simp [(af w (in0 hw)).meromorphicOrderAt_eq,(af w (in0 hw)).analyticOrderAt_eq_zero.mpr (sf w hw)]
    have ins:∀z∈bank f c R,z∈ball c r:=by
      intro z hz
      have order:divisor f (closedBall c R) z≠0:=(Set.Finite.mem_toFinset _).mp hz
      have zc: z∈closedBall c R:=(divisor f (closedBall c R)).supportWithinDomain order
      by_contra notin
      have nz:f z≠0:=gap b hb z zc notin
      apply order;simp [divisor_apply af.meromorphicOn zc,(af z zc).meromorphicOrderAt_eq,(af z zc).analyticOrderAt_eq_zero.mpr nz]
    change _=(2*π*Complex.I:ℂ)*(∑u∈bank f c R,(orderAt f c R u:ℂ)*h u)
    rw [←contour_bank rp lt af ah no sf ins]
    apply circleIntegral.integral_congr rp.le
    intro w hw
    have dd:HasDerivAt f (fderiv ℂ F (b,w) ((0:ℂ),(1:ℂ))) w:=(an _ ⟨hb,in0 hw⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt w (show HasDerivAt (fun t:ℂ=>(b,t)) ((0:ℂ),(1:ℂ)) w from HasDerivAt.prodMk (hasDerivAt_const w b) (hasDerivAt_id w))
    change h w*(_/f w)=h w*logDeriv f w;rw [logDeriv_apply,dd.deriv]
  intro b hb
  have nz:(2*π*Complex.I:ℂ)≠0:=by simp [Real.pi_ne_zero,Complex.I_ne_zero]
  have aa:= (qc b hb).div (analyticAt_const (v:=(2*π*Complex.I:ℂ))) nz
  apply aa.congr
  filter_upwards [op.mem_nhds hb] with w hw
  change (∮z in C(c,r),q (w,z))/(2*π*Complex.I:ℂ)=_
  rw [eq w hw];field_simp
end EAC.ResultI.Weighted15.Divisor16
end
