module
public import WeightedIntegratedProbe16
public import WeightedCenterFlux16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex MeromorphicOn MeromorphicAt
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
theorem pencil_generically_nonzero {q p:Plane}(ne:q≠p):∀ᵐl:ℂ,pencil p l q≠0:=by
  by_cases s:q.2=p.2
  · have fn:q.1≠p.1:=fun e=>ne (Prod.ext e s)
    exact Filter.Eventually.of_forall (fun l=>by simpa [pencil,s] using sub_ne_zero.mpr fn)
  have rare:∀ᵐl:ℂ,l≠(-(q.1-p.1)/(q.2-p.2)):=by simp [ae_iff]
  filter_upwards [rare] with l hl
  intro eq;apply hl
  apply (eq_div_iff (sub_ne_zero.mpr s)).mpr
  change (q.1-p.1)+l*(q.2-p.2)=0 at eq
  linear_combination eq
theorem ae_pencil_disc {φ:ℂ→Plane}{p:Plane}{c:ℂ}{R:ℝ}
    (an:AnalyticOnNhd ℂ φ (closedBall c R)){w:ℂ}(inc:w∈closedBall c R)(ne:φ w≠p):
    ∀ᵐl:ℂ,∀z∈closedBall c R,meromorphicOrderAt (pencil p l ∘ φ) z≠⊤:=by
  filter_upwards [pencil_generically_nonzero ne] with l live
  have act:AnalyticOnNhd ℂ (pencil p l ∘ φ) (closedBall c R):=fun z hz=>
    ((analyticAt_fst.comp (an z hz)).sub analyticAt_const).add (analyticAt_const.mul ((analyticAt_snd.comp (an z hz)).sub analyticAt_const))
  exact disc_nonident act (convex_closedBall c R).isPreconnected inc live
/-- For any genuine branch through the specified centre and any test supported
on its chart, almost every complex projection pays its true central multiplicity. -/
theorem ae_probe_pays {φ:ℂ→Plane}{p:Plane}{c:ℂ}{R:ℝ}
    (an:AnalyticOnNhd ℂ φ (closedBall c R)){w:ℂ}(inc:w∈closedBall c R)(ne:φ w≠p)
    {χ:ℂ→ℝ}(sc:ContDiff ℝ 1 χ)(ss:HasCompactSupport χ)(inside:tsupport χ⊆ball c R)
    (nn:∀z,0≤χ z){x:ℂ}(xin:x∈closedBall c R)(center:φ x=p):
    ∀ᵐl:ℂ,ENNReal.ofReal (2*Real.pi*χ x)≤∫⁻z,ENNReal.ofReal |testFlux χ (pencil p l ∘ φ) z|:=by
  filter_upwards [ae_pencil_disc an inc ne] with l ok
  have act:AnalyticOnNhd ℂ (pencil p l ∘ φ) (closedBall c R):=fun z hz=>
    ((analyticAt_fst.comp (an z hz)).sub analyticAt_const).add (analyticAt_const.mul ((analyticAt_snd.comp (an z hz)).sub analyticAt_const))
  exact flux_cost_of_zero act ok sc ss inside nn xin (by simp [comp_apply,center,pencil])
end EAC.ResultI.Weighted15.Divisor16
end
