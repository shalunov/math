module
public import ECCountFixedGoodGraph16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Leaf16 Leaf16.Spread StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth EACJensen16.Raw16
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem GraphDisc.isolated_pair {w:WeightedContact V}{A:Rows k n}{t:ℂ}{x:Vec 2}{j:Fin 2}{T:ℝ}{g:Vec 2→ℂ}
    (M:GraphDisc w A q t x j T g){s:ℂ}(hs:s∈ball (0:ℂ) (1/(16*T^3)))
    (R:Vec 2→ℂ)(hol:AnalyticAt ℂ R (M.h s))(fin:analyticOrderAt (fun z=>R (M.h z)) s≠⊤):
    ∀ᶠy in 𝓝 (M.h s),g y=0→R y=0→y=M.h s:=by
  have h:=M.onDisc s hs
  have sep:=((hol.comp h.1).eventually_eq_zero_or_eventually_ne_zero).resolve_left (fun e=>fin (analyticOrderAt_eq_top.mpr e))
  have one:∀ᶠz in 𝓝 s,R (M.h z)=0→z=s:=by
    rw [eventually_nhdsWithin_iff] at sep
    filter_upwards [sep] with z hz;intro hzero;by_contra nd;exact hz nd hzero
  let u:Vec 2→ℂ:=fun y=>y (other j)-x (other j)
  have us:u (M.h s)=s:=by unfold u;rw [h.2.2.1];ring
  have cv:Tendsto u (𝓝 (M.h s)) (𝓝 s):=by
    have v:Continuous u:=(continuous_apply _).sub continuous_const
    have tt:Tendsto u (𝓝 (M.h s)) (𝓝 (u (M.h s))):=v.continuousAt.tendsto
    rwa [us] at tt
  filter_upwards [h.2.2.2.2.2.1,cv.eventually one] with y back only
  intro gy ry
  have eq:M.h (u y)=y:=back gy
  have v:u y=s:=only ((congrArg R eq).trans ry)
  exact eq.symm.trans (congrArg M.h v)
end EAC.ResultI.Weighted15.Block16
end
