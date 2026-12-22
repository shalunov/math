module
public import WeightedLogCover16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
def extended {h:ℝ}(f:half h→ℂ)(z:ℂ):ℂ:=if hz:z∈half h then f ⟨z,hz⟩ else 0
theorem extended_cont {h:ℝ}{f:half h→ℂ}(cf:Continuous f){z:ℂ}(hz:z∈half h):ContinuousAt (extended f) z:=by
  have eq:(extended f ∘ ((↑):half h→ℂ))=f:=funext (fun u=>dif_pos u.2)
  have cc:=((half_open h).isOpenEmbedding_subtypeVal.continuousAt_iff (g:=extended f) (x:=⟨z,hz⟩))
  first | apply cc.mp;rw [eq];exact cf.continuousAt | apply cc.mpr;rw [eq];exact cf.continuousAt
theorem analytic_of_selection {I:Type*}[Finite I]{g:ℂ→ℂ}{b:ℂ}(cg:ContinuousAt g b)
    (s:I→ℂ→ℂ)(an:∀i,AnalyticAt ℂ (s i) b)(inj:Function.Injective (fun i=>s i b))
    (inc:∀ᶠw in 𝓝 b,∃i,s i w=g w):AnalyticAt ℂ g b:=by
  obtain ⟨i,eq⟩:=inc.self_of_nhds
  have ex(j)(n:j≠i):∀ᶠw in 𝓝 b,s j w≠g w:=by
    have ne:s j b≠g b:=fun h=>n (inj (h.trans eq.symm))
    exact (((an j).continuousAt.sub cg).eventually_ne (sub_ne_zero.mpr ne)).mono (fun w h e=>h (sub_eq_zero.mpr e))
  have ae:∀ᶠw in 𝓝 b,∀j,j≠i→s j w≠g w:=eventually_all.mpr (fun j=>by by_cases v:j=i;exact .of_forall (fun _ n=>(n v).elim);exact (ex j v).mono fun _ e _=>e)
  apply (an i).congr
  filter_upwards [inc,ae] with w ⟨j,hj⟩ e
  obtain rfl : j=i:=by by_contra n;exact e j n hj
  exact hj
/-- Each continued logarithmic lift is holomorphic in the actual clock,
proved locally from the authentic reduced-root bank rather than assumed. -/
theorem actual_lift_analytic {F:ℂ × ℂ → ℂ}{c b:ℂ}{r R h:ℝ}{U:Set ℂ}(op:IsOpen U)
    (rp:0<r)(lt:r<R)(an:AnalyticOnNhd ℂ F (U ×ˢ closedBall c R))
    (gap:∀w∈U,∀z∈closedBall c R,z∉ball c r→F (w,z)≠0)
    (sm:punctDisc b (Real.exp h)⊆U){m:ℕ}(card:∀w∈punctDisc b (Real.exp h),(rootBank F c R w).card=m)
    (g:clockLifts b h (fun w=>rootBank F c R w.val)):
    AnalyticOnNhd ℂ (extended (readLift g)) (half h):=by
  intro x hx
  let d:=fun z:ℂ=>b+Complex.exp z
  have da:AnalyticAt ℂ d x:=analyticAt_const.add analyticAt_cexp
  have mem:d x∈punctDisc b (Real.exp h):=(clockMap b h ⟨x,hx⟩).2
  have same:∀ᶠt in 𝓝 (d x),(rootBank F c R t).card=(rootBank F c R (d x)).card:=by
    filter_upwards [(punctDisc_open b (Real.exp h)).mem_nhds mem] with w hw;rw [card _ hw,card _ mem]
  obtain ⟨s,init,localR⟩:=local_distinct_sheets op rp lt an gap (sm mem) same
  have here:=localR.self_of_nhds
  apply analytic_of_selection (extended_cont (readLift_cont g) hx) (fun i z=>s i (d z)) (fun i=>(here.1 i).comp da) here.2.1
  filter_upwards [da.continuousAt.tendsto.eventually localR,(half_open h).mem_nhds hx] with v loc hv
  rw [extended,dif_pos hv]
  apply (loc.2.2 _).mp
  let e:=g.val ⟨v,hv⟩
  have actual:graphProj _ e=clockMap b h ⟨v,hv⟩:=congrFun g.2 _
  have inc:=e.2
  change e.val.2∈rootBank F c R (graphProj _ e).val at inc
  rw [actual] at inc;exact inc
end EAC.ResultI.Weighted15.Divisor16
end
