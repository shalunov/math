module
public import ECCountComplexGauge16
public import StrictTracePositiveGerm16
public import StrictMarkedTraceAtlas16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MvPolynomial
namespace EAC.ResultI.StrictCone.Trace16
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14 Weighted15
variable {d n:ℕ}{S:Set (Vec n)}
/-- Exhaustive local readout, including every nearby point of S, not just
the points on one chosen parametrized analytic germ. -/
theorem Presentation.local_readout (P:Presentation S d){t:Vec n}(mem:t∈S)(nz:eval (P.projection t) P.L≠0):
    ∃s:Vec d→Vec n,AnalyticAt ℂ s (P.projection t) ∧
      ∀ᶠy in 𝓝 t,y∈S→s (P.projection y)=y:=by
  let a:=P.projection t
  let v:=P.root t
  have root: (spec P.p a).eval v=0:=(P.back t mem nz).1
  have ff:=P.full a nz v root
  let f:=rootSheet P.p a v
  have sl:realizes P.p a v f:=rootSheet_spec P.p root ff.1
  let s:Vec d→Vec n:=fun x i=>P.Z i (x,f x)
  have pair:AnalyticAt ℂ (fun x:Vec d=>(x,f x)) a:=analyticAt_id.prod sl.1
  refine ⟨s,analyticAt_pi_iff.mpr (fun i=>((ff.2.1 i).1.comp_of_eq pair (Prod.ext rfl sl.2.1))),?_⟩
  have ca:= (P.proj_an t).continuousAt
  have cv:ContinuousAt P.root t:=(polynomial_analytic P.primitive t).continuousAt
  have good:∀ᶠy in 𝓝 t,eval (P.projection y) P.L≠0:=ca.tendsto.eventually ((polynomial_analytic P.L a).continuousAt.eventually_ne nz)
  have near:∀ᶠ y in 𝓝 t,(spec P.p (P.projection y)).eval (P.root y)=0→f (P.projection y)=P.root y:=
    (ca.prodMk cv).tendsto.eventually sl.2.2.2
  filter_upwards [good,near] with y hy hu sm
  obtain ⟨hit,vals⟩:=P.back y sm hy
  funext i;change P.Z i (P.projection y,f (P.projection y))=y i;rw [hu hit];exact vals i

theorem Presentation.exhaust_germ (P:Presentation S d){g:Vec d→Vec n}{v:Vec d}
    (ag:AnalyticAt ℂ g v)(dg:Function.Injective (fderiv ℂ g v))
    (inside:∀ᶠu in 𝓝 v,g u∈S)(nz:eval (P.projection (g v)) P.L≠0):
    ∃s:Vec n→Vec d,ContinuousAt s (g v) ∧s (g v)=v ∧
      ∀ᶠy in 𝓝 (g v),y∈S→g (s y)=y:=by
  obtain ⟨h,ah,read⟩:=P.local_readout inside.self_of_nhds nz
  let p:=P.projection∘g
  have ap:AnalyticAt ℂ p v:=(P.proj_an _).comp ag
  have hg:g=ᶠ[𝓝 v]h∘p:=(ag.continuousAt.tendsto.eventually read).and inside |>.mono (fun _ hy=>(hy.1 hy.2).symm)
  have chain:fderiv ℂ g v=(fderiv ℂ h (p v)).comp (fderiv ℂ p v):=hg.fderiv_eq.trans (fderiv_comp v ah.differentiableAt ap.differentiableAt)
  have ip:Function.Injective (fderiv ℂ p v):=by
    intro x y eq;apply dg;rw [chain,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,eq]
  obtain ⟨w,aw,left,right⟩:=analytic_inverse_germ ap ip
  let s:=w∘P.projection
  have sv:s (g v)=v:=left.self_of_nhds
  have ca:ContinuousAt w (P.projection (g v)):=aw.continuousAt
  have cs:ContinuousAt s (g v):=ca.comp (P.proj_an (g v)).continuousAt
  refine ⟨s,cs,sv,?_⟩
  have rt:∀ᶠy in 𝓝 (g v),p (s y)=P.projection y:=(P.proj_an _).continuousAt.tendsto.eventually right
  filter_upwards [(sv ▸ cs.tendsto).eventually hg,rt,read] with y eq e hr sy
  change g (s y)=y
  rw [eq];change h (p (s y))=y;rw [e];exact hr sy

end EAC.ResultI.StrictCone.Trace16
end



