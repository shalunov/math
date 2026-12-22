module
public import ECCountHolomorphicTube16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {d:ℕ}
theorem regular_level_patch (f:Vec (d+1)→ℂ)(x v:Vec (d+1))(an:AnalyticAt ℂ f x)(zero:f x=0)
    (nz:fderiv ℂ f x v≠0):
    ∃g:Vec d→Vec (d+1),∀ᶠz in 𝓝 x,f z=0→∃u:Vec d,AnalyticAt ℂ g u ∧g u=z ∧ (fderiv ℂ g u).toLinearMap.range=(fderiv ℂ f z).toLinearMap.ker:=by
  classical
  obtain ⟨i,ni⟩:∃i:Fin (d+1),fderiv ℂ f x (Pi.single i 1)≠0:=by
    by_contra! fail;apply nz
    rw [pi_eq_sum_univ' v,map_sum]
    simp [map_smul,fail]
  let a:=i.removeNth x
  have rep(z:Vec (d+1)):insertAt i (i.removeNth z,z i)=z:=Fin.insertNth_eq_iff.mpr ⟨rfl,rfl⟩
  let H:=f ∘ insertAt i
  have atx:insertAt i (a,x i)=x:=rep x
  have ha:AnalyticAt ℂ H (a,x i):=(show AnalyticAt ℂ f (insertAt i (a,x i)) by rw [atx];exact an).comp (insertAt_an _ _)
  have ins:HasDerivAt (fun t:ℂ=>insertAt i (a,t)) (Pi.single i (1:ℂ)) (x i):=by
    apply hasDerivAt_pi.mpr;intro j;cases j using Fin.succAboveCases i with
    | x=>simpa [insertAt] using hasDerivAt_id' (x i)
    | p k=>simpa [insertAt,Fin.succAbove_ne] using hasDerivAt_const (x i) (a k)
  have dH:HasDerivAt (fun t=>H (a,t)) (fderiv ℂ f x (Pi.single i 1)) (x i):=by
    have der:HasFDerivAt f (fderiv ℂ f x) (insertAt i (a,x i)):=by rw [atx];exact an.differentiableAt.hasFDerivAt
    exact der.comp_hasDerivAt (x i) ins
  obtain ⟨h,ah,hx,germ,equ⟩:=analytic_simple_branch ha (show H (a,x i)=0 by change f (insertAt i (a,x i))=0;rw [atx,zero]) dH ni
  let g(u:Vec d):=insertAt i (u,h u)
  have ag:AnalyticAt ℂ g a:=(insertAt_an i (a,h a)).comp (f:=fun u:Vec d=>(u,h u)) (analyticAt_id.prod ah)
  have ct:= (continuous_split i).continuousAt (x:=x)
  let pr:=fun z:Vec (d+1)=>i.removeNth z
  have pra(z):AnalyticAt ℂ pr z:=analyticAt_pi_iff.mpr fun k=>
    (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) (i.succAbove k)).analyticAt z
  have left:pr∘g=id:=by funext u;funext k;change insertAt i (u,h u) (i.succAbove k)=u k;simp [insertAt,Fin.insertNth_apply_succAbove]
  have nonzero:∀ᶠz in 𝓝 x,fderiv ℂ f z v≠0:=((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _ |>.comp an.fderiv).continuousAt.eventually_ne nz
  have levelg:(f∘g)=ᶠ[𝓝 a] fun _=>0:=germ
  refine ⟨g,?_⟩
  filter_upwards [ct.tendsto.eventually equ,ct.fst.tendsto.eventually ag.eventually_analyticAt,
    ct.fst.tendsto.eventually levelg.eventuallyEq_nhds,nonzero,an.eventually_analyticAt] with z eq good trueLevel nonz atz
  intro fz
  have hz:h (i.removeNth z)=z i:=eq (by simpa only [H,Function.comp_apply,rep] using fz)
  let u:=i.removeNth z
  have hit:g u=z:=by change insertAt i (_,h _)=z;rw [hz,rep]
  refine ⟨u,good,hit,?_⟩
  let D:=(fderiv ℂ g u).toLinearMap
  let T:=(fderiv ℂ f z).toLinearMap
  have comp:= ((pra (g u)).differentiableAt.hasFDerivAt.comp u good.differentiableAt.hasFDerivAt).fderiv
  rw [left,fderiv_id] at comp
  have inj:Function.Injective D:=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot_of_injective
    intro a b e
    have w:=congrArg (fderiv ℂ pr (g u)) e
    change ((fderiv ℂ pr (g u)).comp (fderiv ℂ g u)) a=((fderiv ℂ pr (g u)).comp (fderiv ℂ g u)) b at w
    change ContinuousLinearMap.id ℂ (Vec d)=(fderiv ℂ pr (g u)).comp (fderiv ℂ g u) at comp
    rw [←comp] at w;exact w
  have constDer:T.comp D=0:=by
    have ft:HasFDerivAt f (fderiv ℂ f z) (g u):=hit ▸ atz.differentiableAt.hasFDerivAt
    have q:=ft.comp u good.differentiableAt.hasFDerivAt
    have same:(f∘g)=ᶠ[𝓝 u] fun _=>0:=trueLevel
    have eqd:=q.unique ((hasFDerivAt_const (𝕜:=ℂ) (0:ℂ) u).congr_of_eventuallyEq same)
    exact congrArg ContinuousLinearMap.toLinearMap eqd
  have ne:T≠0:=fun h=>nonz (by change T v=0;rw [h];rfl)
  apply Submodule.eq_of_le_of_finrank_le (LinearMap.range_le_ker_iff.mpr constDer)
  have r₁:=Module.Dual.finrank_ker_add_one_of_ne_zero ne
  simp only [Module.finrank_pi,Fintype.card_fin] at r₁
  rw [LinearMap.finrank_range_of_inj inj];simp only [Module.finrank_pi,Fintype.card_fin]
  omega

end EAC.ResultI.Phase15
end


