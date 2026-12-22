module
public import ECCountTorusEquivalence16
public import WeightedAffineAtlas15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Trace16 Weighted15 Normal14 Return14
variable {d n:ℕ}
def Exhausts (S:Set (Vec n))(g:Vec d→Vec n)(v:Vec d):Prop:=
    ∃s:Vec n→Vec d,ContinuousAt s (g v) ∧s (g v)=v ∧∀ᶠy in 𝓝 (g v),y∈S→g (s y)=y

/-- One polynomial avoids every hidden additive branch, simultaneously for
all immersed germs at all good points; no torus premise on additive X. -/
theorem affine_exhaustion_guard (S:Set (Vec n))(pr:ClosedPrime S)(lo:AtLeast S id d)(up:¬AtLeast S id (d+1)):
    ∃P:MvPolynomial (Fin n) ℂ,(∃x∈S,eval x P≠0) ∧
      ∀g:Vec d→Vec n,∀v,AnalyticAt ℂ g v→Function.Injective (fderiv ℂ g v)→
        (∀ᶠz in 𝓝 v,g z∈S)→eval (g v) P≠0→Exhausts S g v:=by
  classical
  obtain ⟨Q,D,dn,live,bank⟩:=affine_generic_atlas S pr lo up
  let π:Vec n→Vec d:=fun y i=>eval y (Q i)
  have an (y):AnalyticAt ℂ π y:=analyticAt_pi_iff.mpr (fun i=>polynomial_analytic _ _)
  let P: MvPolynomial (Fin n) ℂ:=aeval Q D
  have ev (y:Vec n):eval y P=eval (π y) D:=by
    change eval y (aeval Q D)=_;rw [←aeval_eq_eval,←aeval_eq_eval,comp_aeval_apply]
    rfl
  obtain ⟨x,xS,hx⟩:=live
  refine ⟨P,⟨x,xS,(ev x).symm ▸ hx⟩,?_⟩
  intro g v ag dg inside good
  let t:=g v
  have nz:eval (π t) D≠0:=(ev t) ▸ good
  obtain ⟨J,c,fr⟩:=bank (π t) nz
  have ft:=fr.self_of_nhds
  obtain ⟨i,ci⟩:(t∈range (fun i=>c i (π t))) :=ft.2.2 ▸ ⟨inside.self_of_nhds,rfl⟩
  have sep (j:↥J):∀ᶠy in 𝓝 t,c j (π y)=y→j=i:=by
    by_cases e:j=i
    · exact Eventually.of_forall fun _ _=>e
    have neq:c j (π t)≠t:=fun e' =>e (ft.2.1 (e'.trans ci.symm))
    have cont:ContinuousAt (fun y=>c j (π y)-y) t:=((ft.1 j).continuousAt.comp (an t).continuousAt).sub continuousAt_id
    exact (cont.eventually_ne (sub_ne_zero.mpr neq)).mono (fun y h e' => (h (sub_eq_zero.mpr e')).elim)
  have read:∀ᶠy in 𝓝 t,y∈S→c i (π y)=y:=by
    filter_upwards [(an t).continuousAt.tendsto.eventually fr,eventually_all.mpr sep] with y hy se ym
    obtain ⟨j,cj⟩:(y∈range (fun j=>c j (π y))) :=hy.2.2 ▸ ⟨ym,rfl⟩
    exact (se j cj) ▸ cj
  let p:=π∘g
  have ap:AnalyticAt ℂ p v:=(an _).comp ag
  have hg:g=ᶠ[𝓝 v]c i∘p:=(ag.continuousAt.tendsto.eventually read).and inside |>.mono (fun _ hy=>(hy.1 hy.2).symm)
  have chain:fderiv ℂ g v=(fderiv ℂ (c i) (p v)).comp (fderiv ℂ p v):=hg.fderiv_eq.trans (fderiv_comp v (ft.1 i).differentiableAt ap.differentiableAt)
  have ip:Function.Injective (fderiv ℂ p v):=by
    intro x y e;apply dg;rw [chain,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,e]
  obtain ⟨w,aw,left,right⟩:=analytic_inverse_germ ap ip
  let s:=w∘π
  have sv:s t=v:=left.self_of_nhds
  have ca:ContinuousAt w (π t):=aw.continuousAt
  have cs:ContinuousAt s t:=ca.comp (an t).continuousAt
  refine ⟨s,cs,sv,?_⟩
  have rt:∀ᶠy in 𝓝 t,p (s y)=π y:=(an t).continuousAt.tendsto.eventually right
  filter_upwards [(sv ▸ cs.tendsto).eventually hg,rt,read] with y eq e hr sy
  change g (s y)=y;rw [eq];change c i (p (s y))=y;rw [e];exact hr sy
end EAC.ResultI.Phase15
end

