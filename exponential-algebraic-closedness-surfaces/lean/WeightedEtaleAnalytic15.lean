module
public import WeightedPresentationPlace15
@[expose] public section
noncomputable section
open Set Filter Topology Algebra MvPolynomial
namespace EAC.ResultI.Weighted15

/-- The ordinary complex analytic consequence of algebraic étaleness.
Given an analytic motion of all coefficients and ANY specified complex
place above its center, the lifted place passes through that exact point.
Every regular function on the total ring is holomorphic along the lift. -/
theorem analytic_etale_places {B A E:Type} [CommRing B] [CommRing A]
    [Algebra B A] [Algebra.Etale B A] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (a:E) (β:E→(B→+*ℂ))
    (ba:∀b,AnalyticAt ℂ (fun u=>β u b) a) (τ:A→+*ℂ) (over:β a=τ.comp (algebraMap B A)) :
    ∃ω:E→A→+*ℂ, ω a=τ ∧ (∀s,AnalyticAt ℂ (fun u=>ω u s) a) ∧
      ∀ᶠ u in 𝓝 a,(ω u).comp (algebraMap B A)=β u := by
  classical
  obtain ⟨ι,fi,P,pid⟩:=square_presentation (B:=B) (A:=A)
  let y:=τ∘P.val
  let G:E×(ι→ℂ)→(ι→ℂ):=fun u i=>eval₂Hom (β u.1) u.2 (P.relation i)
  have an:AnalyticAt ℂ G (a,y):=by
    apply analyticAt_pi_iff.mpr
    intro i
    exact eval_analytic_family (fun u:E×(ι→ℂ)=>β u.1) Prod.snd _ (fun b=>(ba b).comp (g:=fun v:E=>β v b) (f:=fun w:E×(ι→ℂ)=>w.1) (x:=(a,y)) analyticAt_fst)
      (fun j=>((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:ι=>ℂ) j).comp (ContinuousLinearMap.snd ℂ E (ι→ℂ))).analyticAt (a,y)) _
  have zero:G (a,y)=0:=by
    funext i
    change eval₂Hom (β a) y (P.relation i)=0
    rw [over,specialization_at_solution,P.algebraMap_apply,P.aeval_val_relation,map_zero]
  have reg:Function.Injective (fderiv ℂ (fun z=>G (a,z)) y):=by
    change Function.Injective (fderiv ℂ (fun z i=>eval₂Hom (β a) z (P.relation i)) y)
    rw [over];exact presentation_jacobian_regular P pid τ
  obtain ⟨g,ag,base,roots,_⟩:=analytic_square_implicit an zero reg
  let good (u:E):Prop:=G (u,g u)=0
  have sol (u:E) (hu:good u):∃ω:A→+*ℂ,ω.comp (algebraMap B A)=β u ∧
      (∀s,ω s=eval₂Hom (β u) (g u) (P.σ s)) ∧ ∀i,ω (P.val i)=g u i:=
    place_of_solution P.toPresentation (β u) (g u) (fun j=>congrFun hu j)
  let ω (u:E):A→+*ℂ:=if hu:good u then (sol u hu).choose else τ
  have spec (u:E) (hu:good u):(ω u).comp (algebraMap B A)=β u ∧
      (∀s,ω u s=eval₂Hom (β u) (g u) (P.σ s)) ∧ ∀i,ω u (P.val i)=g u i:=by
    dsimp only [ω];rw [dif_pos hu];exact (sol u hu).choose_spec
  refine ⟨ω,?_,?_,roots.mono (fun u hu=>(spec u hu).1)⟩
  · ext s
    have h:good a:=by change G (a,g a)=0; rw [base];exact zero
    rw [(spec a h).2.1 s,base,over,specialization_at_solution,P.algebraMap_apply,P.aeval_val_σ]
  · intro s
    have aa:=eval_analytic_family β g a ba (analyticAt_pi_iff.mp ag) (P.σ s)
    exact aa.congr (roots.mono (fun u hu=>((spec u hu).2.1 s).symm))
end EAC.ResultI.Weighted15
end
