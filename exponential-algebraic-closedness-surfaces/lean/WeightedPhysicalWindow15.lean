module
public import WeightedEtaleAnalytic15
public import WeightedCenterEtale15
public import StrictNormalizedCharts15
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial
namespace EAC.ResultI.Weighted15
variable {d:ℕ}

def parameterPlace (u:ℂ×Vec d):ParameterRing d→+*ℂ := eval₂RingHom (MvPolynomial.eval u.2) u.1

theorem analytic_parameter_place (p:ParameterRing d) (u:ℂ×Vec d) :
    AnalyticAt ℂ (fun u=>parameterPlace u p) u := by
  have h:=Normal14.analytic_height p (u.2,u.1)
  have sw:AnalyticAt ℂ (fun v:ℂ×Vec d=>(v.2,v.1)) u:=analyticAt_snd.prod analyticAt_fst
  apply (h.comp (f:=fun v:ℂ×Vec d=>(v.2,v.1)) sw).congr
  exact Filter.Eventually.of_forall (fun v=>(Polynomial.eval₂_eq_eval_map _).symm)

theorem parameter_over {A:Type} [CommRing A] [Algebra ℂ A] (z:Fin d→A) (t:A)
    (τ:A→ₐ[ℂ]ℂ) : parameterPlace (τ t,τ∘z)=τ.toRingHom.comp (parameterMap z t).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro q
    simpa [parameterPlace,parameterMap,MvPolynomial.aeval_eq_eval,Function.comp_def] using (MvPolynomial.comp_aeval_apply z τ q).symm
  · change (eval₂RingHom _ _ X)=τ ((eval₂RingHom _ _ X))
    simp [parameterPlace]

/-- A simultaneous complex window with the physical coordinate t and all
d specified scaled row coordinates exactly prescribed, through any complex
point on the actual nonempty principal open. -/
theorem places_on_window {A:Type} [CommRing A] [Algebra ℂ A] (Q:Ideal A)
    (z:Fin d→A) (t:A) (e:PhysicalEtaleOpen Q z t) :
    ∃f:A,f∉Q ∧ ∀τ:A→ₐ[ℂ]ℂ,τ f≠0 →
      ∃s:(ℂ×Vec d)→A→ℂ, (∀v,s (τ t,τ∘z) v=τ v) ∧
        (∀v,AnalyticAt ℂ (fun w=>s w v) (τ t,τ∘z)) ∧
        ∀ᶠ w in 𝓝 (τ t,τ∘z),∃ω:A→ₐ[ℂ]ℂ, (∀v,ω v=s w v) ∧
          ω t=w.1 ∧ ∀i,ω (z i)=w.2 i := by
  let B:=ParameterRing d
  let F:=parameterMap z t
  letI := F.toRingHom.toAlgebra
  letI:IsScalarTower ℂ B A:=IsScalarTower.of_algebraMap_eq fun c=>(F.commutes c).symm
  obtain ⟨f,hf,et⟩:=e
  refine ⟨f,hf,fun τ ok=>?_⟩
  let S:=Localization.Away f
  let υ:S→+*ℂ:=IsLocalization.Away.lift f (isUnit_iff_ne_zero.mpr ok)
  have υτ:υ.comp (algebraMap A S)=τ.toRingHom:=IsLocalization.Away.lift_comp ..
  let a:ℂ×Vec d:=(τ t,τ∘z)
  have ov:parameterPlace a=υ.comp (algebraMap B S):=by
    rw [IsScalarTower.algebraMap_eq B A S,← RingHom.comp_assoc,υτ]
    exact parameter_over z t τ
  obtain ⟨η,ηa,an,over⟩:=analytic_etale_places a parameterPlace (fun p=>analytic_parameter_place p a) υ ov
  let s (w:ℂ×Vec d) (v:A):ℂ:=η w (algebraMap A S v)
  refine ⟨s,fun v=>?_,fun v=>an _,?_⟩
  · dsimp [s];rw [ηa];exact RingHom.congr_fun υτ v
  filter_upwards [over] with w hw
  let θ: A→+*ℂ:=(η w).comp (algebraMap A S)
  have c:θ.comp F.toRingHom=parameterPlace w:=by
    change (η w).comp ((algebraMap A S).comp (algebraMap B A))=_
    rw [←IsScalarTower.algebraMap_eq B A S,hw]
  have time:=RingHom.congr_fun c (X:B)
  have xi (i:Fin d):=RingHom.congr_fun c (Polynomial.C (MvPolynomial.X i))
  let ω:A→ₐ[ℂ]ℂ:=
    { __ := θ
      commutes' b := by
        have h:=RingHom.congr_fun c (algebraMap ℂ B b)
        change θ (F (algebraMap ℂ B b))=_ at h
        rw [F.commutes] at h
        exact h.trans (by change parameterPlace w (Polynomial.C (MvPolynomial.C b))=b; simp [parameterPlace]) }
  refine ⟨ω,fun _=>rfl,?_,fun i=>?_⟩
  · change θ t=w.1;simpa [parameterMap,F,parameterPlace] using time
  · change θ (z i)=w.2 i;simpa [parameterMap,F,parameterPlace] using xi i
end EAC.ResultI.Weighted15
end
