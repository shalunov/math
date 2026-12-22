module
public import WeightedTransportFrame15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {e n:ℕ} {S T:Set (Vec n)} {π ρ:Vec n→Vec e} {u:Vec e}

theorem polyDet_transport (X:Vec n≃L[ℂ]Vec n) (U:Vec e≃L[ℂ]Vec e) (V:Vec e→L[ℂ]Vec e)
    (p p':Fin e→Normal14.BP n) (cov:∀x:Vec n,(fun i=>eval (X x) (p' i))=V (fun i=>eval x (p i)))
    (g:Vec e→Vec n) (ag:AnalyticAt ℂ g u):
    polyDet p' (fun v=>X (g (U.symm v))) (U u)*U.toContinuousLinearMap.det=V.det*polyDet p g u:=by
  let h:=projected p' (fun v=>X (g (U.symm v)))
  have an:AnalyticAt ℂ h (U u):=by
    apply projected_analytic
    apply (X.toContinuousLinearMap.analyticAt _).comp
    apply AnalyticAt.comp _ (U.symm.toContinuousLinearMap.analyticAt _)
    change AnalyticAt ℂ g (U.symm (U u));rwa [U.symm_apply_apply]
  have eq:h ∘ U=V ∘ projected p g:=by
    funext v;change (fun i=>eval (X (g (U.symm (U v)))) (p' i))=V (fun i=>eval (g v) (p i));rw [U.symm_apply_apply];exact cov _
  have d:=congrArg (fun f:Vec e→Vec e=>(fderiv ℂ f u).det) eq
  rw [fderiv_comp u an.differentiableAt U.toContinuousLinearMap.differentiableAt,
    fderiv_comp u V.differentiableAt (projected_analytic p ag).differentiableAt,
    show fderiv ℂ (⇑U) u=U.toContinuousLinearMap from U.toContinuousLinearMap.fderiv,V.fderiv] at d
  exact (LinearMap.det_comp _ _).symm.trans (d.trans (LinearMap.det_comp _ _))

theorem coeffForm_local (ψ:Vec n→ℂ) (p q:Fin e→Normal14.BP n) (v:Vec e) (f g:Vec e→Vec n)
    (h:f=ᶠ[𝓝 v]g):coeffForm ψ p q f v=coeffForm ψ p q g v:=by
  simp only [coeffForm,h.self_of_nhds,polyDet_local p v f g h,polyDet_local q v f g h]

/-- The complex Jacobians of the specified base projection cancel both
the holomorphic and the antiholomorphic inverse-sheet Jacobian, pointwise. -/
theorem trace_covariance (X:Vec n≃L[ℂ]Vec n) (U:Vec e≃L[ℂ]Vec e) (V W:Vec e→L[ℂ]Vec e)
    (mem:∀x,X x∈T↔x∈S) (sq:∀x∈S,ρ (X x)=U (π x))
    (p p' q q':Fin e→Normal14.BP n) (ψ:Vec n→ℂ)
    (hp:∀x:Vec n,(fun i=>eval (X x) (p' i))=V (fun i=>eval x (p i)))
    (hq:∀x:Vec n,(fun i=>eval (X x) (q' i))=W (fun i=>eval x (q i))) (u:Vec e):
    (U.toContinuousLinearMap.det*conj U.toContinuousLinearMap.det)*frameTrace T ρ (coeffForm ψ p' q') (U u)=
    (V.det*conj W.det)*frameTrace S π (coeffForm (ψ∘X) p q) u:=by
  by_cases ne:Nonempty (FiberFrame S π u)
  · let F:=Classical.choice ne
    rw [frameTrace_eq _ (coeffForm_local ψ p' q') (F.transport X U mem sq),frameTrace_eq _ (coeffForm_local (ψ∘X) p q) F,
      Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    let g:=F.g i
    let k:=fun v=>X (g (U.symm v))
    have a:=F.good.self_of_nhds.1 i
    have pdet:=polyDet_transport X U V p p' hp g a
    have qdet:=congrArg conj (polyDet_transport X U W q q' hq g a)
    simp only [map_mul] at qdet
    change _*(ψ (k (U u))*polyDet p' k (U u)*conj (polyDet q' k (U u)))= _*(ψ (X (g u))*polyDet p g u*conj (polyDet q g u))
    have at0:k (U u)=X (g u):=by simp [k]
    change polyDet p' k (U u)*U.toContinuousLinearMap.det=V.det*polyDet p g u at pdet
    change conj (polyDet q' k (U u))*conj U.toContinuousLinearMap.det=conj W.det*conj (polyDet q g u) at qdet
    rw [at0];linear_combination (norm:=ring_nf) ψ (X (g u))*conj (polyDet q' k (U u))*conj U.toContinuousLinearMap.det*pdet+
      ψ (X (g u))*V.det*polyDet p g u*qdet
  · have ne':=mt (frame_ne_transport X U mem sq).mpr ne
    simp [frameTrace,ne,ne']
end EAC.ResultI.Weighted15
end
