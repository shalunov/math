module
public import StrictCompactFlags15
public import StrictResidueDetection15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

def translatedExpo (w:Point n) (s:Vec d→Vec n) (p:Vec d) (t:Vec d) : Vec n :=
  (Mero.moved w (s p) (s t)).2
@[simp] theorem translatedExpo_self (w:Point n) (s:Vec d→Vec n) (p:Vec d) : translatedExpo w s p p=w.2 := by
  ext i;simp [translatedExpo,Mero.moved,expo]

theorem translatedExpo_analytic (w:Point n) (s:Vec d→Vec n) (p:Vec d) (a:AnalyticAt ℂ s p) :
    AnalyticAt ℂ (translatedExpo w s p) p := by
  apply AnalyticAt.pi
  intro i
  have h : AnalyticAt ℂ (fun t=>s t i) p := ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).analyticAt _).comp a
  change AnalyticAt ℂ (fun t=>w.2 i * Complex.exp (s t i - s p i)) p
  exact analyticAt_const.fun_mul (h.fun_sub analyticAt_const).cexp

theorem translatedExpo_volume (P:Matrix (Fin d) (Fin n) ℂ) (w:Point n) (wt:Torus w.2)
    (s:Vec d→Vec n) (p:Vec d) (a:DifferentiableAt ℂ s p) :
    invariantForm P (fun i t=>translatedExpo w s p t i) p axis = (P*(fderiv ℂ s p).toLinearMap.toMatrix').det := by
  have h (i:Fin n) : HasFDerivAt (fun t=>translatedExpo w s p t i)
      (w.2 i • ((ContinuousLinearMap.proj (R:=ℂ) i).comp (fderiv ℂ s p))) p := by
    have e := ((((ContinuousLinearMap.proj (R:=ℂ) i).hasFDerivAt.comp p a.hasFDerivAt).sub_const (s p i)).cexp.const_mul (w.2 i))
    simpa [translatedExpo,Mero.moved,expo] using e
  rw [invariantForm_apply,←Matrix.det_transpose (P*(fderiv ℂ s p).toLinearMap.toMatrix')]
  apply congrArg Matrix.det
  ext i j
  change (∑ k,P j k * (fderiv ℂ (fun t=>translatedExpo w s p t k) p (axis i) / translatedExpo w s p p k)) = _
  simp only [Matrix.transpose_apply,Matrix.mul_apply,LinearMap.toMatrix'_apply]
  apply Finset.sum_congr rfl; intro k _
  rw [(h k).fderiv,translatedExpo_self]
  simp [axis,wt k,mul_div_cancel_left₀,mul_comm]

theorem transfer_at_lift (P:Matrix (Fin d) (Fin n) ℂ) (w:Point n) (wt:Torus w.2)
    (s:Vec d→Vec n) (p:Vec d) (a:AnalyticAt ℂ s p)
    (nz:(P*(fderiv ℂ s p).toLinearMap.toMatrix').det≠0)
    (u:Fin n→Vec d→ℂ) (an:∀i,AnalyticAt ℂ (u i) 0) (un:∀i,u i 0≠0)
    (φ:Vec d→Vec d) (diff:DifferentiableAt ℂ φ p) (origin:φ p=0)
    (eq:∀i,(fun t=>translatedExpo w s p t i)=ᶠ[𝓝 p] u i ∘ φ) :
    ∀ᶠ y in 𝓝 (0:Vec d),invariantForm P u y axis≠0 := by
  apply (analytic_log_coefficient P u axis 0 an un).continuousAt.eventually_ne
  intro zero
  apply nz
  rw [←translatedExpo_volume P w wt s p a.differentiableAt]
  have e : invariantForm P (fun i t=>translatedExpo w s p t i) p axis = invariantForm P (fun i=>u i ∘ φ) p axis := by
    simp only [invariantForm_apply,fun l=>(eq l).eq_of_nhds,fun l=>(eq l).fderiv_eq (𝕜:=ℂ)]
  rw [e,invariantForm_pullback _ _ _ _ _ (fun i=>origin ▸ (an i).differentiableAt) diff,top_form_change,origin,zero,mul_zero]

end EAC.ResultI.StrictCone
end
