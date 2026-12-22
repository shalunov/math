module
public import StrictShellRealZero16
public import WeightedFlatDirections15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate
namespace EAC.ResultI.Weighted15.Shell16
open StrictCone (axis dZ dZ_conj_holo realLogPrimitive wirtinger_log_abs_sq)
variable {m n:ℕ}
theorem log_pencil_grad {f:Vec m→ℂ}{x:Vec m}(hf:DifferentiableAt ℂ f x)(nz:f x≠0)(a b:ℝ)(j:Fin m):
    gradient (fun y=>a*Real.log ‖f y‖+b) x j=(a:ℂ)*(fderiv ℂ f x (axis j)/f x/2):=by
  let L:=fderiv ℝ (fun y=>Real.log ‖f y‖) x
  have h:HasFDerivAt (fun y=>Real.log ‖f y‖) L x:=(realLogPrimitive f x hf nz).differentiableAt.hasFDerivAt
  have k:=wirtinger_log_abs_sq f x (axis j) hf nz
  rw [grad_at ((h.const_mul a).add_const b)]
  change ((a*(L (axis j)):ℝ)-Complex.I*(a*(L (Complex.I • axis j)):ℝ))/2=_
  push_cast;dsimp only [L];linear_combination (norm:=ring_nf) (a:ℂ)/2*k
theorem log_pencil_levi {s:Vec m→ℝ}{f:Vec m→ℂ}{x:Vec m}(a b:ℝ)
    (hf:AnalyticAt ℂ f x)(nz:f x≠0)(loc:s=ᶠ[𝓝 x] fun y=>a*Real.log ‖f y‖+b)(i j:Fin m):leviCoeff i j (lift s) x=0:=by
  let h:=fun y=>(a:ℂ)*(fderiv ℂ f y (axis j)/f y/2)
  have an:AnalyticAt ℂ h x:=analyticAt_const.mul (((((ContinuousLinearMap.apply ℂ ℂ (axis j)).analyticAt _).comp hf.fderiv).div hf nz).div_const)
  have e:db j (lift s)=ᶠ[𝓝 x] fun y=>conj (h y):=by
    filter_upwards [eventually_eventually_nhds.mpr loc,hf.eventually_analyticAt,hf.continuousAt.tendsto.eventually_ne nz] with y yl hy yn
    have eq:lift s=ᶠ[𝓝 y]lift (fun p=>a*Real.log ‖f p‖+b):=yl.mono fun p hp=>congrArg Complex.ofReal hp
    have ge:gradient s y j=gradient (fun p=>a*Real.log ‖f p‖+b) y j:=by rw [gradient,gradient,dz_eq,dz_eq];simp only [dZ,eq.fderiv_eq]
    rw [bar_real];change conj (gradient s y j)=_;rw [ge,log_pencil_grad hy.differentiableAt yn]
  rw [leviCoeff,dz_eq];exact (show dZ _ x (axis i)=dZ (fun y=>conj (h y)) x (axis i) by simp [dZ,e.fderiv_eq]).trans (dZ_conj_holo _ an.differentiableAt)
theorem flat_contraction (M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(e:Fin n→ℕ)(p:ℂ){ε:ℝ}(ep:0<ε)(a L:ℕ)(shift:ℝ)
    {x:Vec (n+1)}(nz:tailVec x≠0)(hi:2*ε<radialRatio e p (tailVec x)):
    shellLevi M (spatialRadius e p ε a L shift) x=0:=by
  let f:Vec (n+1)→ℂ:=homogeneousPencil e p ∘ tailVec
  have pn:f x≠0:=by intro no;change homogeneousPencil e p (tailVec x)=0 at no;simp [radialRatio,no] at hi;linarith
  have loc:spatialRadius e p ε a L shift=ᶠ[𝓝 x] fun y=>(a:ℝ)/L*Real.log ‖f y‖+shift:=by
    have t:=(flat_radius_local e p ep a L nz hi).comp_tendsto (tail_analytic x).continuousAt.tendsto
    exact t.mono fun y hy=>congrArg (·+shift) hy
  have z:=log_pencil_levi ((a:ℝ)/L) shift ((pencil_analytic e p _).comp (tail_analytic x)) pn loc
  simp [shellLevi,z]
end EAC.ResultI.Weighted15.Shell16
end
