module
public import StrictShellJets16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.Weighted15.Shell16
open StrictCone (axis)
variable {p:ℕ}
def logLinear (L:Vec p→L[ℝ]ℝ):Vec p→ℝ:=Real.log ∘ L
theorem grad_linear_const (L:Vec p→L[ℝ]ℝ)(x:Vec p):gradient L x=gradient L 0:=by
  funext i;rw [grad_at L.hasFDerivAt,grad_at L.hasFDerivAt]
theorem grad_log (L:Vec p→L[ℝ]ℝ){x:Vec p}(h:L x≠0):gradient (logLinear L) x=((L x:ℂ)⁻¹) • gradient L 0:=by
  rw [logLinear,grad_comp (Real.hasDerivAt_log h).differentiableAt L.differentiableAt,Real.deriv_log,Complex.ofReal_inv,grad_linear_const]
theorem levi_log (L:Vec p→L[ℝ]ℝ){x:Vec p}(h:L x≠0)(i j:Fin p):
    leviCoeff i j (lift (logLinear L)) x= -(gradient (logLinear L) x i*conj (gradient (logLinear L) x j)):=by
  let q:=conj (gradient L 0 j)
  let r:=fun u:ℝ=>u⁻¹
  have near:db j (lift (logLinear L))=ᶠ[𝓝 x] fun y=>lift (r ∘ L) y*q:=by
    filter_upwards [L.continuous.continuousAt.eventually_ne h] with y hy
    rw [bar_real]; change conj (gradient (logLinear L) y j)=_; rw [grad_log L hy];simp [q,r,lift]
  have d:dz i (db j (lift (logLinear L))) x=dz i (fun y=>lift (r ∘ L) y*q) x:=by
    rw [dz_eq,dz_eq];unfold StrictCone.dZ;rw [near.fderiv_eq]
  have rd:DifferentiableAt ℝ (lift (r ∘ L)) x:=Complex.ofRealCLM.differentiableAt.comp x ((hasDerivAt_inv h).differentiableAt.comp x L.differentiableAt)
  have mul:dz i (fun y=>lift (r ∘ L) y*q) x=gradient (r ∘ L) x i*q:=by
    rw [dz_eq];have z:=StrictCone.dZ_mul (g:=fun _=>q) (axis i) rd (differentiableAt_const q)
    simpa only [StrictCone.dZ,fderiv_fun_const, Pi.zero_apply, fderiv_const,ContinuousLinearMap.zero_apply,mul_zero,sub_zero,zero_div,add_zero,gradient,dz_eq] using z
  rw [leviCoeff,d,mul,grad_comp (hasDerivAt_inv h).differentiableAt L.differentiableAt,grad_log L h,grad_linear_const]
  simp only [q,r,deriv_inv,Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_pow,Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,Complex.conj_ofReal];ring
theorem levi_log_pair (M:Fin p→Fin p→Vec p→ℂ)(L:Vec p→L[ℝ]ℝ){x:Vec p}(h:L x≠0):
   shellLevi M (logLinear L) x = -HermitianPair M (logLinear L) (logLinear L) x:=by
  simp only [shellLevi,HermitianPair,rowForm,levi_log L h,neg_mul,Finset.sum_neg_distrib,Complex.neg_re]
end EAC.ResultI.Weighted15.Shell16
end
