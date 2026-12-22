module
public import ECCountProjectedStrip16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15
variable {m:ℕ}
def crossRead (a b:ℂ→L[ℝ]ℝ):ℝ:=a 1*b Complex.I-a Complex.I*b 1
def realAxis (j:Fin m):Vec m→L[ℝ]ℝ:=Complex.reCLM.comp (ContinuousLinearMap.proj j)
def imagAxis (j:Fin m):Vec m→L[ℝ]ℝ:=Complex.imCLM.comp (ContinuousLinearMap.proj j)
def realPair (f g:ℂ→ℝ)(z:ℂ):ℂ:=⟨f z,g z⟩
theorem det_complex_real (A:ℂ→L[ℝ]ℂ):
    A.det=(A 1).re*(A Complex.I).im-(A Complex.I).re*(A 1).im:=by
  change LinearMap.det A.toLinearMap=_
  rw [←LinearMap.det_toMatrix Complex.basisOneI A.toLinearMap,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem pair_jac {f g:ℂ→ℝ}{v:ℂ}(hf:DifferentiableAt ℝ f v)(hg:DifferentiableAt ℝ g v):
    (fderiv ℝ (realPair f g) v).det=crossRead (fderiv ℝ f v) (fderiv ℝ g v):=by
  let A:=Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have h:HasFDerivAt (realPair f g) (A.comp ((fderiv ℝ f v).prod (fderiv ℝ g v))) v:=
    A.hasFDerivAt.comp v (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  rw [h.fderiv,det_complex_real];rfl

/-- The absolute mixed Jacobian of any differentiable ambient cutoff is
bounded by its true operator norm times the sum of the mixed Jacobians
with each real coordinate. No chart slope or inverse slope enters. -/
theorem cutoff_bound (L:Vec m→L[ℝ]ℝ)(A:ℂ→L[ℝ]Vec m)(b:ℂ→L[ℝ]ℝ):
    |crossRead (L.comp A) b| ≤ ‖L‖ * ∑j:Fin m,
      (|crossRead ((realAxis j).comp A) b|+|crossRead ((imagAxis j).comp A) b|):=by
  classical
  let x:Vec m:=b Complex.I • A 1-b 1 • A Complex.I
  have eq:crossRead (L.comp A) b=L x:=by simp [crossRead,x];ring
  have re(j):crossRead ((realAxis j).comp A) b=(x j).re:=by simp [crossRead,realAxis,x];ring
  have im(j):crossRead ((imagAxis j).comp A) b=(x j).im:=by simp [crossRead,imagAxis,x];ring
  simp_rw [eq,re,im]
  apply (show |L x|≤‖L‖*‖x‖ by simpa [Real.norm_eq_abs] using L.le_opNorm x).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr;intro i
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (Finset.single_le_sum (f:=fun j:Fin m=>|(x j).re|+|(x j).im|) (fun j _=>by positivity) (Finset.mem_univ i))

/-- On any rotated principal-log chart this 1-form is the actual darg g,
i.e. Im(dg/g), including when the original unrotated phase crosses its cut. -/
theorem angle_gradient {g:ℂ→ℂ}{v k:ℂ}(hg:DifferentiableAt ℂ g v)(hk:k*g v∈Complex.slitPlane):
    HasFDerivAt (fun z=>Complex.arg (k*g z))
       (Complex.imCLM.comp (((g v)⁻¹ * deriv g v) • (1:ℂ→L[ℝ]ℂ))) v:=by
  have nz:=Complex.slitPlane_ne_zero hk
  have d:HasDerivAt (fun z=>Complex.log (k*g z)) ((k*g v)⁻¹*(k*deriv g v)) v:=by
    simpa only [Function.comp_def] using (Complex.hasDerivAt_log (z:=k*g v) hk).comp v (hg.hasDerivAt.const_mul k)
  have e:(k*g v)⁻¹*(k*deriv g v)=(g v)⁻¹*deriv g v:=by rw [mul_inv_rev];field_simp [(mul_ne_zero_iff.mp nz).1]
  rw [e] at d
  simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using Complex.imCLM.hasFDerivAt.comp v d.complexToReal_fderiv
end EAC.ResultI.Weighted15
end

