module
public import WeightedAverageProjection16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Divisor16
def pencil (p:Plane)(l:ℂ)(z:Plane):ℂ:=(z.1-p.1)+l*(z.2-p.2)
def speed (φ:ℂ→Plane)(z:ℂ):ℝ:=‖deriv φ z‖
theorem pencil_deriv (p:Plane)(l:ℂ){φ:ℂ→Plane}{z:ℂ}(a:DifferentiableAt ℂ φ z):
    deriv (pencil p l ∘ φ) z=(deriv φ z).1+l*(deriv φ z).2:=by
  let d:=a.hasDerivAt
  have df:HasDerivAt (fun u=>(φ u).1) (deriv φ z).1 z:=(ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z d
  have ds:HasDerivAt (fun u=>(φ u).2) (deriv φ z).2 z:=(ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z d
  exact ((df.sub_const p.1).add ((ds.sub_const p.2).const_mul l)).deriv
theorem real_speed (φ:ℂ→Plane){z:ℂ}(a:DifferentiableAt ℂ φ z)(u:ℂ):
    fderiv ℝ φ z u=u • deriv φ z:=by
  have fd:HasFDerivAt φ ((ContinuousLinearMap.smulRight (1:ℂ→L[ℂ]ℂ) (deriv φ z)).restrictScalars ℝ) z:=a.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [fd.fderiv];rfl
theorem gradient_projection (p:Plane){l:ℂ}(lb:‖l‖≤1){φ:ℂ→Plane}{z:ℂ}(a:DifferentiableAt ℂ φ z)
    {χ:Plane→ℝ}(c:DifferentiableAt ℝ χ (φ z)):
    |testFlux (χ ∘ φ) (pencil p l ∘ φ) z|≤
      (2*‖fderiv ℝ χ (φ z)‖*(speed φ z)^2)*‖pencil p l (φ z)‖⁻¹:=by
  let s:=deriv φ z
  have ds:‖deriv (pencil p l ∘ φ) z‖≤2*‖s‖:=by
    rw [pencil_deriv _ _ a]
    calc
      _≤‖s.1‖+‖l‖*‖s.2‖:=by simpa only [norm_mul] using norm_add_le s.1 (l*s.2)
      _≤‖s‖+‖s‖:=add_le_add (le_max_left ..) ((mul_le_of_le_one_left (norm_nonneg _) lb).trans (le_max_right ..))
      _=_:=by ring
  let u:=conj (logDeriv (pencil p l ∘ φ) z)
  have du:‖u‖≤2*‖s‖*‖pencil p l (φ z)‖⁻¹:=by
    change ‖conj (logDeriv (pencil p l ∘ φ) z)‖≤_
    rw [Complex.norm_conj,logDeriv_apply,norm_div,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ds (inv_nonneg.mpr (norm_nonneg _))
  rw [testFlux,fderiv_comp z c (a.restrictScalars ℝ),ContinuousLinearMap.comp_apply,real_speed φ a]
  calc
    _≤‖fderiv ℝ χ (φ z)‖*‖u • s‖:=(fderiv ℝ χ (φ z)).le_opNorm _
    _≤‖fderiv ℝ χ (φ z)‖*((2*‖s‖*‖pencil p l (φ z)‖⁻¹)*‖s‖):=by
      rw [norm_smul];gcongr
    _=_:=by dsimp [speed,s];ring
/-- Average flux cost off the centre. No uniform transversality of a chosen
projection and no bound on the curve's degree or curvature is required. -/
theorem average_flux (p:Plane){φ:ℂ→Plane}{z:ℂ}(a:DifferentiableAt ℂ φ z)
    {χ:Plane→ℝ}(c:DifferentiableAt ℝ χ (φ z))(non:φ z≠p):
    ENNReal.ofReal ‖φ z-p‖*(∫⁻l in ball (0:ℂ) 1,ENNReal.ofReal |testFlux (χ ∘ φ) (pencil p l ∘ φ) z|)≤
      ENNReal.ofReal (2*‖fderiv ℝ χ (φ z)‖*(speed φ z)^2)*(2*kernelBudget):=by
  let C:=2*‖fderiv ℝ χ (φ z)‖*(speed φ z)^2
  have cp:0≤C:=by dsimp [C];positivity
  have ib:(∫⁻l in ball (0:ℂ) 1,ENNReal.ofReal |testFlux (χ ∘ φ) (pencil p l ∘ φ) z|) ≤
      ENNReal.ofReal C*(∫⁻l in ball (0:ℂ) 1,kernel (pencil p l (φ z))):=by
    rw [←lintegral_const_mul' _ _ (by simp)]
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict measurableSet_ball] with l hl
    rw [kernel,←ENNReal.ofReal_mul cp]
    exact ENNReal.ofReal_le_ofReal (gradient_projection p (le_of_lt (by simpa using hl)) a c)
  have eq:∀l:ℂ,pencil p l (φ z)=(φ z-p).1+l*(φ z-p).2:=fun _=>rfl
  simp_rw [eq] at ib
  calc
    _≤_:=mul_le_mul_right ib _
    _=ENNReal.ofReal C*(ENNReal.ofReal ‖φ z-p‖*(∫⁻l in ball (0:ℂ) 1,kernel ((φ z-p).1+l*(φ z-p).2))):=by ring
    _≤_:=mul_le_mul_right (affine_kernel _ _ (show ((φ z-p).1,(φ z-p).2)≠0 from sub_ne_zero.mpr non)) _
end EAC.ResultI.Weighted15.Divisor16
end
