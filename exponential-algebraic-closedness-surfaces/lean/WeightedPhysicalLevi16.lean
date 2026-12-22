module
public import WeightedCanonicalTruncation16
public import WeightedFluxOverlap16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
theorem real_tangent {φ:ℂ→E}{z:ℂ}(a:DifferentiableAt ℂ φ z)(v:ℂ):
    fderiv ℝ φ z v=v • deriv φ z:=by
  have fd:HasFDerivAt φ ((ContinuousLinearMap.smulRight (1:ℂ→L[ℂ]ℂ) (deriv φ z)).restrictScalars ℝ) z:=a.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [fd.fderiv];rfl
def curveLevi (χ:E→ℝ)(q v:E):ℝ:=
  fderiv ℝ (fderiv ℝ χ) q v v+fderiv ℝ (fderiv ℝ χ) q (I • v) (I • v)
theorem dir2_curve {φ:ℂ→E}{z:ℂ}(a:AnalyticAt ℂ φ z){χ:E→ℝ}(sc:ContDiff ℝ 2 χ)(v:ℂ):
    dir (dir (χ∘φ) v) v z=
      (fderiv ℝ χ (φ z)) ((v*v) • deriv (deriv φ) z)+
      fderiv ℝ (fderiv ℝ χ) (φ z) (v • deriv φ z) (v • deriv φ z):=by
  let c:=fun w=>fderiv ℝ χ (φ w);let u:=fun w=>v • deriv φ w
  have ev:dir (χ∘φ) v =ᶠ[𝓝 z] (fun w=>c w (u w)):=by
    filter_upwards [a.eventually_analyticAt] with w aw
    rw [dir,fderiv_comp w (sc.differentiable (by norm_num) (φ w)) (aw.differentiableAt.restrictScalars ℝ),ContinuousLinearMap.comp_apply,real_tangent aw.differentiableAt]
  have d:DifferentiableAt ℝ (fderiv ℝ χ) (φ z):=((sc.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero) _
  have rd:=a.differentiableAt.restrictScalars ℝ
  have dc:DifferentiableAt ℝ c z:=d.comp z rd
  have ad:=a.deriv.differentiableAt
  have ud:DifferentiableAt ℝ u z:=(ad.restrictScalars ℝ).const_smul v
  rw [dir,ev.fderiv_eq,fderiv_clm_apply dc ud]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  change (fderiv ℝ χ (φ z)) (fderiv ℝ (fun w=>v • deriv φ w) z v)+
    (fderiv ℝ ((fderiv ℝ χ) ∘ φ) z v) (v • deriv φ z)=_
  rw [fderiv_fun_const_smul (ad.restrictScalars ℝ),fderiv_comp z d rd,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,real_tangent ad,real_tangent a.differentiableAt,smul_smul]
theorem testLap_curve {φ:ℂ→E}{z:ℂ}(a:AnalyticAt ℂ φ z){χ:E→ℝ}(sc:ContDiff ℝ 2 χ):
    testLap (χ∘φ) z=curveLevi χ (φ z) (deriv φ z):=by
  rw [testLap,dir2_curve a sc,dir2_curve a sc,curveLevi]
  simp only [one_mul,one_smul,I_mul_I,neg_smul,map_neg];ring
end EAC.ResultI.Weighted15.Divisor16
end
