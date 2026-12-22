module
public import WeightedPhysicalLevi16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Divisor16
abbrev SurfaceDensity:=PhysPlane→PhysPlane→ℝ
def AreaWeight (L:SurfaceDensity):Prop:=∀q v (a:ℂ),L q (a • v)=‖a‖^2*L q v
def ambientFlux (χ:PhysPlane→ℝ)(G:PhysPlane→ℂ)(q v:PhysPlane):ℝ:=
    fderiv ℝ χ q (conj ((fderiv ℂ G q v)/G q) • v)
theorem flux_weight (χ:PhysPlane→ℝ)(G:PhysPlane→ℂ):AreaWeight (ambientFlux χ G):=by
  intro q v a
  have eq:conj (((fderiv ℂ G q) (a • v))/G q) • (a • v)=(‖a‖^2:ℝ) • (conj ((fderiv ℂ G q v)/G q) • v):=by
    rw [map_smul,smul_eq_mul,mul_div_assoc,map_mul,smul_smul,←Complex.coe_smul,smul_smul]
    congr 1;rw [Complex.ofReal_pow,←Complex.conj_mul' a];ring
  rw [ambientFlux,ambientFlux,eq,map_smul];rfl
theorem true_flux {χ:PhysPlane→ℝ}{G:PhysPlane→ℂ}{φ:ℂ→PhysPlane}{z:ℂ}
    (an:AnalyticAt ℂ φ z)(ch:DifferentiableAt ℝ χ (φ z))(g:DifferentiableAt ℂ G (φ z)):
    testFlux (χ∘φ) (G∘φ) z=ambientFlux χ G (φ z) (deriv φ z):=by
  have eq:deriv (G∘φ) z=(fderiv ℂ G (φ z)) (deriv φ z):=(g.hasFDerivAt.comp_hasDerivAt z an.differentiableAt.hasDerivAt).deriv
  rw [testFlux,logDeriv_apply,eq,fderiv_comp z ch (an.differentiableAt.restrictScalars ℝ),
    ContinuousLinearMap.comp_apply,real_tangent an.differentiableAt];rfl
theorem split_smul (a:ℂ)(v:PhysPlane):a • v=a.re • v+a.im • (I • v):=by
  nth_rw 1 [←a.re_add_im];rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
theorem levi_weight (χ:PhysPlane→ℝ):AreaWeight (curveLevi χ):=by
  intro q v a
  have i2:I • (a • v)=(-a.im) • v+a.re • (I • v):=by rw [smul_smul,split_smul];simp
  unfold curveLevi
  rw [i2,split_smul a v]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ←Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
theorem area_weight:AreaWeight (fun _ v=>‖v‖^2):=by intro q v a;change ‖a • v‖^2=_;rw [norm_smul,mul_pow]
theorem mul_weight {L:SurfaceDensity}(wt:AreaWeight L)(g:PhysPlane→ℝ):AreaWeight (fun q v=>g q*L q v):=by intro q v a;change g q*L q (a • v)=_;rw [wt];ring
theorem abs_weight {L:SurfaceDensity}(wt:AreaWeight L):AreaWeight (fun q v=>|L q v|):=by intro q v a;change |L q (a • v)|=_;rw [wt,abs_mul,abs_of_nonneg (sq_nonneg _)]
end EAC.ResultI.Weighted15.Divisor16
end
