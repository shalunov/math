module
public import ECCountArgumentWedge16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15
variable {m:ℕ}
def axisPhase (b:Bool):ℂ:=if b then -Complex.I else 1
def axisCov (j:Fin m)(b:Bool):Vec m→L[ℝ]ℝ:=if b then imagAxis j else realAxis j
theorem axis_read (j:Fin m)(b:Bool)(z:Vec m):(axisPhase b*z j).re=axisCov j b z:=by
  cases b <;> simp [axisCov,axisPhase,imagAxis,realAxis,Complex.mul_re]
theorem angle_pair_chart (j:Fin m)(b:Bool)(k:ℂ)(χ:ℂ→Vec m)(G:ℂ→ℂ):
    (fun z=>anglePair j (axisPhase b) k (χ z) (G z))=realPair (axisCov j b∘χ) (fun z=>Complex.arg (k*G z)):=by
  funext z;unfold anglePair;rw [axis_read];apply Complex.ext <;> simp [realPair]
theorem coord_jet {χ:ℂ→Vec m}{G:ℂ→ℂ}{v k:ℂ}(sc:DifferentiableAt ℝ χ v)(sg:DifferentiableAt ℂ G v)
    (live:k*G v∈Complex.slitPlane)(j:Fin m)(b:Bool):
    (fderiv ℝ (fun z=>anglePair j (axisPhase b) k (χ z) (G z)) v).det=
    crossRead ((axisCov j b).comp (fderiv ℝ χ v))
      (Complex.imCLM.comp (((G v)⁻¹*deriv G v)•(1:ℂ→L[ℝ]ℂ))):=by
  have A:=angle_gradient sg live
  have C:HasFDerivAt (axisCov j b∘χ) ((axisCov j b).comp (fderiv ℝ χ v)) v:=(axisCov j b).hasFDerivAt.comp v sc.hasFDerivAt
  rw [angle_pair_chart,pair_jac C.differentiableAt A.differentiableAt,C.fderiv,A.fderiv]
def angleDensity (L:Vec m→L[ℝ]ℝ)(χ:ℂ→Vec m)(G:ℂ→ℂ)(z:ℂ):ℝ:=
  |crossRead (L.comp (fderiv ℝ χ z)) (Complex.imCLM.comp (((G z)⁻¹*deriv G z)•(1:ℂ→L[ℝ]ℂ)))|
theorem angle_density_bound (L:Vec m→L[ℝ]ℝ){χ:ℂ→Vec m}{G:ℂ→ℂ}{v k:ℂ}(sc:DifferentiableAt ℝ χ v)(sg:DifferentiableAt ℂ G v)
    (live:k*G v∈Complex.slitPlane):
    angleDensity L χ G v ≤ ‖L‖ * ∑j:Fin m,∑b:Bool,
      |(fderiv ℝ (fun z=>anglePair j (axisPhase b) k (χ z) (G z)) v).det|:=by
  simp_rw [coord_jet sc sg live]
  simpa only [angleDensity,Fintype.sum_bool,axisCov,Bool.false_eq_true,ite_true,ite_false,add_comm] using
    cutoff_bound L (fderiv ℝ χ v) (Complex.imCLM.comp (((G v)⁻¹*deriv G v)•(1:ℂ→L[ℝ]ℂ)))
end EAC.ResultI.Weighted15
end

