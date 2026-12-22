module
public import WeightedTransportTrace15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {e n:ℕ} {S T:Set (Vec n)} {π ρ:Vec n→Vec e}

/-- Change-of-variables for the intrinsic finite-projection coefficient,
including arbitrary unequal coordinate dilations of source and base. -/
theorem cycleCoeff_covariance (X:Vec n≃L[ℂ]Vec n) (U:Vec e≃L[ℂ]Vec e) (V W:Vec e→L[ℂ]Vec e)
    (mem:∀x,X x∈T↔x∈S) (sq:∀x∈S,ρ (X x)=U (π x))
    (p p' q q':Fin e→Normal14.BP n) (ψ:Vec n→ℂ)
    (hp:∀x:Vec n,(fun i=>eval (X x) (p' i))=V (fun i=>eval x (p i)))
    (hq:∀x:Vec n,(fun i=>eval (X x) (q' i))=W (fun i=>eval x (q i))):
    cycleCoeff T ρ p' q' ψ=(V.det*conj W.det)*cycleCoeff S π p q (ψ∘X):=by
  let H:=frameTrace T ρ (coeffForm ψ p' q')
  let D:=U.toContinuousLinearMap.restrictScalars ℝ
  have dre (x:Vec e):HasFDerivAt (⇑U) D x:=U.toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ
  have jc:|(D.det)|=‖U.toContinuousLinearMap.det‖^2:=by
    change |LinearMap.det (U.toContinuousLinearMap.toLinearMap.restrictScalars ℝ)|=_
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq,abs_of_nonneg (sq_nonneg _)]
  have changeV:=integral_image_eq_integral_abs_det_fderiv_smul volume (s:=(univ:Set (Vec e))) MeasurableSet.univ
    (fun u _=>(dre u).hasFDerivWithinAt) U.injective.injOn H
  simp only [image_univ,U.surjective.range_eq,setIntegral_univ] at changeV
  unfold cycleCoeff;rw [←integral_const_mul]
  refine changeV.trans (integral_congr_ae (ae_of_all _ fun u=>?_))
  change |D.det| • H (U u)=_
  rw [jc,Complex.real_smul,Complex.ofReal_pow,←Complex.mul_conj']
  exact trace_covariance X U V W mem sq p p' q q' ψ hp hq u
end EAC.ResultI.Weighted15
end
