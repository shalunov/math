module
public import WeightedThirdCoefficients15
public import WeightedAbsApprox15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.Weighted15
open StrictCone (axis)
variable {n:ℕ}

def timeIm:Vec (n+1)→L[ℝ]ℝ:=Complex.imCLM.comp (ContinuousLinearMap.proj 0)
def absWall (q:ℝ) (y:Vec (n+1)):ℂ:=(absApprox q (timeIm y):ℝ)
theorem absWall_smooth (q:ℝ):Smooth (absWall (n:=n) q):=Complex.ofRealCLM.contDiff.comp ((absApprox_smooth q).comp timeIm.contDiff)

theorem abs_second (L:Vec n→L[ℝ]ℝ) {q:ℝ} (qp:0<q) (x u v:Vec n):
    Fan.second (absApprox q ∘ L) x u v=2*thinKernel absKernel q (L x)*L u*L v:=by
  have d (y):HasFDerivAt (absApprox q ∘ L) (wallSlope (L y/q) • L) y:=(absApprox_grad qp (L y)).comp_hasFDerivAt y L.hasFDerivAt
  have e:(fun y=>fderiv ℝ (absApprox q ∘ L) y v)=fun y=>L v*wallSlope (L y/q):=by
    funext y;rw [(d y).fderiv];simp [mul_comm]
  rw [Fan.second,e]
  have der:=((absApprox_hess qp (L x)).comp_hasFDerivAt x L.hasFDerivAt).const_mul (L v)
  change fderiv ℝ (fun y=>L v*(((fun z=>wallSlope (z/q)) ∘ L) y)) x u=_
  rw [der.fderiv];simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,thinKernel];ring

theorem absWall_coeff {q:ℝ} (qp:0<q) (i j:Fin (n+1)) (x:Vec (n+1)):
    leviCoeff i j (absWall q) x=if i=0 ∧ j=0 then (thinKernel absKernel q (timeIm x):ℂ)/2 else 0:=by
  have eq:=real_leviCoeff i j (absApprox q∘timeIm) ((absApprox_smooth q).comp timeIm.contDiff) x
  change 4*leviCoeff i j (absWall q) x=_ at eq
  rw [Fan.levi4] at eq;simp only [abs_second _ qp] at eq
  have a (i:Fin (n+1)):timeIm (axis i)=0:=by
    change (axis i (0:Fin (n+1))).im=0;by_cases h:i=0 <;>simp [StrictCone.axis,Pi.single_apply,h,eq_comm]
  have b (i:Fin (n+1)):timeIm (Complex.I • axis i)=(if i=0 then 1 else 0):=by
    change (Complex.I * axis i (0:Fin (n+1))).im=_;by_cases h:i=0 <;>simp [StrictCone.axis,Pi.single_apply,h,eq_comm]
  simp only [a,b,mul_zero,zero_mul,zero_sub,sub_zero,zero_add,Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_ofNat] at eq
  split_ifs at eq ⊢ <;>simp_all <;>linear_combination eq/4
end EAC.ResultI.Weighted15
end
