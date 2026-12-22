module
public import StrictFourParts16
public import WeightedExactZeroWall15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15
variable {n:ℕ}
def fourTime (S:Set (Vec (n+1)))(π:Vec (n+1)→Vec 3)(F:FourField (n+1))(h:Vec (n+1)→ℂ):ℂ:=
  ∑b,∑l,∑a,∑k,cycleCoeff S π (triBank 0 k a) (triBank 0 l b) (fun y=>h y*F k a l b y)
theorem four_abs_identity {S:Set (Vec (n+1))}(pr:ClosedPrime S)(up:¬AtLeast S id 4)
    {π:Vec (n+1)→Vec 3}(cl:CycleClosed S π){F:FourField (n+1)}(bc:BiClosed F)
    (f:Vec (n+1)→ℂ)(fs:Smooth f)(fc:HasCompactSupport f){q:ℝ}(qp:0<q):
    fourHessian S π F (absWall q) f=(1/2:ℂ)*fourTime S π F (fun y=>(thinKernel absKernel q (timeIm y):ℂ)*f y):=by
  rw [←four_parts pr up cl bc _ _ fs (absWall_smooth q) fc]
  let M:=fun b l a k=>cycleCoeff S π (triBank 0 k a) (triBank 0 l b)
     (fun y=>(thinKernel absKernel q (timeIm y):ℂ)*f y*F k a l b y)
  have inner (b l j a k:Fin (n+1)):(∑i,cycleCoeff S π (triBank i k a) (triBank j l b)
     (fun y=>leviCoeff i j (absWall q) y*f y*F k a l b y))=
     if j=0 then (1/2:ℂ)*M b l a k else 0:=by
    by_cases hj:j=0
    · subst j;rw [if_pos rfl,Finset.sum_eq_single 0]
      · rw [←cycleCoeff_const_mul];apply congrArg _;funext y;rw [absWall_coeff qp];simp only [and_self,ite_true];ring
      · intro i _ hi;simp [absWall_coeff qp,hi,cycleCoeff_zero]
      · simp
    · simp [absWall_coeff qp,hj,cycleCoeff_zero]
  unfold fourHessian fourTime
  simp only [Fintype.sum_prod_type,inner,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum,M]
end EAC.ResultI.StrictCone.Newton16
end
