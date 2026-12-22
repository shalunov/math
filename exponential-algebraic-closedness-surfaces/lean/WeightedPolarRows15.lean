module
public import WeightedMeasureBank15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n:ℕ}
def projRow (i:Fin n):Vec n→L[ℂ]ℂ:=ContinuousLinearMap.proj i
def pairRow (i j:Fin n) (c:ℂ):Vec n→L[ℂ]ℂ:=projRow i+c • projRow j

theorem proj_axis_eq (i k:Fin n):projRow i (axis k)=if k=i then 1 else 0:=by
  change (axis k :Vec n) i=_;by_cases h:k=i <;>simp [h,StrictCone.axis,Pi.single_apply,eq_comm]

theorem eval_pair_sum (i j:Fin n) (c:ℂ) (g:Fin n→ℂ): (∑k,pairRow i j c (axis k)*g k)=g i+c*g j:=by
  simp only [pairRow,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,proj_axis_eq,add_mul,Finset.sum_add_distrib]
  simp [ite_mul,mul_ite,Finset.sum_ite_eq',mul_assoc]

theorem conj_pair_sum (i j:Fin n) (c:ℂ) (g:Fin n→ℂ): (∑k,conj (pairRow i j c (axis k))*g k)=g i+conj c*g j:=by
  have e:=congrArg conj (eval_pair_sum i j c (fun k=>conj (g k)))
  simpa only [map_sum,map_mul,map_add,Complex.conj_conj] using e

theorem hermitian_pair_sum (i j:Fin n) (c:ℂ) (G:Fin n→Fin n→ℂ):
    (∑k,∑l,(pairRow i j c (axis k)*conj (pairRow i j c (axis l)))*G k l)=
      G i i+conj c*G i j+c*G j i+(c*conj c)*G j j:=by
  simp only [mul_assoc,←Finset.mul_sum,conj_pair_sum,eval_pair_sum];ring
end EAC.ResultI.Weighted15.Fan
end
