module
public import WeightedWallCoefficient15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial Matrix
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n r:ℕ}

theorem linear_axis (L:Vec n→L[ℂ]ℂ) (x:Vec n):L x=∑k,L (axis k)*x k:=by
  simpa [linearPoly,eval_X,eval_C] using (linearPoly_eval L x).symm

theorem polyDet_linear_head (L:Vec n→L[ℂ]ℂ) (p:Fin r→MvPolynomial (Fin n) ℂ) (g:Vec (r+1)→Vec n) (u:Vec (r+1)) (ag:AnalyticAt ℂ g u):
    polyDet (Fin.cons (linearPoly L) p) g u=∑k,L (axis k)*polyDet (Fin.cons (X k) p) g u:=by
  let a:=projected p g
  have da: DifferentiableAt ℂ a u:=(projected_analytic p ag).differentiableAt
  let v:=fun j=>fderiv ℂ g u (axis j)
  let b:=fun j:Fin (r+1)=>(-1:ℂ)^j.val*hVolume a u (j.removeNth axis)
  have first (M:Vec n→L[ℂ]ℂ) (f:MvPolynomial (Fin n) ℂ) (ef:∀x,eval x f=M x):
      polyDet (Fin.cons f p) g u=∑j,M (v j)*b j:=by
    change (fderiv ℂ (projected (Fin.cons f p) g) u).det=_
    rw [←hVolume_axis,projected_cons]
    simp only [ef]
    have der:HasFDerivAt (fun y=>M (g y)) (M.comp (fderiv ℂ g u)) u:=M.hasFDerivAt.comp u ag.differentiableAt.hasFDerivAt
    rw [rowHead_volume _ _ der.differentiableAt da,der.fderiv]
    apply Finset.sum_congr rfl;intro j _;dsimp [v,b,a];ring
  rw [first L _ (linearPoly_eval L)]
  have ex (k:Fin n):polyDet (Fin.cons (X k) p) g u=∑j,v j k*b j:=
    first (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) k) _ (fun x=>eval_X k)
  simp_rw [ex];simp only [Finset.mul_sum];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _;rw [linear_axis L,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro k _;ring

/-- Linear row inserted first, while the positive Newton tensor contracts the
second row; both orientation minus signs cancel in a Hermitian coefficient. -/
def residualBank (L:Vec n→L[ℂ]ℂ) (i:Fin n) (p:Fin r→MvPolynomial (Fin n) ℂ):Fin ((r+1)+1)→MvPolynomial (Fin n) ℂ:=
  Fin.cons (linearPoly L) (Fin.cons (X i) p)

theorem residual_sum (L:Vec n→L[ℂ]ℂ) (i:Fin n) (p:Fin r→MvPolynomial (Fin n) ℂ)
    (g:Vec ((r+1)+1)→Vec n) (u:Vec ((r+1)+1)) (ag:AnalyticAt ℂ g u):
    (∑k,L (axis k)*polyDet (doubleBank i k p) g u)= -polyDet (residualBank L i p) g u:=by
  rw [residualBank,polyDet_linear_head _ _ _ _ ag,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro k _
  rw [polyDet_flip k i p g u ag,mul_neg]

theorem residual_pairs (L:Vec n→L[ℂ]ℂ) (i j:Fin n) (p q:Fin r→MvPolynomial (Fin n) ℂ)
    (g:Vec ((r+1)+1)→Vec n) (u:Vec ((r+1)+1)) (ag:AnalyticAt ℂ g u):
    (∑k,∑l,(L (axis k)*conj (L (axis l)))*polyDet (doubleBank i k p) g u*conj (polyDet (doubleBank j l q) g u))=
      polyDet (residualBank L i p) g u*conj (polyDet (residualBank L j q) g u):=by
  have h: (∑k,L (axis k)*polyDet (doubleBank i k p) g u)*conj (∑l,L (axis l)*polyDet (doubleBank j l q) g u)=polyDet (residualBank L i p) g u*conj (polyDet (residualBank L j q) g u):=by
    rw [residual_sum _ _ _ _ _ ag,residual_sum _ _ _ _ _ ag,map_neg,neg_mul_neg]
  rw [←h,map_sum,Finset.sum_mul_sum];apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro l _
  rw [map_mul];ring
end EAC.ResultI.Weighted15.Fan
end
