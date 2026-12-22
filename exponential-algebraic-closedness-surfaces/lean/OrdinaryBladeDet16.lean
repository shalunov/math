module
public import OrdinaryGraphStokes16
public import WeightedResidualRows15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan
variable {n:ℕ}
def pairBank (A B:Normal14.BP n)(C:Fin 1→Normal14.BP n):Fin 3→Normal14.BP n:=
  Fin.cons A (Fin.cons B C)
theorem pair_flip (A B:Normal14.BP n)(p:Fin 1→Normal14.BP n)(g:Vec 3→Vec n)(u:Vec 3)(ag:AnalyticAt ℂ g u):
    polyDet (pairBank B A p) g u= -polyDet (pairBank A B p) g u:=by
  let e:Equiv.Perm (Fin 3):=Equiv.swap 0 1
  have flip:pairBank A B p ∘ e=pairBank B A p:=Matrix.cons_cons_comp_swap_zero_one _ _ _
  rw [←flip,polyDet_perm _ _ _ _ ag];simp [e,Equiv.Perm.sign_swap (by decide:(0:Fin 3)≠1)]
def complexBlade (L M:Vec n→L[ℂ]ℂ)(i j:Fin n):ℂ:=
  L (StrictCone.axis i)*M (StrictCone.axis j)-L (StrictCone.axis j)*M (StrictCone.axis i)
theorem pair_expand (L M:Vec n→L[ℂ]ℂ)(p:Fin 1→Normal14.BP n)(g:Vec 3→Vec n)(u:Vec 3)(ag:AnalyticAt ℂ g u):
    (∑i,∑j,L (StrictCone.axis i)*M (StrictCone.axis j)*polyDet (doubleBank i j p) g u)=polyDet (pairBank (linearPoly L) (linearPoly M) p) g u:=by
  have inner (i): (∑j,M (StrictCone.axis j)*polyDet (doubleBank i j p) g u)=polyDet (pairBank (X i) (linearPoly M) p) g u:=by
    have h:=residual_sum M i p g u ag
    exact h.trans (pair_flip (linearPoly M) (X i) p g u ag).symm
  change _=polyDet (Fin.cons (linearPoly L) _) g u
  rw [polyDet_linear_head _ _ _ _ ag];apply Finset.sum_congr rfl;intro i _
  change _=L (StrictCone.axis i)*polyDet (pairBank (X i) (linearPoly M) p) g u
  rw [←inner];simp only [Finset.mul_sum,mul_assoc]
theorem blades_expand (L M:Vec n→L[ℂ]ℂ)(p:Fin 1→Normal14.BP n)(g:Vec 3→Vec n)(u:Vec 3)(ag:AnalyticAt ℂ g u):
    (∑i,∑j,complexBlade L M i j*polyDet (doubleBank i j p) g u)=2*polyDet (pairBank (linearPoly L) (linearPoly M) p) g u:=by
  have ex:=pair_expand L M p g u ag
  simp only [complexBlade,sub_mul,Finset.sum_sub_distrib,ex]
  have sw:(∑i,∑j,L (StrictCone.axis j)*M (StrictCone.axis i)*polyDet (doubleBank i j p) g u)= -polyDet (pairBank (linearPoly L) (linearPoly M) p) g u:=by
    rw [Finset.sum_comm,←ex,←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro i _
    rw [←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro j _
    rw [polyDet_flip i j p g u ag,mul_neg]
  rw [sw];ring
end EAC.ResultI.StrictCone.Newton16
end
