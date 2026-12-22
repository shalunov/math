module
public import WeightedTripleTail15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n:ℕ}

theorem coeff_tail_expand {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 4) (π:Vec n→Vec 3)
    (p q p' q':Normal14.BP n) (L M:Vec n→L[ℂ]ℂ) (h:Vec n→ℂ) (hc:Continuous h) (hh:HasCompactSupport h):
    cycleCoeff S π (triplePoly p q (linearPoly L)) (triplePoly p' q' (linearPoly M)) h=
    ∑i,∑j,(L (axis i)*conj (M (axis j)))*cycleCoeff S π (triplePoly p q (X i)) (triplePoly p' q' (X j)) h:=by
  let c:=fun t:Fin n×Fin n=>L (axis t.1)*conj (M (axis t.2))
  let P:=fun t:Fin n×Fin n=>triplePoly p q (X t.1);let Q:=fun t:Fin n×Fin n=>triplePoly p' q' (X t.2)
  let H:=fun (t:Fin n×Fin n) (x:Vec n)=>c t*h x
  have jet (g:Vec 3→Vec n) (u:Vec 3) (ag:AnalyticAt ℂ g u):
      (∑_:Unit,coeffForm h (triplePoly p q (linearPoly L)) (triplePoly p' q' (linearPoly M)) g u)=
      ∑t,coeffForm (H t) (P t) (Q t) g u:=by
    simp only [Finset.univ_unique,Finset.sum_singleton,coeffForm,triplePoly_tail _ _ _ _ _ ag,map_sum,Finset.sum_mul,Finset.mul_sum,map_mul,Fintype.sum_prod_type,H,c,P,Q]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  have eq:=cycleCoeff_family S pr up π (fun _:Unit=>triplePoly p q (linearPoly L)) (fun _=>triplePoly p' q' (linearPoly M)) (fun _=>h) (fun _=>hc) (fun _=>hh) P Q H (fun _=>continuous_const.mul hc) (fun _=>hh.mul_left) jet
  simpa only [Finset.univ_unique,Finset.sum_singleton,H,cycleCoeff_const_mul,c,P,Q,Fintype.sum_prod_type] using eq

end EAC.ResultI.Weighted15.Fan
end
