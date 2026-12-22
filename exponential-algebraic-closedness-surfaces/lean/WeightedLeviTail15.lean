module
public import WeightedCoeffTail15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n:ℕ}

theorem levi_tail_expand {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 4) (π:Vec n→Vec 3)
    (L M:Vec n→L[ℂ]ℂ) (f H G:Vec n→ℂ) (fc:Continuous f) (ff:HasCompactSupport f) (hs:Smooth H) (gs:Smooth G):
    leviAction S π (fun _:Fin 1=>linearPoly L) (fun _:Fin 1=>linearPoly M) f H G=
      ∑i,∑j,(L (axis i)*conj (M (axis j)))*leviAction S π (fun _:Fin 1=>X i) (fun _:Fin 1=>X j) f H G:=by
  let T:=Fin n×Fin n×Fin n×Fin n
  let bank:=fun (i k:Fin n) (p:Normal14.BP n)=>triplePoly (X i) (X k) p
  let U:=fun (t:T) x=>leviCoeff t.2.2.2 t.2.1 H x*f x*leviCoeff t.2.2.1 t.1 G x
  let V:=fun (t:T) (p q:Normal14.BP n)=>cycleCoeff S π (bank t.2.2.2 t.2.2.1 p) (bank t.2.1 t.1 q) (U t)
  let c:=fun s:Fin n×Fin n=>L (axis s.1)*conj (M (axis s.2))
  have exp (t:T):V t (linearPoly L) (linearPoly M)=∑s:Fin n×Fin n,c s*V t (X s.1) (X s.2):=by
    simpa only [V,bank,Fintype.sum_prod_type,c] using coeff_tail_expand pr up π (X t.2.2.2) (X t.2.2.1) (X t.2.1) (X t.1) L M (U t)
      ((((leviCoeff_smooth _ _ hs).continuous).mul fc).mul ((leviCoeff_smooth _ _ gs).continuous)) ff.mul_left.mul_right
  have rep (p q:Normal14.BP n):leviAction S π (fun _:Fin 1=>p) (fun _:Fin 1=>q) f H G=∑t:T,V t p q:=by
    simp only [T,Fintype.sum_prod_type,V,U,bank,triplePoly,leviAction,doubleBank]
  simp_rw [rep,exp]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type,c,Finset.mul_sum]

end EAC.ResultI.Weighted15.Fan
end
