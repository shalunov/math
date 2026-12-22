module
public import StrictFirstPhysicalTangent16
public import WeightedLeafActualFuture16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Freeze15.Rows
variable {n k:ℕ}{V:Set (Point n)}
def regRow (S:Set (Vec n)):Row n→+Polynomial (CoordRing S) where
  toFun r:=C (Ideal.Quotient.mk (coordIdeal S) (rowPolynomial r))
  map_zero':=by simp [rowPolynomial]
  map_add' r s:=by simp [rowPolynomial,Pi.add_apply,add_mul,Finset.sum_add_distrib]
theorem source_row (S:Set (Vec n))[(coordIdeal S).IsPrime](r:Row n):physicalMap (CoordRing S) (regRow S r)=sliceRow S r:=by
  change (algebraMap (Polynomial (CF (CoordRing S))) _) (Polynomial.map (algebraMap (CoordRing S) (CF (CoordRing S))) (C _))=_
  rw [Polynomial.map_C];rfl
def arcChar {w:WeightedContact V}{c:ℂ}{z:Vec 3}(p:PlaneArc w c z)(B:Rows k n):Multiplicative (Row k)→*Mero.M where
  toFun a:=arcExp p.η p.hol (regRow (addClosure V) (rowBlock B a.toAdd))
  map_one':=by
    apply Subtype.ext;apply Mero.eq_germ.mpr
    exact .of_forall fun t=>by change Complex.exp (p.η t (regRow _ (rowBlock B 0)))=1;simp only [map_zero,Complex.exp_zero]
  map_mul' a b:=by
    apply Subtype.ext;apply Mero.eq_germ.mpr
    exact .of_forall fun t=>by
      change Complex.exp (p.η t ((regRow _) (rowBlock B (a.toAdd+b.toAdd))))=Complex.exp (p.η t ((regRow _) (rowBlock B a.toAdd)))*Complex.exp (p.η t ((regRow _) (rowBlock B b.toAdd)))
      rw [map_add,map_add,map_add,Complex.exp_add]
theorem tag_physical {w:WeightedContact V}{c:ℂ}{z:Vec 3}(p:PlaneArc w c z)(B:Rows k n)(r:Row k):
    (fun t=>Complex.exp (p.η t ((regRow _) (rowBlock B r))))=ᶠ[𝓝 (0:ℂ)]
    fun t=>Complex.exp (EAC.lin (rowBlock B r) (jointPhysical w (line c z t))):=by
  filter_upwards [p.physical] with t h
  obtain ⟨mem,eq⟩:=h;rw [eq];congr 1
  change pointTime _ _ mem _ (C (Ideal.Quotient.mk _ (rowPolynomial _)))=_
  rw [pointTime_C];change MvPolynomial.aeval _ (rowPolynomial _)=_;rw [MvPolynomial.aeval_eq_eval,eval_row]
end EAC.ResultI.Weighted15.Leaf16.First
end
