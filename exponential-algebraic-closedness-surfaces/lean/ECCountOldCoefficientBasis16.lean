module
public import ECCountAdditiveOldBasis16
public import ECCountTrueConormal16
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Return14 Normal14 StrictCone Freeze15
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def asBase (V:Set (Point n))(c:baseRing q (noneRows n)):CoordRing (addClosure V):=
  aeval (Sum.elim (variableAt (addClosure V)) Fin.elim0) (slotPoly (noneRows n) c)
theorem base_coeff_generic (hq:Generic V q)(A:Rows k n)(c:baseRing q (noneRows n)):
    ((addToOld hq A (asBase V c)).val.val:totalField q)=c.val:=by
  change ((slowField q A).val.comp ((OldRing q A).val.comp (addToOld hq A))) (aeval _ _)=_
  rw [comp_aeval_apply]
  change _=c.val
  have rhs:= (slot_poly (noneRows n) c).choose_spec
  change aeval _ (slotPoly (noneRows n) c)=_ at rhs
  rw [←rhs]
  congr 2
  funext j;rcases j with i|i
  · change ((addToOld hq A (variableAt _ i)).val.val:totalField q)=_
    rw [addToOld_var];rfl
  · exact i.elim0
theorem base_coeff_physical {x:Vec n}(hx:x∈addClosure V)(c:baseRing q (noneRows n)):
    atPoint _ x hx (asBase V c)=eval (EAC.joint (noneRows n) (graph x)) (slotPoly (noneRows n) c):=by
  unfold asBase;rw [comp_aeval_apply,aeval_eq_eval];congr 2;funext j;rcases j with i|i
  · change (aeval x) (X i)=_;rw [aeval_X];rfl
  · exact i.elim0
def asRow (V:Set (Point n))(r:Row n):CoordRing (addClosure V):=∑i,(r i:CoordRing (addClosure V))*variableAt (addClosure V) i
theorem row_generic (hq:Generic V q)(A:Rows k n)(r:Row n):addToOld hq A (asRow V r)=rowSlot q A r:=by
  apply Subtype.ext
  change (OldRing q A).val (addToOld hq A (∑i,_*_))=_
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl;intro i _;rw [map_mul,map_mul,map_intCast,map_intCast,addToOld_var];rfl
theorem row_physical {x:Vec n}(hx:x∈addClosure V)(r:Row n):atPoint _ x hx (asRow V r)=lin r x:=by
  unfold asRow lin;rw [map_sum];apply Finset.sum_congr rfl;intro i _;rw [map_mul,map_intCast]
  change _*(aeval x) (X i)=_;rw [aeval_X]
end EAC.ResultI.Weighted15.Block16
end
