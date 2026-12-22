module
public import ECCountUniformZeroDepth16
public import ECCountOldCoefficientBasis16
public import StrictPrintedOldPlaces16
public import StrictCodeBadMass16
@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
open Set Algebra AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock Return14 StrictCone
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def zeroSlots (q:(Point n→ℂ)→ₐ[ℂ]K)(_A:Rows k n):Slots n k→LaurentOver (baseRing q (noneRows n)) k:=
  Sum.elim (Sum.elim (fun i=>single 0 (ringSlot q _ (.inl i))) (fun i=>single (standardUnit i) 1))
    (Sum.elim (fun r=>single 0 (∑i,(r i:baseRing q (noneRows n))*ringSlot q _ (.inl i))) (fun a=>single a 1))
def toTotal (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n):OldRing q A →ₐ[ℂ]totalField q :=
  (slowField q A).val.comp (OldRing q A).val
theorem zeroSlots_generic (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(i:Slots n k):
    sourceMap hq hc (noneRows n) A (zeroSlots q A i)=toTotal q A (oldSlot q A i):=by
  rcases i with (i|i)|(r|a)
  · exact source_base .. 
  · exact source_row .. 
  · rw [show zeroSlots q A (.inr (.inl r))=single 0 (∑i,(r i:baseRing q (noneRows n))*ringSlot q _ (.inl i)) from rfl,source_base]
    change (baseRing q (noneRows n)).val (∑i:Fin n,(r i:baseRing q (noneRows n))*ringSlot q (noneRows n) (.inl i))= (slowField q A).val (∑i:Fin n,(r i:slowField q A)*slowValue q A (.inl i))
    rw [map_sum,map_sum];apply Finset.sum_congr rfl;intro i hi;simp only [map_mul,map_intCast];rfl
  · change relativeEval hq hc (noneRows n) A (mapRingHom _ _ (single a 1))=_
    rw [mapRingHom_single,map_one,relativeEval,lift_single,one_smul]
    change (∏i,(genericMon q (A i))^(a i))=(slowField q A).val (∏i,(slowValue q A (.inr i))^(a i))
    rw [map_prod];simp only [map_zpow₀];rfl
theorem zeroSlots_read (A:Rows k n)(x:Vec n)(ω:baseRing q (noneRows n)→ₐ[ℂ]ℂ)
    (rd:∀i,ω (ringSlot q _ (.inl i))=x i)(i:Slots n k):
    targetMap (noneRows n) ω (monMap A (expo x)) (mon_torus A (expo_torus x)) (zeroSlots q A i)=
      signals (EAC.graph x) (labels A i):=by
  rcases i with (i|i)|(r|a)
  · exact (target_base ..).trans (rd i)
  · exact target_row ..
  · rw [show zeroSlots q A (.inr (.inl r))=single 0 (∑i,(r i:baseRing q (noneRows n))*ringSlot q _ (.inl i)) from rfl,target_base]
    rw [map_sum];simp only [map_mul,map_intCast,rd];rfl
  · change Leaf16.leg (monMap A (expo x)) _ (mapRingHom _ ω.toRingHom (single a 1))=_
    rw [mapRingHom_single,map_one]
    change (AddMonoidAlgebra.lift ℂ ℂ _ (rowEvaluation (monMap A (expo x)) _) (single a 1))=_
    rw [lift_single,one_smul]
    exact (congrFun (mon_comp (fun _:Fin 1=>a) A (expo_torus x)) 0).symm
end EAC.ResultI.Weighted15.Block16
end
