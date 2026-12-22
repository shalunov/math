module
public import ECCountFirstCoordinateRead16
@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
open Set Algebra Polynomial AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
abbrev regularTerms (hq:Generic V q)(k:ℕ):LaurentOver (baseRing q (noneRows n)) k→+*LaurentOver (Polynomial (CoordRing (addClosure V))) k:=
  AddMonoidAlgebra.mapRingHom (RowZ k) (Polynomial.C.comp (asBaseAlg hq).toRingHom)
abbrev regularClock (hq:Generic V q)(k:ℕ):Polynomial (LaurentOver (baseRing q (noneRows n)) k)→+*LaurentOver (Polynomial (CoordRing (addClosure V))) k:=
  Polynomial.eval₂RingHom (regularTerms hq k) (single (0:Row k) (X:Polynomial (CoordRing (addClosure V))))
theorem changed_terms (hq:Generic V q)[(coordIdeal (addClosure V)).IsPrime]
    (e:CF (CoordRing (addClosure V))≃ₐ[ℂ]slowField q (noneRows n))
    (read:∀a:CoordRing (addClosure V),e (fracIn a)=(addToOld hq (noneRows n) a).val)(f:LaurentOver (baseRing q (noneRows n)) k):
    changedClock e.symm k (clockMap (includeCoeffs q (noneRows n) k f))=
      AddMonoidAlgebra.mapRingHom (RowZ k) (physicalMap (CoordRing (addClosure V))).toRingHom (regularTerms hq k f):=by
  ext a
  change (AddMonoidAlgebra.mapRingHom _ (clockEquiv e.symm).toRingHom (clockMap (includeCoeffs q (noneRows n) k f))).coeff a=_
  simp only [clockMap,includeCoeffs,regularTerms,coeff_mapRingHom,RingHom.comp_apply]
  exact clock_baseRead hq e read (f.coeff a)
theorem changed_clock_terms (hq:Generic V q)[(coordIdeal (addClosure V)).IsPrime]
    (e:CF (CoordRing (addClosure V))≃ₐ[ℂ]slowField q (noneRows n))
    (read:∀a:CoordRing (addClosure V),e (fracIn a)=(addToOld hq (noneRows n) a).val)(f:Polynomial (LaurentOver (baseRing q (noneRows n)) k)):
    changedClock e.symm k (clockLaurent (f.map (includeCoeffs q (noneRows n) k)))=
      AddMonoidAlgebra.mapRingHom (RowZ k) (physicalMap (CoordRing (addClosure V))).toRingHom (regularClock hq k f):=by
  let S:=CoordRing (addClosure V)
  let φ:=AddMonoidAlgebra.mapRingHom (RowZ k) (physicalMap S).toRingHom
  have Xread:changedClock e.symm k (algebraMap (T (slowField q (noneRows n))) (LaurentRing (T (slowField q (noneRows n))) k) (inc (X:Polynomial (slowField q (noneRows n)))))=
      φ (single 0 (X:Polynomial S)):=by
    change AddMonoidAlgebra.mapRingHom (RowZ k) (clockEquiv e.symm).toRingHom (single 0 (inc X))=
      AddMonoidAlgebra.mapRingHom _ (physicalMap S).toRingHom (single 0 X)
    rw [mapRingHom_single,mapRingHom_single]
    apply congrArg (single 0);change clockEquiv e.symm (inc X)=inc (X.map (algebraMap S (CF S)))
    rw [clock_XRead,Polynomial.map_X]
  induction f using Polynomial.induction_on' with
  | add p q hp hq' =>
    change changedClock _ _ (Polynomial.eval₂ _ _ _)=φ ((regularClock hq k) (p+q))
    rw [Polynomial.map_add,Polynomial.eval₂_add,map_add,map_add,map_add];exact congrArg₂ _ hp hq'
  | monomial i a=>
    change changedClock _ _ (Polynomial.eval₂ _ _ _)=φ (Polynomial.eval₂ _ _ _)
    rw [Polynomial.map_monomial,Polynomial.eval₂_monomial,Polynomial.eval₂_monomial,map_mul,map_pow,map_mul,map_pow,Xread,changed_terms hq e read]
end EAC.ResultI.Weighted15.Block16
end
