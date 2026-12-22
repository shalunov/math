module
public import StrictFirstActualValues16
public import StrictOriginalFirstResidual16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Algebra Polynomial AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def asBaseAlg (hq:Generic V q):baseRing q (noneRows n)→ₐ[ℂ]CoordRing (addClosure V):=by
  let A:=noneRows n
  let φ:CoordRing (addClosure V)→ₐ[ℂ]totalField q:=(toTotal q A).comp (addToOld hq A)
  have inj:Function.Injective φ:=((slowField q A).val.injective.comp Subtype.val_injective).comp (addToOld_injective hq A)
  have rd(c:baseRing q A):φ (asBase V c)=c.val:=base_coeff_generic hq A c
  exact {toFun:=asBase V
         map_zero':=inj (by rw [rd,map_zero];rfl)
         map_one':=inj (by rw [rd,map_one];rfl)
         map_add':=fun a b=>inj (by rw [rd,map_add,rd,rd];rfl)
         map_mul':=fun a b=>inj (by rw [rd,map_mul,rd,rd];rfl)
         commutes':=fun c=>inj (by rw [rd,AlgHom.commutes];rfl)}
theorem asBase_slot (hq:Generic V q)(i:Fin n):
    asBaseAlg hq (ringSlot q (noneRows n) (.inl i))=variableAt (addClosure V) i:=by
  apply addToOld_injective hq (noneRows n)
  apply Subtype.ext;apply Subtype.ext
  rw [addToOld_var];exact base_coeff_generic hq _ _
theorem clock_incRead {E F:Type}[Field E][Field F][Algebra ℂ E][Algebra ℂ F](e:E≃ₐ[ℂ]F)(p:E[X]):
    clockEquiv e (inc p)=inc (p.map e.toRingHom):=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap (K:=T E) (L:=T F) (Polynomial.mapAlgEquiv e) p
theorem clock_baseRead (hq:Generic V q)[(coordIdeal (addClosure V)).IsPrime]
    (e:CF (CoordRing (addClosure V))≃ₐ[ℂ]slowField q (noneRows n))
    (read:∀a:CoordRing (addClosure V),e (fracIn a)=(addToOld hq (noneRows n) a).val)(r:baseRing q (noneRows n)):
    clockEquiv e.symm (emb _ (algebraMap _ _ r))=physicalMap _ (C (asBaseAlg hq r)):=by
  have eq:e.symm (algebraMap _ _ r)=fracIn (asBaseAlg hq r):=by
    apply e.injective;rw [AlgEquiv.apply_symm_apply,read]
    exact Subtype.ext (base_coeff_generic hq _ r).symm
  let a:=algebraMap (baseRing q (noneRows n)) (slowField q (noneRows n)) r
  change clockEquiv e.symm (inc (C a))=inc ((C (asBaseAlg hq r)).map (algebraMap _ (CF (CoordRing (addClosure V)))))
  rw [clock_incRead,Polynomial.map_C,Polynomial.map_C];exact congrArg (fun x=>inc (C x)) eq
theorem clock_XRead {E F:Type}[Field E][Field F][Algebra ℂ E][Algebra ℂ F](e:E≃ₐ[ℂ]F):
    clockEquiv e (inc (X:E[X]))=inc (X:F[X]):=by rw [clock_incRead,Polynomial.map_X]
end EAC.ResultI.Weighted15.Block16
end
