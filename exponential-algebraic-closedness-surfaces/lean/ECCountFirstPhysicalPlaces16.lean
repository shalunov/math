module
public import ECCountFirstRegularTerms16
public import ECCountGuardedFirstRead16
@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
open Set Filter Topology Algebra Polynomial AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def originalBaseAt (hq:Generic V q)(x:Vec n)(hx:x∈addClosure V):baseRing q (noneRows n)→ₐ[ℂ]ℂ:=
  (atPoint _ x hx).comp (asBaseAlg hq)
theorem originalBaseAt_slot (hq:Generic V q)(x:Vec n)(hx:x∈addClosure V)(i:Fin n):
    originalBaseAt hq x hx (ringSlot q _ (.inl i))=x i:=by
  change atPoint _ x hx (asBaseAlg hq (ringSlot q _ (.inl i)))=_
  rw [asBase_slot];exact atPoint_var _ _ _ i
theorem reg_value (hq:Generic V q)(w:WeightedContact V)(B:Rows k n)(x:Vec n)(hx:x∈addClosure V)(t:ℂ)
    (f:LaurentOver (baseRing q (noneRows n)) k):
    placeLeg (w:=w) (pointTime _ x hx t) B x (regularTerms hq k f)=
      targetMap (noneRows n) (originalBaseAt hq x hx) (monMap B (expo x)) (mon_torus B (expo_torus x)) f:=by
  apply congrArg (leg (L:=ℂ) (monMap B (expo x)) (mon_torus B (expo_torus x)))
  ext i
  change (AddMonoidAlgebra.mapRingHom _ (pointTime _ x hx t).toRingHom (regularTerms hq k f)).coeff i=
    (AddMonoidAlgebra.mapRingHom _ (originalBaseAt hq x hx).toRingHom f).coeff i
  simp only [regularTerms,coeff_mapRingHom,RingHom.comp_apply]
  exact pointTime_C _ _ hx t _
theorem reg_clock_value (hq:Generic V q)(w:WeightedContact V)(B:Rows k n)(x:Vec n)(hx:x∈addClosure V)(t:ℂ)
    (f:Polynomial (LaurentOver (baseRing q (noneRows n)) k)):
    placeLeg (w:=w) (pointTime _ x hx t) B x (regularClock hq k f)=
      f.eval₂ (targetMap (noneRows n) (originalBaseAt hq x hx) (monMap B (expo x)) (mon_torus B (expo_torus x))).toRingHom t:=by
  let leg₀:=placeLeg (w:=w) (pointTime _ x hx t) B x
  have var:leg₀ (single 0 (X:Polynomial (CoordRing (addClosure V))))=t:=by
    change leg _ _ (AddMonoidAlgebra.mapRingHom _ (pointTime _ x hx t).toRingHom (single 0 X))=_
    rw [mapRingHom_single,show (pointTime _ x hx t).toRingHom X=t from pointTime_X ..]
    exact (leg (L:=ℂ) _ _).commutes t
  induction f using Polynomial.induction_on' with
  | add a b ha hb=>simpa only [map_add,Polynomial.eval₂_add] using congrArg₂ (·+·) ha hb
  | monomial i a=>
    change leg₀ (Polynomial.eval₂ _ _ (monomial i a))=_
    rw [Polynomial.eval₂_monomial,Polynomial.eval₂_monomial,map_mul,map_pow,var]
    exact congrArg (fun v=>v*t^i) (reg_value hq w B x hx t a)
end EAC.ResultI.Weighted15.Block16
end
