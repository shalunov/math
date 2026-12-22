module
public import ECCountZeroStageSlots16
public import ECCountPriorClockEval16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock Return14 StrictCone EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def firstLift (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(M:Presentation n k):
    Polynomial (LaurentOver (baseRing q (noneRows n)) k):=M.map (MvPolynomial.aeval (R:=ℂ) (zeroSlots q A)).toRingHom
theorem firstLift_generic (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(M:Presentation n k):
    (firstLift q A M).map (sourceMap hq hc (noneRows n) A).toRingHom=
      (M.map (aeval (oldSlot q A)).toRingHom).map (toTotal q A).toRingHom:=by
  rw [firstLift,Polynomial.map_map,Polynomial.map_map]
  apply congrArg (fun φ=>M.map φ)
  apply RingHom.ext;intro p
  change sourceMap hq hc (noneRows n) A (aeval _ p)=toTotal q A (aeval _ p)
  rw [comp_aeval_apply,comp_aeval_apply];exact congrArg (fun z=>aeval z p) (funext (zeroSlots_generic hq hc A))
theorem firstLift_physical (A:Rows k n)(M:Presentation n k)(x:Vec n)(ω:baseRing q (noneRows n)→ₐ[ℂ]ℂ)
    (rd:∀i,ω (ringSlot q _ (.inl i))=x i)(t:ℂ):
    (firstLift q A M).eval₂ (targetMap (noneRows n) ω (monMap A (expo x)) (mon_torus A (expo_torus x))).toRingHom t=
      ambientRead A M t x:=by
  rw [firstLift,Polynomial.eval₂_map,ambientRead]
  apply congrArg (fun φ=>M.eval₂ φ t)
  apply RingHom.ext;intro p
  change targetMap (noneRows n) ω (monMap A (expo x)) (mon_torus A (expo_torus x)) (aeval (zeroSlots q A) p)=eval _ p
  rw [comp_aeval_apply,aeval_eq_eval];exact congrArg (fun z=>eval z p) (funext (zeroSlots_read A x ω rd))
theorem firstLift_nondvd (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq hc (noneRows n) A F)
    (ker:∀G,relativeEval hq hc (noneRows n) A G=0 ↔ F∣G)(M:Presentation n k)(gp:M.map (aeval (oldSlot q A)).toRingHom≠0):
    ¬clockMap (includeCoeffs q (noneRows n) k L.eqn) ∣
      clockLaurent ((firstLift q A M).map (includeCoeffs q (noneRows n) k)):=by
  let y(i:Fin k):totalField q:=genericMon q (A i)
  have nz(i:Fin k):y i≠0:=genericMon_ne hq hc _
  let E:=totalField q
  let ψ:=clockLeg (K:=slowField q (noneRows n)) y nz
  have fv:relativeEval hq hc (noneRows n) A (includeCoeffs q (noneRows n) k L.eqn)=0:=(ker _).mpr (by rw [L.numerator];exact dvd_mul_left _ _)
  intro div
  have eq:=map_dvd ψ div
  rw [show ψ (clockMap (includeCoeffs q (noneRows n) k L.eqn))=0 from (clockLeg_const y nz _).trans (by change emb E (relativeEval hq hc _ _ _)=0;rw [fv,map_zero]),zero_dvd_iff] at eq
  rw [show ψ (clockLaurent _)=_ from clockLeg_poly y nz _,←(map_zero (algebraMap (Polynomial E) (T E)))] at eq
  have z0:=inc_inj (K:=E) eq
  rw [Polynomial.map_map] at z0
  change (firstLift q A M).map (sourceMap hq hc (noneRows n) A).toRingHom=0 at z0
  rw [firstLift_generic hq hc] at z0
  have inj:Function.Injective (toTotal q A):=fun _ _ h=>Subtype.ext (Subtype.ext h)
  exact gp ((Polynomial.map_injective (toTotal q A).toRingHom inj) (z0.trans (Polynomial.map_zero _).symm))
end EAC.ResultI.Weighted15.Block16
end
