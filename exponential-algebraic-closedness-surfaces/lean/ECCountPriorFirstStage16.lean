module
public import ECCountPriorFirstLift16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra MvPolynomial Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem old_mark_first_stage (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq hc (noneRows n) A F)
    (ker:∀G,relativeEval hq hc (noneRows n) A G=0 ↔ F∣G)(p:Polynomial (OldRing q A))(nz:p≠0):
    ∃M:Presentation n k,
      M.map (aeval (R:=ℂ) (oldSlot q A)).toRingHom=p ∧
      ¬(clockMap (includeCoeffs q (noneRows n) k L.eqn) ∣ clockLaurent ((firstLift q A M).map (includeCoeffs q (noneRows n) k))) ∧
      (∀(x:Vec n)(ω:baseRing q (noneRows n)→ₐ[ℂ]ℂ), (∀i,ω (ringSlot q _ (.inl i))=x i)→∀t,
        (firstLift q A M).eval₂ (targetMap (noneRows n) ω (monMap A (expo x)) (mon_torus A (expo_torus x))).toRingHom t=ambientRead A M t x) ∧
      ∀(η:OldRing q A→ₐ[ℂ]ℂ)(x:Vec n),Fits A η x→∀t,p.eval₂ η.toRingHom t=ambientRead A M t x:=by
  have sur:Function.Surjective (aeval (R:=ℂ) (oldSlot q A)):=by
    rw [←AlgHom.range_eq_top,←Algebra.adjoin_range_eq_range_aeval,oldSlot_generates]
  obtain ⟨M,rep⟩:=Polynomial.map_surjective ((aeval (R:=ℂ) (oldSlot q A)).toRingHom) sur p
  refine ⟨M,rep,firstLift_nondvd hq hc A L ker M (rep ▸ nz),firstLift_physical A M,?_⟩
  intro η x fit t;rw [←rep,Polynomial.eval₂_map,ambientRead]
  apply congrArg (fun φ=>M.eval₂ φ t)
  apply RingHom.ext;intro a
  change η (aeval (oldSlot q A) a)=eval _ a
  rw [comp_aeval_apply,aeval_eq_eval];exact congrArg (fun v=>eval v a) (funext fit)
end EAC.ResultI.Weighted15.Block16
end
