module
public import StrictFirstResidualBank16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
open Set Algebra Cardinal MvPolynomial AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Phase15 EACJensen16.OldGrowth StrictCone.Freeze15.Rows Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread Wronskian16
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def GuardedFirst (F J:Type)[Field F][Field J][Algebra F J][Algebra ℂ J](u:J)(arg:Row k→+J)
    (e:T (slowField q (noneRows n))≃ₐ[ℂ]J)
    (A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k):Prop:=
  let change:=mapRingEquiv (RowZ k) e.toRingEquiv
  let G:=change (clockMap (includeCoeffs q (noneRows n) k f))
  ∃(δ:Derivation F J J)(D:Derivation F (LF J k) (LF J k)),δ u=1 ∧
    (∀p:LaurentRing J k,D (liftL p)=liftL (twisted δ (weight δ arg) p)) ∧
    ∀p:Polynomial (OldRing q A),p≠0→∃M:Presentation n k,
       M.map (aeval (R:=ℂ) (oldSlot q A)).toRingHom=p ∧
       let R:=change (clockLaurent ((firstLift q A M).map (includeCoeffs q (noneRows n) k)))
       ∃C d₀:ℕ,∀d≥d₀,∃P:RealizedResidual δ D (IsScalarTower.toAlgHom J (LaurentRing J k) (LF J k)) G R d,
          ∀μ∈P.residual.coeff.support,(∀j,μ j≤0) ∧ (∑j,|μ j|)*(d+1:ℕ)≤C*(P.k.h*P.e.l)
theorem original_first_residual (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(base:w.onBase)(A:Rows k n)(ai:Indep A)
    {F₀:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F₀)
    (pr:Prime F₀)(ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F₀∣G):
    let S:=addClosure V
    letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
    let J:=TF (CoordRing S)
    let v:=physicalMap (CoordRing S) ∘ paramPoly w S
    let T₀:=IntermediateField.adjoin ℂ {v 0}
    ∃e:CF (CoordRing S)≃ₐ[ℂ]slowField q (noneRows n),(∀a:CoordRing S,e (fracIn a)=(addToOld hq (noneRows n) a).val) ∧
    ∃c:ℂ,let z:=v 1+algebraMap ℂ J c*v 2
       let F:=algebraicClosure (IntermediateField.adjoin T₀ {z}) J
       GuardedFirst F J (v 2) ((sliceRow S).comp (rowBlock A)) (clockEquiv e.symm) A L.eqn:=by
  let S:=addClosure V
  letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
  let J:=TF (CoordRing S)
  obtain ⟨e,read⟩:=additive_field_equiv hq (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨c,sys⟩:=original_curve_system sf w base A ai
  refine ⟨e,read,c,?_⟩
  obtain ⟨δ,D,unit,der,bank⟩:=sys.bank
  refine ⟨δ,D,unit,der,?_⟩
  intro p pn
  obtain ⟨M,hm,nd,_,_⟩:=old_mark_first_stage hq sf.1.1 A L ker p pn
  refine ⟨M,hm,?_⟩
  let G:=includeCoeffs q (noneRows n) k L.eqn
  let change:=changedClock e.symm k
  have irr:Irreducible G:=by
    rw [show G=single 0 (algebraMap _ (slowField q (noneRows n)) L.mul)*F₀ from L.numerator]
    apply (irreducible_isUnit_mul (unit_single' 0 ?_)).mpr pr.irreducible
    intro eq;apply L.mul_ne;apply Subtype.ext;exact congrArg (fun u:slowField q (noneRows n)=>u.val) eq
  apply bank _ _ ((MulEquiv.irreducible_iff (f:=change.toMulEquiv)).mpr (clock_irreducible irr))
  exact fun h=>nd ((map_dvd_iff change).mp h)
end EAC.ResultI.Weighted15.Block16
end



