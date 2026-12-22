module
public import ECCountClockFactors16
public import ECCountCertifiedPair16
public import WeightedLeafOriginalField16
public import WeightedOriginalControlledJets16
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
set_option maxHeartbeats 600000
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16
variable {K:Type}[Field K][Algebra ℂ K]{n k m:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem selected_fast_guard (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(B:Rows n k)(C:Rows m n)(D:Rows n m)
    (split:B*A+D*C=1){F:LaurentRing (slowField q A) m}(Q:PhysicalGenerator hq hc A C F)(prime:Prime F)
    (ker:∀G, relativeEval hq hc A C G=0 ↔ F∣G)(p:MvPolynomial (Coord n) ℂ)(live:∃v∈V,eval (coords v) p≠0):
    let G:=includeCoeffs q A m Q.eqn
    let R:=aeval (inverseCoordinates q A B D) p
    Irreducible G ∧ ¬G∣R:=by
  intro G R
  have irr:Irreducible G:=by
    rw [show G=single 0 (algebraMap _ (slowField q A) Q.mul)*F from Q.numerator]
    apply (irreducible_isUnit_mul (unit_single' 0 ?_)).mpr prime.irreducible
    intro eq;apply Q.mul_ne;apply Subtype.ext;exact congrArg (fun u:slowField q A=>u.val) eq
  refine ⟨irr,?_⟩
  intro dv
  have fd:F∣G:=by change F∣includeCoeffs q A m Q.eqn;rw [Q.numerator];exact dvd_mul_left _ _
  have zero:relativeEval hq hc A C R=0:=(ker _).mpr (fd.trans dv)
  let φ:=((totalField q).val).comp ((relativeEval hq hc A C).restrictScalars ℂ)
  have comp:φ R=q (fun v=>eval (coords v) p):=by
    change φ (aeval (inverseCoordinates q A B D) p)=_
    rw [comp_aeval_apply,q_eval];congr 2;funext i
    change (totalField q).val (relativeEval hq hc A C (inverseCoordinates q A B D i))=_
    rw [inverseCoordinates_eq hq hc A B C D split];rfl
  obtain ⟨v,mem,nonzero⟩:=live
  exact nonzero (hq.2 _ (poly_eval p) (comp.symm.trans (show (totalField q).val (relativeEval hq hc A C R)=0 by rw [zero,map_zero])) v mem)
def leafChange {A:Rows k n} (B:DifferentialLeaf (OldRing q A)) (e:FractionRing (OldRing q A) ≃ₐ[ℂ] slowField q A):
    LaurentRing (slowField q A) m≃+*LaurentRing B.L m:=
  mapRingEquiv _ (e.symm.trans B.coeff).toRingEquiv
theorem genuine_clock_pair (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(B:Rows n k)(C:Rows m n)(D:Rows n m)
    (split:B*A+D*C=1){F:LaurentRing (slowField q A) m}(Q:PhysicalGenerator hq hc A C F)(prime:Prime F)
    (ker:∀G, relativeEval hq hc A C G=0 ↔ F∣G)(p:MvPolynomial (Coord n) ℂ)(live:∃v∈V,eval (coords v) p≠0)
    (L:DifferentialLeaf (OldRing q A)):
    ∃e:FractionRing (OldRing q A) ≃ₐ[ℂ] slowField q A, (∀c:OldRing q A,e (fracIn c)=c.val) ∧
    Irreducible (clockMap (leafChange L e (includeCoeffs q A m Q.eqn))) ∧
    ¬clockMap (leafChange L e (includeCoeffs q A m Q.eqn))∣clockMap (leafChange L e (aeval (inverseCoordinates q A B D) p)):=by
  obtain ⟨e,comm⟩:=fraction_is_original q A
  obtain ⟨gi,nd⟩:=selected_fast_guard hq hc A B C D split Q prime ker p live
  let l:=leafChange (m:=m) L e
  exact ⟨e,comm,clock_irreducible ((MulEquiv.irreducible_iff (f:=l.toMulEquiv)).mpr gi),
    fun H=>nd ((map_dvd_iff l).mp ((clock_dvd _ _).mp H))⟩
end EAC.ResultI.Weighted15.Block16
end
