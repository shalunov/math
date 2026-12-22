module
public import WeightedLeafClock16
public import StrictOriginalSurfaceFreeze15
@[expose] public section
noncomputable section
open Set Algebra Polynomial
namespace EAC.ResultI.Weighted15.Leaf16
open Phase15 Return14 Normal14 StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Rows
variable {n:ℕ} {V:Set (Point n)}
theorem clock_trans_over_row {F K E:Type}[Field F][Field K][Field E]
    [Algebra F K][Algebra K E][Algebra F E][IsScalarTower F K E]
    (x:K)(free:Transcendental F x)(t:E)(clock:Transcendental K t):
    Transcendental (IntermediateField.adjoin F {algebraMap K E x}) t:=by
  let old:Unit→E:=fun _=>algebraMap K E x
  let newv:Unit→E:=fun _=>t
  have one:AlgebraicIndependent F old:=algebraicIndependent_unique_type_iff.mpr
    ((transcendental_algebraMap_iff (algebraMap K E).injective).mpr free)
  have two:AlgebraicIndependent F (Sum.elim newv old):=one.sumElim_of_tower
    (fun _ ⟨_,h⟩=>⟨x,h⟩) (algebraicIndependent_unique_type_iff.mpr clock)
  have last:=algebraicIndependent_unique_type_iff.mp (AlgebraicIndependent.sumElim_iff.mp two).2
  have rr:range old={algebraMap K E x}:=by ext e;exact ⟨fun ⟨_,h⟩=>h.symm,fun h=>⟨(),h.symm⟩⟩
  rw [rr] at last
  exact IntermediateField.transcendental_adjoin_iff.mpr last

theorem original_row_trans (sf:Surface V)(r:Row n)(nz:r≠0):
    let S:=addClosure V
    letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
    Transcendental ℂ (algebraMap (CoordRing S) (FractionRing (CoordRing S)) (Ideal.Quotient.mk _ (rowPolynomial r))):=by
  let S:=addClosure V
  letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
  apply Hol.transcendental_of_nonconstant (K:=FractionRing (CoordRing S))
  intro c eq
  have e:Ideal.Quotient.mk (coordIdeal S) (rowPolynomial r)=algebraMap ℂ (CoordRing S) c:=
    IsFractionRing.injective _ _ (eq.trans (IsScalarTower.algebraMap_apply ℂ (CoordRing S) _ c))
  obtain ⟨p,hp,ne⟩:=(sf.1.2.2.1 r nz c).1
  have mem:p.1∈S:=fun f hf van=>van p hp
  have ev:=congrArg (atPoint S p.1 mem) e
  rw [AlgHom.commutes] at ev
  apply ne
  change MvPolynomial.aeval p.1 (rowPolynomial r)=c at ev
  simpa only [MvPolynomial.aeval_eq_eval,eval_row] using ev
end EAC.ResultI.Weighted15.Leaf16
end
