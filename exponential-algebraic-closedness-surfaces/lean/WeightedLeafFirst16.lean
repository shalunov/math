module
public import WeightedLeafRow16
public import WeightedLeafSource16
@[expose] public section
noncomputable section
open Set Algebra Polynomial
namespace EAC.ResultI.Weighted15.Leaf16
open Phase15 Return14 Normal14 StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Rows
variable {n:ℕ} {V:Set (Point n)}
section
variable (A:Type)[CommRing A][IsDomain A][Algebra ℂ A]
abbrev CF:=FractionRing A
abbrev TF:=FractionRing (Polynomial (CF A))
def physicalMap:Polynomial A→ₐ[ℂ]TF A:=
    (IsScalarTower.toAlgHom ℂ (Polynomial (CF A)) (TF A)).comp
      (Polynomial.mapAlgHom (IsScalarTower.toAlgHom ℂ A (CF A)))
theorem physicalMap_inj:Function.Injective (physicalMap A):=
    (IsFractionRing.injective (Polynomial (CF A)) (TF A)).comp
      (Polynomial.map_injective _ (IsFractionRing.injective A (CF A)))
theorem physical_clock:Transcendental (CF A) (physicalMap A X):=by
  have ex:physicalMap A X=algebraMap (Polynomial (CF A)) (TF A) X:=by
    change algebraMap (Polynomial (CF A)) (TF A) (Polynomial.map (algebraMap A (CF A)) X)=_;rw [Polynomial.map_X]
  rw [ex]
  exact (transcendental_algebraMap_iff (IsFractionRing.injective _ _)).mpr (Polynomial.transcendental_X _)
end
def rowVal (S:Set (Vec n))[(coordIdeal S).IsPrime](r:Row n):CF (CoordRing S):=
  algebraMap (CoordRing S) (CF (CoordRing S)) (Ideal.Quotient.mk (coordIdeal S) (rowPolynomial r))
/-- A single complex spatial pencil, chosen in the true weighted chart, preserves
every nonzero additive integral row over the complete geometric slice constants. -/
theorem first_slice (sf:Surface V)(w:WeightedContact V)(base:w.onBase):
    let S:=addClosure V
    letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
    let A:=CoordRing S
    let v:=physicalMap A ∘ paramPoly w S
    let T:=IntermediateField.adjoin ℂ {v 0}
    ∃c:ℂ, let z:=v 1+algebraMap ℂ (TF A) c*v 2
      ∀r:Row n,r≠0→Transcendental (algebraicClosure (IntermediateField.adjoin T {z}) (TF A))
          (algebraMap (CF A) (TF A) (rowVal S r)):=by
  classical
  let S:=addClosure V
  letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
  let A:=CoordRing S
  let v:=physicalMap A ∘ paramPoly w S
  let I:Type:={r:Row n // r≠0}
  let g(r:I):=rowVal S r.val
  let x(r:I):=algebraMap (CF A) (TF A) (g r)
  have ind:AlgebraicIndependent ℂ v:=(physical_parameters_free sf w base).map' (f:=physicalMap A) (physicalMap_inj A)
  have fr(r:I):Transcendental ℂ (g r):=original_row_trans sf r.val r.property
  have cl(r:I):Transcendental (IntermediateField.adjoin ℂ {x r}) (v 0):=
    clock_trans_over_row (g r) (fr r) _ (physical_clock A)
  have := Complex.ofReal_injective.uncountable
  obtain ⟨c,f⟩:=clock_slice v ind x (fun r=>(transcendental_algebraMap_iff (algebraMap (CF A) (TF A)).injective).mpr (fr r)) cl
  exact ⟨c,fun r nz=>f ⟨r,nz⟩⟩
end EAC.ResultI.Weighted15.Leaf16
end
