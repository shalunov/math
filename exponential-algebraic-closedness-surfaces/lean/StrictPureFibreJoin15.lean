module
public import StrictPlaceGeometry15
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {n d:ℕ} {S:Type} [CommRing S] [Algebra ℂ S] [Algebra.FiniteType ℂ S]
def idealPoints (I:Ideal S) (z:Fin n→S) : Set (Vec n) :=
  {v | ∃ω:S→ₐ[ℂ]ℂ,I≤RingHom.ker ω.toRingHom ∧ (fun i=>ω (z i))=v}
theorem pure_of_component_degrees (I:Ideal S) (z:Fin n→S)
    (sur:∀P∈I.minimalPrimes,Function.Surjective (aeval (R:=ℂ) (fun i=>Ideal.Quotient.mk P (z i))))
    (degree:∀P∈I.minimalPrimes,trdeg ℂ (S⧸P)=d) : PureFibre (idealPoints I z) d := by
  letI : IsNoetherianRing S:=Algebra.FiniteType.isNoetherianRing ℂ S
  let J:=↥I.minimalPrimes
  letI : Fintype J:=I.finite_minimalPrimes_of_isNoetherianRing.fintype
  let e:=(Fintype.equivFin J).symm
  let y (j:J) (i:Fin n) := Ideal.Quotient.mk j.val (z i)
  let Z (j:J):=placeImage (y j)
  refine ⟨_,Z ∘ e,?_,fun i=>?_⟩
  · ext v
    constructor
    · rintro ⟨ω,ker,rfl⟩
      letI : (RingHom.ker ω.toRingHom).IsPrime:=RingHom.ker_isPrime _
      obtain ⟨P,hp,le⟩:=Ideal.exists_minimalPrimes_le ker
      let j:J:=⟨P,hp⟩
      refine mem_iUnion.mpr ⟨e.symm j,?_⟩
      simp only [Function.comp_apply,Equiv.apply_symm_apply]
      exact ⟨Ideal.Quotient.liftₐ P ω le,rfl⟩
    · simp only [mem_iUnion,Function.comp_apply]
      rintro ⟨i,ω,rfl⟩
      let j:=e i
      refine ⟨ω.comp (Ideal.Quotient.mkₐ ℂ j.val),fun s hs=>?_,rfl⟩
      change ω (Ideal.Quotient.mk j.val s)=0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (j.property.1.2 hs),map_zero]
  · let j:=e i
    letI : j.val.IsPrime:=j.property.1.1
    letI : Algebra.FiniteType ℂ (S⧸ j.val):=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ j.val) (Ideal.Quotient.mkₐ_surjective _ _)
    exact ⟨place_prime (y j) (sur _ j.property),place_exact_degree (y j) (sur _ j.property) (degree _ j.property)⟩

theorem normalized_pure_fibre {R B:Type} [CommRing R] [CommRing B] [Algebra ℂ R] [Algebra ℂ B]
    [Algebra R B] [Algebra B S] [Algebra R S] [IsScalarTower R B S] [IsScalarTower ℂ R B]
    [Algebra.IsIntegral R B] (d:ℕ) [Algebra (MvPolynomial (Fin d) R) S] [IsScalarTower R (MvPolynomial (Fin d) R) S]
    [IsScalarTower ℂ (MvPolynomial (Fin d) R) S]
    [Algebra.IsIntegral (MvPolynomial (Fin d) R) S] [Algebra.HasGoingDown (MvPolynomial (Fin d) R) S]
    (τ:B→ₐ[ℂ]ℂ) (z:Fin n→S)
    (sur:∀P∈((RingHom.ker τ.toRingHom).map (algebraMap B S)).minimalPrimes,
        Function.Surjective (aeval (R:=ℂ) (fun i=>Ideal.Quotient.mk P (z i)))) :
    PureFibre (idealPoints ((RingHom.ker τ.toRingHom).map (algebraMap B S)) z) d := by
  apply pure_of_component_degrees _ _ sur
  intro P hP
  let m:=RingHom.ker τ.toRingHom
  letI : m.IsMaximal:=RingHom.ker_isMaximal_of_surjective _ (fun y=>⟨algebraMap ℂ B y,τ.commutes y⟩)
  let τ':=τ.comp (IsScalarTower.toAlgHom ℂ R B)
  exact component_polynomial_degree d τ' P (normalized_fibre_minimal (R:=R) m P hP)
end EAC.ResultI.Return14
end
