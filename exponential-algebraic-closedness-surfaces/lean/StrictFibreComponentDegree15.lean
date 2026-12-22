module
public import StrictPureComponents15
public import Mathlib.RingTheory.Polynomial.Basic
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Return14
theorem integral_quotient_degree {T S:Type} [CommRing T] [CommRing S] [Algebra ℂ T] [Algebra ℂ S]
    [Algebra T S] [IsScalarTower ℂ T S] [Algebra.IsIntegral T S] (P:Ideal S) [P.IsPrime] :
    trdeg ℂ (S⧸P)=trdeg ℂ (T⧸ P.under T) := by
  let A:=T⧸ P.comap (algebraMap T S)
  let C₀:=S⧸P
  letI : FaithfulSMul A C₀:=(faithfulSMul_iff_algebraMap_injective ..).mpr Ideal.algebraMap_quotient_injective
  letI : IsScalarTower ℂ A C₀:=IsScalarTower.of_algebraMap_eq (fun j=>by
    change Ideal.Quotient.mk P (algebraMap ℂ S j)=Ideal.Quotient.mk P (algebraMap T S (algebraMap ℂ T j))
    rw [←IsScalarTower.algebraMap_apply])
  rw [←trdeg_add_eq ℂ A (A:=C₀),trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic A C₀),add_zero]

theorem component_polynomial_degree {R S:Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra R S] (d:ℕ) [Algebra (MvPolynomial (Fin d) R) S] [IsScalarTower R (MvPolynomial (Fin d) R) S]
    [IsScalarTower ℂ (MvPolynomial (Fin d) R) S]
    [Algebra.IsIntegral (MvPolynomial (Fin d) R) S] [Algebra.HasGoingDown (MvPolynomial (Fin d) R) S]
    (τ:R→ₐ[ℂ]ℂ) (P:Ideal S) (hp:P∈((RingHom.ker τ.toRingHom).map (algebraMap R S)).minimalPrimes) :
    trdeg ℂ (S⧸P)=d := by
  let T:=MvPolynomial (Fin d) R
  let f : T→ₐ[ℂ]MvPolynomial (Fin d) ℂ := MvPolynomial.mapAlgHom τ
  let p:=RingHom.ker f.toRingHom
  letI : P.IsPrime:=hp.1.1
  letI : p.IsPrime:=RingHom.ker_isPrime _
  have eq : P.under T=p := component_under (T:=T) (RingHom.ker τ.toRingHom) p (MvPolynomial.ker_mapAlgHom τ) P hp
  have fs : Function.Surjective f := MvPolynomial.map_surjective τ.toRingHom (fun z=>⟨algebraMap ℂ R z,τ.commutes z⟩)
  rw [integral_quotient_degree (T:=T),eq]
  calc
    _ = trdeg ℂ (MvPolynomial (Fin d) ℂ) := (Ideal.quotientKerAlgEquivOfSurjective (f:=f) fs).trdeg_eq
    _ = d := by
      simp [MvPolynomial.trdeg_of_isDomain]
end EAC.ResultI.Return14
end
