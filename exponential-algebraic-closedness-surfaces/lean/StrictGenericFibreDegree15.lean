module
public import StrictPrincipalNormalization15
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {R B S J:Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra ℂ R]
  [CommRing B] [Algebra ℂ B] [Algebra R B] [IsScalarTower ℂ R B] [Algebra.IsIntegral R B]
  [CommRing S] [IsDomain S] [Algebra B S] [Algebra R S] [Algebra ℂ S] [IsScalarTower R B S] [IsScalarTower ℂ R S]
  [FaithfulSMul R S] [Fintype J]

set_option maxHeartbeats 270000 in
theorem generic_fibre_degree (z:J→S) (gen:adjoin R (range z)=⊤) :
    ∃d:ℕ,∃h:R,h≠0 ∧ ∀τ:B→ₐ[ℂ]ℂ,τ (algebraMap R B h)≠0 →
    let U:=Localization.Away (algebraMap R S h)
    ∀P:Ideal U,P∈((RingHom.ker τ.toRingHom).map (algebraMap B U)).minimalPrimes →
      trdeg ℂ (U⧸P)=d := by
  obtain ⟨d,h,nh,g,inj,int,comm⟩:=relative_principal_normalization z gen
  refine ⟨d,h,nh,fun τ live=>?_⟩
  let A:=Localization.Away h
  let u:=algebraMap R S h
  let U:=Localization.Away u
  let T:=MvPolynomial (Fin d) A
  letI : Fact (u≠0):=⟨by simpa only [u,map_zero] using (FaithfulSMul.algebraMap_injective R S).ne nh⟩
  letI : Fact (h≠0):=⟨nh⟩
  letI : IsDomain U:=IsLocalization.isDomain_of_le_nonZeroDivisors U (powers_le_nonZeroDivisors_of_noZeroDivisors ‹Fact (u≠0)›.out)
  letI : IsDomain A:=IsLocalization.isDomain_of_le_nonZeroDivisors A (powers_le_nonZeroDivisors_of_noZeroDivisors nh)
  letI : Algebra T U:=g.toAlgebra
  letI : Algebra A U:=(g.comp C).toAlgebra
  letI : IsScalarTower A T U:=IsScalarTower.of_algebraMap_eq (fun _=>rfl)
  letI : IsScalarTower R A U:=IsScalarTower.of_algebraMap_eq (fun r=>by
    rw [IsScalarTower.algebraMap_apply R S U]; exact (comm r).symm)
  letI : IsScalarTower ℂ A U:=IsScalarTower.to₁₃₄ ℂ R A U
  letI : IsScalarTower ℂ T U:=IsScalarTower.to₁₃₄ ℂ A T U
  letI : Algebra.IsIntegral T U:=⟨int⟩
  letI : FaithfulSMul T U:=(faithfulSMul_iff_algebraMap_injective ..).mpr inj
  letI : UniqueFactorizationMonoid A := UniqueFactorizationMonoid.of_isLocalization (.powers h) A
  letI : UniqueFactorizationMonoid T := inferInstanceAs (UniqueFactorizationMonoid (MvPolynomial (Fin d) A))
  letI : IsIntegrallyClosed T:=inferInstance
  letI : Algebra.HasGoingDown T U:=inferInstance
  let τR:=τ.comp (IsScalarTower.toAlgHom ℂ R B)
  let η:A→ₐ[ℂ]ℂ:=IsLocalization.Away.liftAlgHom (S:=A) h (isUnit_iff_ne_zero.mpr (show τR h≠0 from live))
  have same : (RingHom.ker η.toRingHom).under R = RingHom.ker τR.toRingHom := by
    ext r
    change η (algebraMap R A r)=0 ↔ τR r=0
    rw [show η (algebraMap R A r)=τR r from IsLocalization.Away.lift_eq h (isUnit_iff_ne_zero.mpr (show τR h≠0 from live)) r]
  have eq : (RingHom.ker η.toRingHom).map (algebraMap A U)=(RingHom.ker τR.toRingHom).map (algebraMap R U) := by
    rw [←IsLocalization.map_under (.powers h) A (RingHom.ker η.toRingHom),same,Ideal.map_map,←IsScalarTower.algebraMap_eq]
  let m:=RingHom.ker τ.toRingHom
  letI : m.IsMaximal:=RingHom.ker_isMaximal_of_surjective _ (fun y=>⟨algebraMap ℂ B y,τ.commutes y⟩)
  change ∀P:Ideal U, P∈(m.map (algebraMap B U)).minimalPrimes → trdeg ℂ (U⧸P)=d
  intro P hp
  apply component_polynomial_degree (R:=A) (S:=U) d η P
  rw [eq]
  letI : IsScalarTower R B U:=IsScalarTower.to₁₂₄ R B S U
  exact normalized_fibre_minimal (S:=U) (B:=B) (R:=R) m P hp
end EAC.ResultI.Return14
end
