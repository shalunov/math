module
public import StrictWidenedBase15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
attribute [local instance] FractionRing.liftAlgebra
variable {R S J:Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] [Fintype J]
/-- Relative Noether normalization on the ACTUAL localization of the original total ring,
with one nonzero denominator from the original base. -/
theorem relative_principal_normalization (z:J→S) (gen:adjoin R (range z)=⊤) :
    ∃d:ℕ,∃h:R,h≠0 ∧
      ∃g:MvPolynomial (Fin d) (Localization.Away h)→+*Localization.Away (algebraMap R S h),
      Function.Injective g ∧ g.IsIntegral ∧ ∀r:R,
        g (C (algebraMap R (Localization.Away h) r))=algebraMap S _ (algebraMap R S r) := by
  let K:=FractionRing R
  let H:=FractionRing S
  let zz:J→H:=fun i=>algebraMap S H (z i)
  obtain ⟨d,h,nh,φ,inj,base,g,gi,int⟩:=relative_finite_on_open (R:=R) (K:=K) zz
  let A:=Localization.Away h
  let T:=Localization.Away (algebraMap R S h)
  letI : Algebra A K:=φ.toAlgebra
  letI : Algebra A H:=((algebraMap K H).comp φ).toAlgebra
  letI : IsScalarTower R A K:=IsScalarTower.of_algebraMap_eq fun r=>(base r).symm
  letI : IsScalarTower A K H:=IsScalarTower.of_algebraMap_eq fun r=>rfl
  letI : IsScalarTower R A H:=IsScalarTower.to₁₂₄ R A K H
  let W:=widened A S H
  letI : Algebra S W:=(widen (A:=A)).toAlgebra
  letI : IsLocalization.Away (algebraMap R S h) W:=widen_away h (IsFractionRing.injective S H)
  let b:W≃ₐ[S]T:=IsLocalization.algEquiv (.powers (algebraMap R S h)) W T
  let E : adjoin A (range zz)≃ₐ[A]W:=Subalgebra.equivOfEq _ _ (widened_generators (A:=A) z gen).symm
  let k:=b.toRingHom.comp (E.toRingHom.comp g.toRingHom)
  refine ⟨d,h,nh,k,b.injective.comp (E.injective.comp gi),?_,fun r=>?_⟩
  · exact RingHom.IsIntegral.trans _ _ (RingHom.IsIntegral.trans _ _ int (E.toRingHom.isIntegral_of_surjective E.surjective))
      (b.toRingHom.isIntegral_of_surjective b.surjective)
  · change b (E (g (algebraMap A _ (algebraMap R A r))))=_
    rw [g.commutes,E.commutes]
    rw [←b.commutes (algebraMap R S r)]
    apply congrArg b
    apply Subtype.ext
    change algebraMap A H (algebraMap R A r)=algebraMap S H (algebraMap R S r)
    rw [←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply]
end EAC.ResultI.Return14
end
