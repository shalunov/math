module
public import StrictActualChowOpen15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Return14
theorem algebraic_rank {R S:Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra ℂ R] [Algebra ℂ S]
    [Algebra R S] [IsScalarTower ℂ R S] [FaithfulSMul R S] [Algebra.IsAlgebraic R S] :
    trdeg ℂ S=trdeg ℂ R := by rw [←trdeg_add_eq ℂ R (A:=S),trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic R S),add_zero]
theorem localized_rank {R:Type} [CommRing R] [IsDomain R] [Algebra ℂ R] (h:R) (nh:h≠0) :
    trdeg ℂ (Localization.Away h)=trdeg ℂ R := by
  let A:=Localization.Away h
  letI : IsDomain A:=IsLocalization.isDomain_of_le_nonZeroDivisors A (powers_le_nonZeroDivisors_of_noZeroDivisors nh)
  letI : FaithfulSMul R A:=(faithfulSMul_iff_algebraMap_injective ..).mpr (IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors nh))
  letI : Algebra.IsAlgebraic R A:=IsLocalization.isAlgebraic A (.powers h)
  exact algebraic_rank (R:=R) (S:=A)

theorem relative_normalization_rank {R S:Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [CommRing S] [IsDomain S] [Algebra ℂ S]
    [Algebra R S] [IsScalarTower ℂ R S] [FaithfulSMul R S] (h:R) (nh:h≠0) (d:ℕ)
    (g:MvPolynomial (Fin d) (Localization.Away h)→+*Localization.Away (algebraMap R S h))
    (inj:Function.Injective g) (int:g.IsIntegral)
    (comm:∀r:R,g (C (algebraMap R (Localization.Away h) r))=algebraMap S _ (algebraMap R S r)) :
    trdeg ℂ S=trdeg ℂ R+d := by
  let A:=Localization.Away h
  let u:=algebraMap R S h
  let U:=Localization.Away u
  let T:=MvPolynomial (Fin d) A
  have nu:u≠0:=by simpa [u] using (FaithfulSMul.algebraMap_injective R S).ne nh
  letI : IsDomain U:=IsLocalization.isDomain_of_le_nonZeroDivisors U (powers_le_nonZeroDivisors_of_noZeroDivisors nu)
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
  calc
    _ = trdeg ℂ U := (localized_rank u nu).symm
    _ = trdeg ℂ T := algebraic_rank (R:=T)
    _ = trdeg ℂ A+trdeg A T := (trdeg_add_eq ℂ A (A:=T)).symm
    _ = _ := by rw [localized_rank h nh]; congr 1; simp [T,MvPolynomial.trdeg_of_isDomain]
end EAC.ResultI.Return14
end
