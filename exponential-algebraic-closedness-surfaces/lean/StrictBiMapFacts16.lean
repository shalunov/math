module
public import ProjectivePencilPoint15
@[expose] public section
noncomputable section
open IsLocalRing Algebra
namespace EAC.ResultI.Weighted15.BiProjective16
theorem fraction_trdeg (A:Type) [CommRing A] [IsDomain A] [Algebra ℂ A]:
    trdeg ℂ (FractionRing A)=trdeg ℂ A:=by
  letI : FaithfulSMul A (FractionRing A):=(faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  rw [←trdeg_add_eq ℂ A,trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic (S:=FractionRing A) (nonZeroDivisors A)),add_zero]
theorem normalized_local_inj (A:Type) [CommRing A] [IsDomain A] (Q:Ideal (integralClosure A (FractionRing A))) [Q.IsPrime]:
    Function.Injective (algebraMap A (Localization.AtPrime Q)):=by
  let N:=integralClosure A (FractionRing A);let T:=Localization.AtPrime Q
  have ni:Function.Injective (algebraMap A N):=fun x y e=>(IsFractionRing.injective A _) (congrArg Subtype.val e)
  intro x y h
  change algebraMap A T x=algebraMap A T y at h
  rw [IsScalarTower.algebraMap_apply A N T x,IsScalarTower.algebraMap_apply A N T y] at h
  exact ni ((IsLocalization.injective T Q.primeCompl_le_nonZeroDivisors) h)
end EAC.ResultI.Weighted15.BiProjective16
end
