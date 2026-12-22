module
public import WeightedNormalizationLift15
public import StrictPrimitiveCoordinate15
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
open Set Algebra
open scoped nonZeroDivisors
namespace EAC.ResultI.Weighted15
variable (K R:Type) [Field K] [CharZero K] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FiniteType K R]
attribute [local instance] FractionRing.liftAlgebra

include K in
/-- Normalization of the actual affine total domain is finite and
Noetherian. No normalization-finiteness hypothesis is passed onward. -/
theorem finite_affine_normalization :
    Module.Finite R (integralClosure R (FractionRing R)) ∧
    IsNoetherianRing (integralClosure R (FractionRing R)) ∧
    IsIntegrallyClosed (integralClosure R (FractionRing R)) := by
  classical
  let F:=FractionRing R
  let N:=integralClosure R F
  obtain ⟨n,g,inj,fin⟩:=exists_finite_inj_algHom_of_fg K R
  let P:=MvPolynomial (Fin n) K
  letI : Algebra P R := g.toRingHom.toAlgebra
  letI : FaithfulSMul P R := (faithfulSMul_iff_algebraMap_injective P R).mpr inj
  letI : Module.IsTorsionFree P R := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  letI : Module.Finite P R := fin
  letI : Algebra P N := ((algebraMap R N).comp g.toRingHom).toAlgebra
  letI : IsScalarTower P R N := IsScalarTower.of_algebraMap_eq fun _=>rfl
  letI : IsScalarTower P N F := IsScalarTower.of_algebraMap_eq fun x=>by
    change algebraMap R F (g x)=algebraMap N F (algebraMap R N (g x))
    exact IsScalarTower.algebraMap_apply R N F (g x)
  haveI : IsIntegralClosure N P F := {
    algebraMap_injective := Subtype.val_injective
    isIntegral_iff := fun {x} => by
      constructor
      · intro hx; exact ⟨⟨x,hx.tower_top⟩,rfl⟩
      · rintro ⟨y,rfl⟩; exact isIntegral_trans (R:=P) (A:=R) _ y.property }
  letI : Module.Finite P N := IsIntegralClosure.finite P (FractionRing P) F N
  exact ⟨Module.Finite.of_restrictScalars_finite P R N,
    IsIntegralClosure.isNoetherianRing P (FractionRing P) F N,
    integralClosure.isIntegrallyClosedOfFiniteExtension F⟩

end EAC.ResultI.Weighted15
end
