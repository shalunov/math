module
public import WeightedCenterEtale15
@[expose] public section
noncomputable section
set_option maxHeartbeats 160000
set_option maxSynthPendingDepth 3
open Set HahnSeries
namespace EAC.ResultI.Weighted15
variable {R L:Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Field L] [Algebra ℂ L]

def normalizedResidue (φ:R→ₐ[ℂ]HahnSeries ℤ L) (inj:Function.Injective φ)
    (reg:∀x,0≤(φ x).orderTop) : NormRing ℂ R→ₐ[ℂ]L :=
  branchResidue (normEmbedding φ inj) (norm_regular φ inj reg)

def normalizedPrime (φ:R→ₐ[ℂ]HahnSeries ℤ L) (inj:Function.Injective φ)
    (reg:∀x,0≤(φ x).orderTop) : Ideal (NormRing ℂ R) :=
  RingHom.ker (normalizedResidue φ inj reg).toRingHom

theorem normalized_finiteType [Algebra.FiniteType ℂ R] : Algebra.FiniteType ℂ (NormRing ℂ R) := by
  letI : Module.Finite R (integralClosure R (FractionRing R)):=(finite_affine_normalization ℂ R).1
  exact (show Algebra.FiniteType ℂ (integralClosure R (FractionRing R)) from
       Algebra.FiniteType.trans (R:=ℂ) (S:=R) inferInstance inferInstance)
end EAC.ResultI.Weighted15
end
