module
public import WeightedActualDVR15
public import WeightedAffineNormalization15
@[expose] public section
noncomputable section
open Set HahnSeries
namespace EAC.ResultI.Weighted15
variable {K L R:Type} [Field K] [Field L] [Algebra K L]
  [CommRing R] [IsDomain R] [Algebra K R]
set_option linter.style.haveILetI false

def normalizationOver (K R:Type) [Field K] [CommRing R] [IsDomain R] [Algebra K R] :
    Subalgebra K (FractionRing R) := (integralClosure R (FractionRing R)).restrictScalars K
abbrev NormRing (K R:Type) [Field K] [CommRing R] [IsDomain R] [Algebra K R] :=
  ↥(normalizationOver K R)

def normInclude : R→ₐ[K]NormRing K R where
  toFun a := ⟨algebraMap R _ a,isIntegral_algebraMap⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  commutes' c := Subtype.ext (IsScalarTower.algebraMap_apply K R (FractionRing R) c).symm

def normEmbedding (φ:R→ₐ[K]HahnSeries ℤ L) (inj:Function.Injective φ) :
    NormRing K R→ₐ[K]HahnSeries ℤ L :=
  (IsFractionRing.liftAlgHom (K:=FractionRing R) (g:=φ) inj).comp (normalizationOver K R).val

theorem norm_agrees (φ:R→ₐ[K]HahnSeries ℤ L) (inj:Function.Injective φ) (a:R) :
    normEmbedding φ inj (normInclude (K:=K) (R:=R) a)=φ a :=
  IsFractionRing.lift_algebraMap (K:=FractionRing R) (g:=φ.toRingHom) inj a

theorem norm_embed_injective (φ:R→ₐ[K]HahnSeries ℤ L) (inj:Function.Injective φ) :
    Function.Injective (normEmbedding φ inj) :=
  (IsFractionRing.liftAlgHom (K:=FractionRing R) (g:=φ) inj).injective.comp Subtype.val_injective

theorem norm_regular (φ:R→ₐ[K]HahnSeries ℤ L) (inj:Function.Injective φ)
    (reg:∀x,0≤(φ x).orderTop) : ∀x,0≤(normEmbedding φ inj x).orderTop := by
  let ι := normInclude (K:=K) (R:=R)
  have int : ι.toRingHom.IsIntegral := by
    intro y
    exact Algebra.IsIntegral.isIntegral (R:=R) (A:=integralClosure R (FractionRing R)) y
  apply integral_lift_regular ι.toRingHom (normEmbedding φ inj).toRingHom int
  intro a
  exact (norm_agrees φ inj a) ▸ reg a

end EAC.ResultI.Weighted15
end
