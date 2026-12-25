import IUPrinted15121ActualTensorEvaluationInjectiveByJointClopenCells
import IUPrinted15121ActualLocallyConstantTensorCoefficientBasisAndRoster

open Module
open scoped TensorProduct

namespace InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

universe u v w u' i j
noncomputable section

variable {R : Type v} [CommRing R] [Finite R] {M : Type w} [AddCommGroup M] [Module R M] [Finite M]
variable {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]
variable {I : Type i} {J : Type j}

/-- Taking actual coefficients of an actual M-valued function, via
the proved evaluation equivalence. -/
def coordinates (b : Basis I R (LocallyConstant X R)) : LocallyConstant X M ≃ₗ[R] (I →₀ M) :=
  (actualTensorEvaluationEquiv (R := R) (M := M) (X := X)).symm.trans
    (actualLocallyConstantTensorCoefficients b)

theorem coordinates_const (b : Basis I R (LocallyConstant X R)) (i₀ : I)
    (h₀ : b i₀ = 1) (a : M) :
    coordinates b (LocallyConstant.const X a) = Finsupp.single i₀ a := by
  let E := actualTensorEvaluationEquiv (R := R) (M := M) (X := X)
  have ht : E.symm (LocallyConstant.const X a) = a ⊗ₜ[R] (1 : LocallyConstant X R) := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact LocallyConstant.ext (fun _ => (one_smul R a).symm)
  change actualLocallyConstantTensorCoefficients b (E.symm (LocallyConstant.const X a)) = _
  rw [ht]
  exact actualLocallyConstantTensorCoefficients_const b i₀ h₀ a

theorem coordinates_map (b : Basis I R (LocallyConstant X R)) (f : M →ₗ[R] M)
    (a : LocallyConstant X M) :
    coordinates b (a.map f) = Finsupp.mapRange.linearMap f (coordinates b a) := by
  let E := actualTensorEvaluationEquiv (R := R) (M := M) (X := X)
  have ht : E.symm (a.map f) = TensorProduct.map f LinearMap.id (E.symm a) := by
    apply E.injective
    rw [E.apply_symm_apply]
    apply LocallyConstant.ext
    intro x
    change f (a x) = actualTensorEvaluation (TensorProduct.map f LinearMap.id (E.symm a)) x
    have he : actualTensorEvaluation (E.symm a) x = a x :=
      congrArg (fun f : LocallyConstant X M => f x) (E.apply_symm_apply a)
    exact ((actualTensorEvaluation_natural f (E.symm a) x).trans (congrArg f he)).symm
  change actualLocallyConstantTensorCoefficients b (E.symm (a.map f)) =
    Finsupp.mapRange.linearMap f (actualLocallyConstantTensorCoefficients b (E.symm a))
  rw [ht]
  exact congrArg (fun F : _ →ₗ[R] (I →₀ M) => F (E.symm a))
    (actualLocallyConstantTensorCoefficients_naturality b f)

/-- Extend by zero along the actual coefficient-index injection,
through the exact comparison on each Stone space. -/
def pointedPowerModuleMap (b : Basis I R (LocallyConstant X R))
    (c : Basis J R (LocallyConstant Y R)) (e : I ↪ J) :
    LocallyConstant X M →ₗ[R] LocallyConstant Y M :=
  (coordinates c).symm.toLinearMap.comp
    ((actualCoefficientRosterInclusion (R := R) (M := M) e).comp (coordinates b).toLinearMap)

theorem pointedPowerModuleMap_injective (b : Basis I R (LocallyConstant X R))
    (c : Basis J R (LocallyConstant Y R)) (e : I ↪ J) :
    Function.Injective (pointedPowerModuleMap (M := M) b c e) :=
  (coordinates c).symm.injective.comp
    ((actualCoefficientRosterInclusion_injective (R := R) e).comp (coordinates b).injective)

private theorem coordinates_pointed_map (b : Basis I R (LocallyConstant X R))
    (c : Basis J R (LocallyConstant Y R)) (e : I ↪ J) (a : LocallyConstant X M) :
    coordinates c (pointedPowerModuleMap b c e a) =
      actualCoefficientRosterInclusion (R := R) e (coordinates b a) :=
  (coordinates c).apply_symm_apply _

theorem pointedPowerModuleMap_const (b : Basis I R (LocallyConstant X R))
    (c : Basis J R (LocallyConstant Y R)) (e : I ↪ J) (i₀ : I) (j₀ : J)
    (h₀ : b i₀ = 1) (h₁ : c j₀ = 1) (he : e i₀ = j₀) (a : M) :
    pointedPowerModuleMap b c e (LocallyConstant.const X a) = LocallyConstant.const Y a := by
  apply (coordinates c).injective
  rw [coordinates_pointed_map,coordinates_const b i₀ h₀,
    coordinates_const c j₀ h₁,actualCoefficientRosterInclusion_single,he]

theorem pointedPowerModuleMap_commutes (b : Basis I R (LocallyConstant X R))
    (c : Basis J R (LocallyConstant Y R)) (e : I ↪ J) (f : M →ₗ[R] M)
    (a : LocallyConstant X M) :
    pointedPowerModuleMap b c e (a.map f) = (pointedPowerModuleMap b c e a).map f := by
  apply (coordinates c).injective
  rw [coordinates_pointed_map,coordinates_map b f,coordinates_map c f,coordinates_pointed_map]
  exact congrArg (fun F : (I →₀ M) →ₗ[R] (J →₀ M) => F (coordinates b a))
    (actualCoefficientRosterInclusion_naturality e f)

end
end InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.pointedPowerModuleMap_const
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.pointedPowerModuleMap_commutes
