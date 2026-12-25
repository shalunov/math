import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.LocallyConstant.Algebra

open scoped TensorProduct

namespace InvariantsUniversality.ResidualDetector

noncomputable section

universe uR uM uX uI uJ

variable {R : Type uR} {M : Type uM} {X : Type uX} {I : Type uI} {J : Type uJ}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]
variable [TopologicalSpace X]

/-- Give the tensor product its actual coefficient roster, indexed by the
given basis of the ordinary `LocallyConstant` scalar module. -/
def actualLocallyConstantTensorCoefficients (b : Module.Basis I R (LocallyConstant X R)) :
    M ⊗[R] LocallyConstant X R ≃ₗ[R] (I →₀ M) := by
  classical
  exact TensorProduct.equivFinsuppOfBasisRight b

theorem actualLocallyConstantTensorCoefficients_tmul_coord
    (b : Module.Basis I R (LocallyConstant X R)) (m : M) (a : LocallyConstant X R) (i : I) :
    actualLocallyConstantTensorCoefficients b (m ⊗ₜ[R] a) i = b.repr a i • m := by
  classical
  exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply b m a i

theorem actualLocallyConstantTensorCoefficients_tmul_basis
    (b : Module.Basis I R (LocallyConstant X R)) (m : M) (i : I) :
    actualLocallyConstantTensorCoefficients b (m ⊗ₜ[R] b i) = Finsupp.single i m := by
  classical
  change TensorProduct.equivFinsuppOfBasisRight b (m ⊗ₜ[R] b i) = _
  rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul, b.repr_self,
    Finsupp.mapRange_single, one_smul]

theorem actualLocallyConstantTensorCoefficients_const
    (b : Module.Basis I R (LocallyConstant X R)) (i₀ : I) (hOne : b i₀ = 1) (m : M) :
    actualLocallyConstantTensorCoefficients b (m ⊗ₜ[R] (1 : LocallyConstant X R)) =
      Finsupp.single i₀ m := by
  rw [← hOne, actualLocallyConstantTensorCoefficients_tmul_basis]

/-- Applying a coefficient map before or after taking basis coefficients
gives the same entire finitely supported function, not just the same range. -/
theorem actualLocallyConstantTensorCoefficients_naturality
    (b : Module.Basis I R (LocallyConstant X R)) (f : M →ₗ[R] M) :
    (actualLocallyConstantTensorCoefficients b).toLinearMap.comp
        (TensorProduct.map f (LinearMap.id : LocallyConstant X R →ₗ[R] LocallyConstant X R)) =
      (Finsupp.mapRange.linearMap f).comp
        (actualLocallyConstantTensorCoefficients b).toLinearMap := by
  apply TensorProduct.ext'
  intro m a
  apply Finsupp.ext
  intro i
  change actualLocallyConstantTensorCoefficients b
      ((TensorProduct.map f (LinearMap.id : LocallyConstant X R →ₗ[R] LocallyConstant X R))
        (m ⊗ₜ[R] a)) i =
    f (actualLocallyConstantTensorCoefficients b (m ⊗ₜ[R] a) i)
  simp only [TensorProduct.map_tmul, LinearMap.id_apply,
    actualLocallyConstantTensorCoefficients_tmul_coord, map_smul]

/-- An actual injection of basis rosters acts by extension of the same
finite support. This does not choose or relabel a different coefficient. -/
def actualCoefficientRosterInclusion (e : I ↪ J) :
    (I →₀ M) →ₗ[R] (J →₀ M) :=
  Finsupp.lmapDomain M R e

theorem actualCoefficientRosterInclusion_injective (e : I ↪ J) :
    Function.Injective (actualCoefficientRosterInclusion (R := R) (M := M) e) :=
  Finsupp.mapDomain_injective e.injective

theorem actualCoefficientRosterInclusion_single (e : I ↪ J) (i : I) (m : M) :
    actualCoefficientRosterInclusion (R := R) (M := M) e (Finsupp.single i m) =
      Finsupp.single (e i) m :=
  Finsupp.mapDomain_single

theorem actualCoefficientRosterInclusion_naturality (e : I ↪ J) (f : M →ₗ[R] M) :
    (actualCoefficientRosterInclusion (R := R) (M := M) e).comp (Finsupp.mapRange.linearMap f) =
      (Finsupp.mapRange.linearMap f).comp (actualCoefficientRosterInclusion (R := R) (M := M) e) := by
  apply LinearMap.ext
  intro a
  exact Finsupp.mapDomain_mapRange e a f f.map_zero f.map_add

/-- The designated constant coefficient stays the same under the original
pointed roster inclusion. -/
theorem actualCoefficientRosterInclusion_tensor_const (e : I ↪ J) (i₀ : I) (j₀ : J)
    (he : e i₀ = j₀) (b : Module.Basis I R (LocallyConstant X R)) (hOne : b i₀ = 1) (m : M) :
    actualCoefficientRosterInclusion (R := R) (M := M) e
        (actualLocallyConstantTensorCoefficients b (m ⊗ₜ[R] (1 : LocallyConstant X R))) =
      Finsupp.single j₀ m := by
  rw [actualLocallyConstantTensorCoefficients_const b i₀ hOne,
    actualCoefficientRosterInclusion_single, he]

#print axioms actualLocallyConstantTensorCoefficients_tmul_basis
#print axioms actualLocallyConstantTensorCoefficients_naturality
#print axioms actualCoefficientRosterInclusion_injective
#print axioms actualCoefficientRosterInclusion_naturality
#print axioms actualCoefficientRosterInclusion_tensor_const

end
end InvariantsUniversality.ResidualDetector
