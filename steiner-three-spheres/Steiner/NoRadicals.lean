module
public import Steiner.SplittingGroup
public import Steiner.ResidueQuintic
public import Steiner.GeometricOctic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

noncomputable section
namespace Steiner
open Polynomial Elim

namespace Arithmetic.Certificate
variable {f : ℤ[X]} (h : Certificate f)
include h

theorem nonsolvable :
    ¬ Group.IsSolvable (f.integralNormalization.map (algebraMap ℤ ℚ)).Gal := by
  have h5 := divisibleFive (monic_integralNormalization h.nonzero) h.residue
  exact notSolvableAux _ h.irred (SplittingField.splits _) (by
    rw [(monic_integralNormalization h.nonzero).natDegree_map, natDegree_integralNormalization,h.deg]) h5

theorem noRadicalRoot {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] {x : K}
    (he : aeval x f = 0) : x ∉ solvableByRad ℚ K := by
  intro hx
  have hy := integralNormalization_aeval_eq_zero he (by
    intro z hz
    simpa using hz)
  have hr : (algebraMap ℤ K f.leadingCoeff) * x ∈ solvableByRad ℚ K :=
    mul_mem (by simp) hx
  apply h.nonsolvable
  exact isSolvable_gal_of_irreducible hr h.irred (by rw [aeval_map_algebraMap]; exact hy)

end Arithmetic.Certificate

namespace Disphenoid

/-- Radical extraction via arbitrary complex intermediate values is allowed. -/
theorem octic_not_radical {z : ℂ} (hz : octic z = 0) : z ∉ solvableByRad ℚ ℂ := by
  apply Arithmetic.exampleCertificate.noRadicalRoot
  unfold Arithmetic.examplePoly
  change (aeval z).toRingHom (octic (X : ℤ[X])) = 0
  rw [Arithmetic.octic_naturality]
  simpa using hz

theorem no_radical_solution (S : T.Inclusive) :
    ∃ b ∈ S.val, (b.radius : ℂ) ∉ solvableByRad ℚ ℂ := by
  obtain ⟨b,hb,h⟩ := root_of_inclusive S
  refine ⟨b,hb,?_⟩
  intro he
  have h' := congrArg Complex.ofRealHom h
  rw [Arithmetic.octic_naturality,map_zero,map_sub,map_one] at h'
  exact octic_not_radical h' (sub_mem (one_mem _) he)

/-- Four inclusive and four strict triples, yet every triple has a radius
not expressible by radicals over the rationals. -/
theorem obstruction :
    Nat.card T.Strict = 4 ∧ Nat.card T.Inclusive = 4 ∧
    ∀ S : T.Inclusive, ∃ b ∈ S.val, (b.radius : ℂ) ∉ solvableByRad ℚ ℂ :=
  ⟨counts.2.1,counts.2.2,no_radical_solution⟩

end Disphenoid
end Steiner
