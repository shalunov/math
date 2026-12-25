import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The row-by-column pairing for the four-block strictly triangular construction. -/
noncomputable section
namespace Width15103
universe u v
variable {I : Type u} {K : Type v} [Field K]

def dot : (I →₀ K) →ₗ[K] (I →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K (fun i ↦ Finsupp.lapply i)

@[simp] theorem dot_single (i : I) (x : I →₀ K) : dot (Finsupp.single i 1) x = x i := by
  simp [dot]

end Width15103
