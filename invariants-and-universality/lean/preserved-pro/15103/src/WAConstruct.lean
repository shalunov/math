import WALayer
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace Width
universe u
open Cardinal

theorem paths_rank (k I : Type u) [Field k] [Infinite I] :
    Module.rank k (Paths k I) = #I := by
  have h := aleph0_le_mk I
  simp only [Paths, rank_prod', rank_finsupp_self', Module.rank_self, add_one_eq h, add_eq_self h]

/-- The four-block algebra, with its product or its alternating commutator,
has a nonzero active diagonal and a single central coordinate for all triple products. -/
theorem paths_witness (k I : Type u) [Field k] [Infinite I] (lie : Bool) :
    ∃ (m : Paths k I →ₗ[k] Paths k I →ₗ[k] Paths k I) (z : Paths k I),
      (Module.rank k (Paths k I) = #I) ∧
      (if lie then (∀ x, m x x = 0) ∧
        (∀ x y t, m (m x y) t + m (m y t) x + m (m t x) y = 0)
       else ∀ x y t, m (m x y) t = m x (m y t)) ∧
      AlgDiag m I ∧ z ≠ 0 ∧ (∀ x, m z x = 0 ∧ m x z = 0) ∧
      (∀ x y t, ∃ c : k, m (m x y) t = c • z) := by
  refine ⟨Paths.combine lie, Paths.top, paths_rank k I, ?_, Paths.diagonal lie,
    Paths.top_ne, Paths.top_killed lie, Paths.layer lie⟩
  cases lie
  · exact Paths.assoc
  · exact ⟨Paths.alternating, Paths.jacobi⟩

end Width
