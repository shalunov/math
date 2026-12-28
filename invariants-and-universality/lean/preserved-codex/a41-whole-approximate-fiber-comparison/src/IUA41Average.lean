import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace IUA41

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I J : Type} [AddCommGroup I] [AddCommGroup J] [Fintype I] [Fintype J]

/-- A finite family of involutive real Hilbert isometries forming an additive action. -/
structure Flips (I E : Type) [AddCommGroup I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  op : I → E →ₗᵢ[ℝ] E
  zero : ∀ x, op 0 x = x
  plus : ∀ i j x, op (i+j) x = op i (op j x)
  inv : ∀ i x, op i (op i x) = x

namespace Flips

variable (A : Flips I E)

def avg : E →L[ℝ] E :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i : I, (A.op i).toContinuousLinearMap

theorem value (x : E) :
    A.avg x = (Fintype.card I : ℝ)⁻¹ • ∑ i, A.op i x := by
  simp [avg]

theorem fixed (i : I) (x : E) : A.op i (A.avg x) = A.avg x := by
  rw [value, map_smul, map_sum]
  simp_rw [← A.plus]
  exact congrArg _ (Equiv.sum_comp (Equiv.addLeft i) (fun j => A.op j x))

theorem of_fixed (x : E) (h : ∀ i, A.op i x = x) : A.avg x = x := by
  have : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [value]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ this]

theorem idempotent (x : E) : A.avg (A.avg x) = A.avg x :=
  A.of_fixed _ (fun i => A.fixed i x)

theorem symm (x y : E) : ⟪A.avg x, y⟫ = ⟪x, A.avg y⟫ := by
  rw [value, value, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ⟪A.op i x, A.op i (A.op i y)⟫ := by rw [A.inv]
    _ = _ := (A.op i).inner_map_map _ _

theorem sq (x : E) : ‖A.avg x‖^2 = ⟪x, A.avg x⟫ := by
  rw [← real_inner_self_eq_norm_sq, A.symm, A.idempotent]

theorem residual (x : E) : ‖x - A.avg x‖^2 = ⟪x, x - A.avg x⟫ := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, A.sq]
  ring

theorem tendsto_avg {x : ℕ → E}
    (h : ∀ i, Tendsto (fun n => A.op i (x n) - x n) atTop (𝓝 0)) :
    Tendsto (fun n => A.avg (x n) - x n) atTop (𝓝 0) := by
  have nz : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have e (n : ℕ) : A.avg (x n) - x n =
      (Fintype.card I : ℝ)⁻¹ • ∑ i, (A.op i (x n) - x n) := by
    rw [value, Finset.sum_sub_distrib, smul_sub, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ nz]
  simp_rw [e]
  have z := (tendsto_finsetSum Finset.univ (fun i _ => h i)).const_smul (Fintype.card I : ℝ)⁻¹
  simpa using z

end Flips
end IUA41
