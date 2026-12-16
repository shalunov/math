module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Every finite local linear map can be rescaled by a strictly positive
number to become the success branch of a local quantum instrument. -/
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace Marginal.Seed
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]

def scale (M : Matrix Y X ℂ) : ℝ := (‖Mᴴ * M‖ + 1)⁻¹
def localOp (M : Matrix Y X ℂ) : Matrix Y X ℂ := scale M • M
def failure (M : Matrix Y X ℂ) : Matrix X X ℂ := CFC.sqrt (1 - (localOp M)ᴴ * localOp M)

lemma scale_pos (M : Matrix Y X ℂ) : 0 < scale M := by unfold scale; positivity

lemma contraction (M : Matrix Y X ℂ) : (localOp M)ᴴ * localOp M ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (posSemidef_conjTranspose_mul_self _).nonneg).mp
  rw [localOp,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    norm_smul,norm_smul,Real.norm_of_nonneg (scale_pos M).le]
  unfold scale
  have hn := norm_nonneg (Mᴴ * M)
  have hp : 0 < ‖Mᴴ*M‖+1 := by positivity
  field_simp
  nlinarith

lemma local_complete (M : Matrix Y X ℂ) :
    (localOp M)ᴴ * localOp M + (failure M)ᴴ * failure M = 1 := by
  have ht : (failure M)ᴴ = failure M :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  rw [ht,failure,CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr (contraction M)), add_sub_cancel]

#print axioms local_complete
end Marginal.Seed
end
