module

public import Minkowski50.FrameGram
public import Minkowski50.PackDef
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

open scoped MatrixOrder

def root (P : Matrix I J ℝ) : Matrix J J ℝ := CFC.sqrt (Pᵀ * P)

lemma root_gram (P : Matrix I J ℝ) : (root P)ᵀ * root P = Pᵀ * P := by
  have h : 0 ≤ Pᵀ * P := Matrix.nonneg_iff_posSemidef.mpr
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self P)
  have he : (root P)ᵀ = root P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosSemidef.isHermitian (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg (Pᵀ*P)))
  rw [he]
  exact CFC.sqrt_mul_sqrt_self _ h

def upper (B : Matrix J J ℝ) (C : Matrix K K ℝ) (W : Matrix J K ℝ) : Matrix (J ⊕ K) (J ⊕ K) ℝ :=
  Matrix.fromBlocks B W 0 C

lemma upper_gram (B : Matrix J J ℝ) (C : Matrix K K ℝ) (W : Matrix J K ℝ) :
    (upper B C W)ᵀ * upper B C W =
    Matrix.fromBlocks (Bᵀ*B) (Bᵀ*W) (Wᵀ*B) (Wᵀ*W+Cᵀ*C) := by
  simp [upper, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

lemma qr {P : Matrix I J ℝ} (h : Full P) (Q : Matrix I K ℝ) :
    ∃ (B : Matrix J J ℝ) (C : Matrix K K ℝ) (W : Matrix J K ℝ),
      Bᵀ*B=Pᵀ*P ∧ Cᵀ*C=(residual P Q)ᵀ*residual P Q ∧
      (upper B C W)ᵀ * upper B C W = (P.fromCols Q)ᵀ * (P.fromCols Q) := by
  refine ⟨root P,root (residual P Q),root P * fit P Q,root_gram _,root_gram _,?_⟩
  have h₂ : Pᵀ*Q = Pᵀ*P*fit P Q := by
    have t := fit_orth h Q
    rwa [residual, Matrix.mul_sub, ← Matrix.mul_assoc, sub_eq_zero] at t
  have h₃ : Qᵀ*P=(fit P Q)ᵀ*(Pᵀ*P) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose h₂
  have h₄ : (residual P Q)ᵀ * residual P Q = Qᵀ*Q - (fit P Q)ᵀ*(Pᵀ*P)*fit P Q := by
    rw [show (residual P Q)ᵀ = Qᵀ-(fit P Q)ᵀ*Pᵀ by rw [residual, Matrix.transpose_sub, Matrix.transpose_mul],
      Matrix.sub_mul, Matrix.mul_assoc, fit_orth h, Matrix.mul_zero, sub_zero,
      residual, Matrix.mul_sub, ← Matrix.mul_assoc, h₃]
  rw [Matrix.transpose_fromCols,Matrix.fromRows_mul_fromCols,upper_gram,root_gram,root_gram,h₄,h₂,h₃,
    Matrix.transpose_mul,← Matrix.mul_assoc, root_gram, Matrix.mul_assoc _ _ (root P),root_gram,
    Matrix.mul_assoc _ _ (root P * _),← Matrix.mul_assoc (root P)ᵀ,root_gram,← Matrix.mul_assoc]
  simp only [Matrix.mul_assoc,add_sub_cancel]

end Inhomogeneous.Frame
end
