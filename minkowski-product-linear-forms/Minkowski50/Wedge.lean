module

public import Minkowski50.Orbit
public import Minkowski50.FlagFixed
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Analysis.Matrix.PosDef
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

def vol (X : Matrix I J ℝ) : ℝ := (Xᵀ * X).det

def minor (X : Matrix I J ℝ) (h : J → I) := (X.submatrix h id).det

lemma det_sum_minor (X : Matrix J I ℝ) (Y : Matrix I J ℝ) :
    (X*Y).det = ∑ h : J → I, (∏ j, X j (h j)) * minor Y h := by
  let D := (Matrix.detRowAlternating (n:=J) (R:=ℝ)).toMultilinearMap
  have he : D (fun j => ∑ i, X j i • Y i) = (X*Y).det := by
    have hr : (fun j => ∑ i, X j i • Y i) = X*Y := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hr]; rfl
  rw [← he, MultilinearMap.map_sum (α:=fun _ => I)]
  apply Finset.sum_congr rfl
  intro h _
  exact D.map_smul_univ (fun j => X j (h j)) (fun j => Y (h j))

lemma minor_mul (X : Matrix K I ℝ) (Y : Matrix I J ℝ) (h : J → K) :
    minor (X*Y) h = ∑ g : J → I, (∏ j, X (h j) (g j)) * minor Y g := by
  unfold minor
  rw [Matrix.submatrix_mul X Y h id id Function.bijective_id,Matrix.submatrix_id_id]
  exact det_sum_minor _ _

theorem gram_formula (X : Matrix I J ℝ) :
    ((Fintype.card J).factorial : ℝ) * vol X = ∑ h : J → I, minor X h ^ 2 := by
  let f : (J → I) → ℝ := fun h => (∏ j, X (h j) j) * minor X h
  have he (σ : Equiv.Perm J) : vol X = ∑ h : J → I, f (h ∘ σ) := by
    rw [show (∑ h : J → I, f (h ∘ σ)) = ∑ h : J → I, f h from
      (Equiv.arrowCongr σ.symm (Equiv.refl I)).sum_comp f]
    exact det_sum_minor Xᵀ X
  calc
    _ = ∑ σ : Equiv.Perm J, vol X := by simp [Fintype.card_perm]
    _ = ∑ σ : Equiv.Perm J, ∑ h : J → I, f (h ∘ σ) := Finset.sum_congr rfl (fun σ _ => he σ)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [sq]
      conv_rhs => lhs; unfold minor; rw [Matrix.det_apply']
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      have hm : minor X (h ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * minor X h :=
        Matrix.det_permute σ (X.submatrix h id)
      simp only [f,hm,Function.comp_apply,Matrix.submatrix_apply,id_eq]
      ring

lemma minor_sq_le (X : Matrix I J ℝ) (h : J → I) :
    minor X h ^ 2 ≤ ((Fintype.card J).factorial : ℝ) * vol X := by
  rw [gram_formula]
  exact Finset.single_le_sum (f:=fun h => minor X h ^ 2) (fun _ _ => sq_nonneg _) (mem_univ h)

lemma vol_nn (X : Matrix I J ℝ) : 0 ≤ vol X := by
  have hp : 0 < ((Fintype.card J).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply nonneg_of_mul_nonneg_right _ hp
  rw [gram_formula]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma vol_pos_iff (X : Matrix I J ℝ) : 0 < vol X ↔ ∃ h, minor X h ≠ 0 := by
  have hp : 0 < ((Fintype.card J).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  constructor
  · intro h
    by_contra! hn
    have hs := mul_pos hp h
    rw [gram_formula] at hs
    simp [hn] at hs
  · rintro ⟨h,hh⟩
    exact pos_of_mul_pos_right ((sq_pos_of_ne_zero hh).trans_le (minor_sq_le X h)) hp.le

lemma minor_right (X : Matrix I J ℝ) (Y : Matrix J J ℝ) (h : J → I) :
    minor (X*Y) h = minor X h * Y.det := by
  unfold minor
  rw [Matrix.submatrix_mul X Y h id id Function.bijective_id,Matrix.submatrix_id_id,Matrix.det_mul]

lemma vol_right (X : Matrix I J ℝ) (Y : Matrix J J ℝ) : vol (X*Y) = vol X * Y.det^2 := by
  unfold vol
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose]
  ring

end Inhomogeneous.Frame
end
