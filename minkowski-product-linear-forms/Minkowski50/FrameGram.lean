module

public import Minkowski50.FrameLinear
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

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

lemma vol_stack (X : Matrix I J ℝ) (Y : Matrix K J ℝ) :
    vol X ≤ vol (X.fromRows Y) := by
  have hp : 0 < ((Fintype.card J).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply le_of_mul_le_mul_left _ hp
  rw [gram_formula,gram_formula]
  let f : (J → I) → (J → I ⊕ K) := fun g => Sum.inl ∘ g
  have hf : Function.Injective f := fun g h he => funext (fun i => Sum.inl.inj (congrFun he i))
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s:=univ.image f)
    (fun h => sq_nonneg (minor (X.fromRows Y) h)))
  rw [Finset.sum_image hf.injOn]
  exact le_rfl

lemma vol_orth_add (X Y : Matrix I J ℝ) (h : Xᵀ*Y = 0) : vol X ≤ vol (X+Y) := by
  have he : Yᵀ*X = 0 := by simpa using congrArg Matrix.transpose h
  have hh : vol (X.fromRows Y) = vol (X+Y) := by
    unfold vol
    rw [Matrix.transpose_fromRows,Matrix.fromCols_mul_fromRows,Matrix.transpose_add,
      Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,h,he,add_zero,zero_add]
  exact (vol_stack X Y).trans hh.le

def fit (B : Matrix I J ℝ) (X : Matrix I K ℝ) := (Bᵀ*B)⁻¹ * (Bᵀ*X)
def residual (B : Matrix I J ℝ) (X : Matrix I K ℝ) := X-B*fit B X

lemma fit_orth {B : Matrix I J ℝ} (h : Full B) (X : Matrix I K ℝ) :
    Bᵀ*residual B X = 0 := by
  have hd : IsUnit (Bᵀ*B).det := IsUnit.mk0 _ ((full_pos B).mp h).ne'
  unfold residual fit
  rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hd,
    Matrix.one_mul,sub_self]

lemma gram_split {B : Matrix I J ℝ} (h : Full B) (X : Matrix I K ℝ) :
    vol (B.fromCols X) = vol B * vol (residual B X) := by
  let D := Matrix.fromBlocks (1 : Matrix J J ℝ) (-fit B X) 0 (1 : Matrix K K ℝ)
  have hd : D.det = 1 := by simp [D]
  have he : B.fromCols X * D = B.fromCols (residual B X) := by
    have hD : D = (Matrix.fromCols (Matrix.fromRows (1 : Matrix J J ℝ) (0 : Matrix K J ℝ)) (Matrix.fromRows (-fit B X) 1)) := by
      ext i j; cases i <;> cases j <;> rfl
    rw [hD,Matrix.mul_fromCols,Matrix.fromCols_mul_fromRows,Matrix.fromCols_mul_fromRows,
      Matrix.mul_one,Matrix.mul_zero,add_zero,Matrix.mul_neg,Matrix.mul_one,
      add_comm,←sub_eq_add_neg]
    rfl
  have hev := vol_right (B.fromCols X) D
  rw [he,hd,one_pow,mul_one] at hev
  rw [← hev]
  unfold vol
  rw [Matrix.transpose_fromCols,Matrix.fromRows_mul_fromCols,fit_orth h,
    Matrix.det_fromBlocks_zero₁₂]

lemma residual_mono {B : Matrix I J ℝ} {U : Matrix I K ℝ} (X : Matrix I L ℝ)
    (hb : Full B) (hu : Over B U) : vol (residual B X) ≤ vol (residual U X) := by
  obtain ⟨C,rfl⟩ := hu
  let D := fit B X - C * fit (B*C) X
  have he : residual (B*C) X = residual B X + B*D := by
    unfold residual D
    rw [Matrix.mul_sub,Matrix.mul_assoc B C]
    abel
  have hh : (residual B X)ᵀ * (B*D) = 0 := by
    have h' : (residual B X)ᵀ * B = 0 := by simpa using congrArg Matrix.transpose (fit_orth hb X)
    rw [← Matrix.mul_assoc,h',Matrix.zero_mul]
  rw [he]; exact vol_orth_add _ _ hh

lemma gram_pair {B : Matrix I J ℝ} {U : Matrix I K ℝ} (X : Matrix I L ℝ)
    (hb : Full B) (hu : Full U) (ho : Over B U) :
    vol U * vol (B.fromCols X) ≤ vol (U.fromCols X) * vol B := by
  rw [gram_split hb,gram_split hu]
  calc
    _ ≤ vol U * (vol B * vol (residual U X)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (residual_mono X hb ho) (vol_nn B)) (vol_nn U)
    _ = _ := by ring

end Inhomogeneous.Frame
end
