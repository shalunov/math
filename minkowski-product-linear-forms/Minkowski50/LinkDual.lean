module

public import Minkowski50.StaMin
public import Minkowski50.RoundLink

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

variable {A : Mat n} {B : Mat r} {C : Mat s} {W : Matrix (Fin r) (Fin s) ℝ}

lemma inv_gram {X : Matrix I J ℝ} {Y : Matrix J I ℝ}
    (h : X*Y = 1) (h' : Y*X = 1) :
    (Xᵀ*X)⁻¹ = Y*Yᵀ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, ← Matrix.transpose_mul,h,
    Matrix.transpose_one, Matrix.one_mul,h']

lemma gram_perm {X : Matrix I J ℝ} (e : K ≃ J) :
    (X.submatrix id e)ᵀ * (X.submatrix id e) = (Xᵀ*X).submatrix e e := by
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul Xᵀ X e id e Function.bijective_id]

lemma gram_perm₂ {X : Matrix I J ℝ} (e : K ≃ J) (f : L ≃ I) :
    (X.submatrix f e)ᵀ * (X.submatrix f e) = (Xᵀ*X).submatrix e e := by
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]

lemma upper_inv (hb : B.det ≠ 0) (hc : C.det ≠ 0) (W : Matrix (Fin r) (Fin s) ℝ) :
    upper B⁻¹ C⁻¹ (-(B⁻¹ * W * C⁻¹)) * upper B C W = 1 := by
  rw [upper,upper,Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hb),
    Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hc),Matrix.mul_zero,Matrix.neg_mul,Matrix.mul_assoc (B⁻¹*W) _ C,
    Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hc)]
  simp

lemma swap_upper (B : Mat r) (C : Mat s) (W : Matrix (Fin r) (Fin s) ℝ) :
    (upper B C W)ᵀ.submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) =
      upper Cᵀ Bᵀ Wᵀ := by
  ext i j; cases i <;> cases j <;> rfl

def Link.flip (h : Link A B C W) (ha : A.det ≠ 0) :
    Link (dual A) (dual C) (dual B) (-(B⁻¹*W*C⁻¹))ᵀ := by
  let e := Equiv.sumComm (Fin s) (Fin r)
  refine ⟨_,h.uni.backwards.transpose.cut e,?_⟩
  let N := upper B⁻¹ C⁻¹ (-(B⁻¹ * W * C⁻¹))
  have hn : N * upper B C W = 1 := upper_inv (h.invert ha).1 (h.invert ha).2 _
  have hx : (A*h.U) * (back h.U*A⁻¹) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc h.U,h.uni.rightInv,Matrix.one_mul,
      Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ ha)]
  have hy := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.uni.eq)).mp hx
  have hh : (back h.U * A⁻¹) * (back h.U*A⁻¹)ᵀ = N*Nᵀ := by
    rw [← inv_gram hx hy, h.gram]
    exact inv_gram ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mpr hn) hn
  have hd : dual A * ((back h.U)ᵀ.submatrix id e) =
      (back h.U * A⁻¹)ᵀ.submatrix id e := by
    rw [Matrix.transpose_mul, Matrix.submatrix_mul _ _ id id e Function.bijective_id,
       Matrix.submatrix_id_id]; rfl
  have hswap : upper (dual C) (dual B) (-(B⁻¹*W*C⁻¹))ᵀ = Nᵀ.submatrix e e :=
    (swap_upper B⁻¹ C⁻¹ _).symm
  rw [hd,hswap,gram_perm,gram_perm₂,Matrix.transpose_transpose, Matrix.transpose_transpose,hh]

lemma Link.min_le (h : Link A B C W) (hr : 0 < r) :
    short A ≤ short B := by
  refine short_ge hr B ?_
  intro x hx hne
  have hh := h.length hx zzero (Or.inl hne)
  rwa [Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero,
    show squared (0:Vec s) = 0 by simp [squared],add_zero] at hh

lemma Link.dual_min_le (h : Link A B C W) (ha : A.det ≠ 0) (hs : 0 < s) :
    short (dual A) ≤ short (dual C) := (h.flip ha).min_le hs

lemma dual_ne (ha : A.det ≠ 0) : (dual A).det ≠ 0 := by
  simp [dual, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,ha]

lemma dual_dual (ha : A.det ≠ 0) : dual (dual A) = A := by
  rw [dual,dual,← Matrix.transpose_nonsing_inv,Matrix.nonsing_inv_nonsing_inv _
    (IsUnit.mk0 _ ha), Matrix.transpose_transpose]

end Inhomogeneous.Frame
end
