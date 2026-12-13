module

public import Minkowski50.BlockQR
public import Minkowski50.Saturate
public import Minkowski50.Period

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

structure Link (A : Mat n) (B : Mat r) (C : Mat s) (W : Matrix (Fin r) (Fin s) ℝ) where
  U : Matrix (Fin n) (Fin r ⊕ Fin s) ℝ
  uni : Uni U
  gram : (A*U)ᵀ * (A*U) = (upper B C W)ᵀ * upper B C W

variable {A : Mat n} {B : Mat r} {C : Mat s} {W : Matrix (Fin r) (Fin s) ℝ}

lemma Link.card (h : Link A B C W) : r+s=n := by simpa using h.uni.eq.symm

lemma Link.det (h : Link A B C W) : A.det^2 = B.det^2 * C.det^2 := by
  have he : vol (A*h.U) = vol (upper B C W) := congrArg Matrix.det h.gram
  rwa [h.uni.vol, vol_sq, vol_sq,upper, Matrix.det_fromBlocks_zero₂₁,mul_pow] at he

lemma Link.invert (h : Link A B C W) (ha : A.det ≠ 0) : B.det ≠ 0 ∧ C.det ≠ 0 := by
  have he := (h.det.symm.trans_ne (pow_ne_zero 2 ha))
  exact ⟨fun hb => he (by simp [hb]),fun hc => he (by simp [hc])⟩

lemma sq_gram {P : Matrix (Fin n) J ℝ} (x : J → ℝ) :
    squared (P *ᵥ x) = x ⬝ᵥ (Pᵀ*P) *ᵥ x := by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  simp only [squared,sq,dotProduct]

lemma Link.sq (h : Link A B C W) (x : Vec r) (y : Vec s) :
    squared (A *ᵥ h.U *ᵥ (Sum.elim x y)) =
    squared (B *ᵥ x + W *ᵥ y) + squared (C *ᵥ y) := by
  rw [Matrix.mulVec_mulVec,sq_gram,h.gram,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose,upper,Matrix.fromBlocks_mulVec]
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr, Matrix.zero_mulVec,
    zero_add, squared,_root_.sq]
  rfl

lemma link_of_split (ha : A.det ≠ 0)
    {P : Matrix (Fin n) (Fin r) ℝ} {Q : Matrix (Fin n) (Fin s) ℝ}
    (hu : Uni (P.fromCols Q)) :
    ∃ (B : Mat r) (C : Mat s) (W : Matrix (Fin r) (Fin s) ℝ) (h : Link A B C W),
      h.U = P.fromCols Q ∧ Bᵀ*B = (A*P)ᵀ*(A*P) := by
  obtain ⟨B,C,W,hb,_,hg⟩ := qr (((full_sq _).mpr ha).mul hu.full.head) (A*Q)
  rw [← Matrix.mul_fromCols] at hg
  exact ⟨B,C,W,⟨_,hu,hg.symm⟩,rfl,hb⟩

lemma split_pack (ha : A.det ≠ 0) {Y : Matrix (Fin n) (Fin r) ℝ} (hy : Z Y) (hf : Full Y)
    (hr : r<n) (hs : r+s=n) :
    ∃ (B : Mat r) (C : Mat s) (W : Matrix (Fin r) (Fin s) ℝ) (h : Link A B C W),
      Over Y (h.U.submatrix id Sum.inl) ∧ B.det^2 ≤ vol (A*Y) := by
  obtain ⟨P,Q,hu,ho,hg⟩ := saturated hy hf hr hs
  obtain ⟨B,C,W,h,he,hb⟩ := link_of_split ha hu
  refine ⟨B,C,W,h,?_,?_⟩
  · rw [he]; exact ho
  · rw [←vol_sq,vol,hb];exact hg A

end Inhomogeneous.Frame
end
