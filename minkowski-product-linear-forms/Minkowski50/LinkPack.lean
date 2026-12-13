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

lemma vol_tri (hb : B.det ≠ 0) (D : Matrix I J ℝ) (T : Matrix (Fin r) J ℝ) :
    vol (Matrix.fromBlocks B T 0 D) = B.det^2 * vol D := by
  let S := upper (1 : Mat r) (1 : Matrix J J ℝ) (-(B⁻¹ * T))
  have hs : S.det = 1 := by simp [S,upper]
  have hm : Matrix.fromBlocks B T 0 D * S = Matrix.fromBlocks B 0 0 D := by
    simp [S,upper,Matrix.fromBlocks_multiply,←Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      (IsUnit.mk0 _ hb)]
  have h := vol_right (Matrix.fromBlocks B T 0 D) S
  rw [hs,one_pow,mul_one,hm] at h
  rw [←h, ←vol_sq]
  simp [vol, Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply]

lemma Link.metric (h : Link A B C W) (X : Matrix (Fin r ⊕ Fin s) J ℝ) :
    (A*(h.U*X))ᵀ * (A*(h.U*X)) = (upper B C W*X)ᵀ * (upper B C W*X) := by
  have ht {D : Type} [Fintype D] (P : Matrix D (Fin r ⊕ Fin s) ℝ) :
      (P*X)ᵀ*(P*X) = Xᵀ*((Pᵀ*P)*X) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc,Matrix.mul_assoc Pᵀ]
  rw [← Matrix.mul_assoc A h.U X, ht, ht, h.gram]

lemma Link.vol_child (h : Link A B C W) (X : Matrix (Fin r ⊕ Fin s) J ℝ) (hz : Z X)
    (hp : 0 < vol (upper B C W * X)) :
    ∃ p : Pack n, p.k = Fintype.card J ∧ Frame.gram A p = vol (upper B C W * X) := by
  have hh : vol (A*(h.U*X)) = vol (upper B C W * X) := congrArg Matrix.det (h.metric X)
  obtain ⟨p,hp',he⟩ := convert_frame A (h.U*X) (h.uni.z.mul hz)
    ((full_pos _).mpr (hh.symm ▸ hp)).right
  exact ⟨p,hp',he.trans hh⟩

lemma Link.child_B (h : Link A B C W) (ha : A.det ≠ 0) (p : Pack r) :
    ∃ q : Pack n, q.k = p.k ∧ Frame.gram A q = Frame.gram B p := by
  let X := p.X.fromRows (0 : Matrix (Fin s) (Fin p.k) ℝ)
  have hz : Z X := by
    rintro (i|i) j
    · exact p.z i j
    · exact ⟨0,by simp [X]⟩
  have he : upper B C W * X = (B*p.X).fromRows (0:Matrix (Fin s) (Fin p.k) ℝ) := by
    have h0 : upper B C W = Matrix.fromCols (B.fromRows (0:Matrix (Fin s) (Fin r) ℝ))
      (W.fromRows C) := by ext i j;cases i <;> cases j <;> rfl
    rw [h0,show X = p.X.fromRows (0 : Matrix (Fin s) (Fin p.k) ℝ) from rfl,Matrix.fromCols_mul_fromRows,Matrix.fromRows_mul]
    simp
  have hv : vol (upper B C W*X) = Frame.gram B p := by
    rw [he,vol, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
    simp [Frame.gram,vol]
  have hp : 0 < vol (upper B C W*X) := hv.symm ▸ gram_pos (h.invert ha).1 p
  simpa only [hv, Fintype.card_fin] using h.vol_child X hz hp

lemma Link.child_C (h : Link A B C W) (ha : A.det ≠ 0) (p : Pack s) :
    ∃ q : Pack n, q.k = r+p.k ∧ Frame.gram A q = B.det^2 * Frame.gram C p := by
  let X := Matrix.fromBlocks (1 : Mat r) 0 0 p.X
  have hz : Z X := by
    rintro (i|i) (j|j)
    · exact Z.one i j
    · exact ⟨0,by simp [X]⟩
    · exact ⟨0,by simp [X]⟩
    · exact p.z i j
  have he : upper B C W * X = Matrix.fromBlocks B (W*p.X) 0 (C*p.X) := by
    simp [X,upper,Matrix.fromBlocks_multiply]
  have hv : vol (upper B C W*X) = B.det^2 * Frame.gram C p := by
    rw [he,vol_tri (h.invert ha).1];rfl
  have hp : 0 < vol (upper B C W*X) := by
    rw [hv]
    exact mul_pos (sq_pos_of_ne_zero (h.invert ha).1) (gram_pos (h.invert ha).2 p)
  simpa only [hv,Fintype.card_sum,Fintype.card_fin] using h.vol_child X hz hp

def whole (n : ℕ) : Pack n := ⟨n,1,Z.one, Uni.one.full⟩

@[simp] lemma gram_whole (A : Mat n) : Frame.gram A (whole n) = A.det^2 := by
  change vol (A*(1 : Mat n)) = _
  rw [Matrix.mul_one,vol_sq]

lemma Link.lower_B (h : Link A B C W) (ha : A.det ≠ 0) (hl : Lower A) : Lower B := by
  intro p
  obtain ⟨q,_,he⟩ := h.child_B ha p
  rw [←he];exact hl q

lemma Link.lower_C (h : Link A B C W) (ha : A.det ≠ 0) (hl : Lower A) (hb : B.det^2 = 1) :
    Lower C := by
  intro p
  obtain ⟨q,_,he⟩ := h.child_C ha p
  rw [hb,one_mul] at he
  rw [←he];exact hl q

end Inhomogeneous.Frame
end
