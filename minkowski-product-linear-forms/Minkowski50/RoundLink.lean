module

public import Minkowski50.ShortLink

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

lemma round_one {D : Mat 1} (hd : D.det ≠ 0) (v : Vec 1) :
    ∃ x : Vec 1, ZVec x ∧ squared (D *ᵥ x + v) ≤ D.det^2 / 4 := by
  let y := D⁻¹ *ᵥ v
  let x : Vec 1 := fun i => (-(round (y i)) : ℤ)
  have he : D *ᵥ y = v := by
    rw [show y = D⁻¹ *ᵥ v from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (IsUnit.mk0 _ hd), Matrix.one_mulVec]
  have hb : |(x+y) 0| ≤ 1/2 := by
    simpa only [Pi.add_apply, x, Int.cast_neg, neg_add_eq_sub] using abs_sub_round (y 0)
  refine ⟨x,fun i => ⟨-round (y i), rfl⟩,?_⟩
  have hh : (x+y) 0 ^2 ≤ (1/2:ℝ)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb _
  rw [← he, ← Matrix.mulVec_add, one_len]
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg D.det)]

lemma Link.quotient {D : Mat 1} {V : Matrix (Fin 1) (Fin s) ℝ}
    (h : Link A D C V) (hs : 0 < s) (ha : A.det ≠ 0) :
    short A - D.det^2 / 4 ≤ short C := by
  apply short_ge hs
  intro y hy hn
  obtain ⟨x,hx,hh⟩ := round_one (h.invert ha).1 (V *ᵥ y)
  linarith [h.length hx hy (Or.inr hn)]

lemma Uni.upper {T : Matrix I I ℝ} {V : Matrix J J ℝ}
    (ht : Uni T) (hv : Uni V) {Y : Matrix I J ℝ} (hy : Z Y) :
    Uni (Frame.upper T V Y) := by
  refine ⟨rfl,?_,?_⟩
  · rintro (i|i) (j|j)
    · exact ht.z i j
    · exact hy i j
    · exact ⟨0,by simp [Frame.upper]⟩
    · exact hv.z i j
  · rw [vol_sq,Frame.upper,Matrix.det_fromBlocks_zero₂₁, mul_pow,←vol_sq,←vol_sq,
       ht.unit,hv.unit,one_mul]

def Width (A : Mat n) (M : ℝ) := ∀ i, squared (A.col i) ≤ M

def Reduced (A : Mat n) (M : ℝ) := ∃ U : Mat n, Uni U ∧ Width (A*U) M

lemma Link.lift {D : Mat 1} {V : Matrix (Fin 1) (Fin s) ℝ}
    (h : Link A D C V) (ha : A.det ≠ 0) {m : ℝ} (hm : 0 ≤ m)
    (hc : Reduced C m) : Reduced A (D.det^2+m) := by
  obtain ⟨N,hu,hb⟩ := hc
  choose f hf he using fun j => round_one (h.invert ha).1 (V *ᵥ N.col j)
  let Y : Matrix (Fin 1) (Fin s) ℝ := Matrix.of fun i j => f j i
  let H := upper (1:Mat 1) N Y
  have hH : Uni H := Uni.one.upper hu (fun i j => hf j i)
  have hp := h.uni.mul hH
  let e := Fintype.equivOfCardEq hp.eq
  refine ⟨(h.U*H).submatrix id e, hp.cut e,?_⟩
  have hw : ∀ k, squared ((A*(h.U*H)).col k) ≤ D.det^2+m := by
    rintro (k|k)
    · have heq : H.col (Sum.inl k) = Sum.elim (fun _ => 1) 0 := by
        ext i; cases i with
        | inl i => simp [H,upper,Matrix.col,Subsingleton.elim i k]
        | inr i => rfl
      change squared (A *ᵥ h.U *ᵥ H.col (Sum.inl k)) ≤ _
      rw [heq,h.sq,Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, one_len]
      simpa [squared] using hm
    · have heq : H.col (Sum.inr k) = Sum.elim (f k) (N.col k) := by
        ext i; cases i <;> rfl
      change squared (A *ᵥ h.U *ᵥ H.col (Sum.inr k)) ≤ _
      rw [heq,h.sq]
      have hk : squared (C *ᵥ N.col k) ≤ m := hb k
      linarith [sq_nonneg D.det, he k]
  intro i
  rw [show A*((h.U*H).submatrix id e) = (A*(h.U*H)).submatrix id e by
      rw [Matrix.submatrix_mul A _ id id e Function.bijective_id,Matrix.submatrix_id_id]]
  exact hw (e i)

end Inhomogeneous.Frame
end
