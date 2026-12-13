module

public import Minkowski50.BlockUnit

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

lemma Over.size {X : Matrix I J ℝ} {Y : Matrix I K ℝ} (h : Over X Y) (hy : Full Y) :
    Fintype.card K ≤ Fintype.card J := by
  obtain ⟨C,rfl⟩ := h
  exact hy.right.size

lemma Over.swap {X Y : Matrix I J ℝ} (h : Over X Y) (hy : Full Y) : Over Y X := by
  obtain ⟨C,rfl⟩ := h
  exact ⟨C⁻¹,by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _
    (IsUnit.mk0 _ ((full_sq _).mp hy.right)),Matrix.mul_one]⟩

lemma Over.cut {X : Matrix I J ℝ} {Y : Matrix I K ℝ} (h : Over X Y) (e : L → K) :
    Over X (Y.submatrix id e) := by
  obtain ⟨C,rfl⟩ := h
  exact ⟨C.submatrix id e, by rw [Matrix.submatrix_mul X C id id e Function.bijective_id,
    Matrix.submatrix_id_id]⟩

lemma Uni.coordinates {P : Matrix I J ℝ} {Q : Matrix I K ℝ} (h : Uni (P.fromCols Q))
    {D : Matrix J L ℝ} (hz : Z (P*D)) : Z D := by
  have he : D.fromRows (0 : Matrix K L ℝ) =
      back (P.fromCols Q) * (P*D) := by
    have ht : P*D = P.fromCols Q * D.fromRows (0 : Matrix K L ℝ) := by
      rw [Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
    rw [ht,← Matrix.mul_assoc,h.l,Matrix.one_mul]
  exact fun i j => (show Z (D.fromRows (0 : Matrix K L ℝ)) by
    rw [he]; exact h.backwards.z.mul hz) (Sum.inl i) j

lemma saturated {Y : Matrix (Fin n) (Fin r) ℝ} (hy : Z Y) (hf : Full Y) (hr : r<n)
    (hs : r+s=n) :
    ∃ (P : Matrix (Fin n) (Fin r) ℝ) (Q : Matrix (Fin n) (Fin s) ℝ),
      Uni (P.fromCols Q) ∧ Over Y P ∧ ∀ A : Mat n, vol (A*P) ≤ vol (A*Y) := by
  have hn : ¬ Over Y 1 := fun h => by
    have := h.size Uni.one.full
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨B,T,hp,hq,_⟩ := adapt (1:Mat n) Y Z.one hy hf hn
  rw [Matrix.one_mul] at hp hq
  have hu : Uni (Matrix.fromCols (first T (bmat B)) (last T (bmat B))) := by
    rw [partition_cols]
    exact (show Uni (bmat B) from ⟨rfl,bmat_z B,(vol_sq _).trans (bmat_unit B)⟩).cut _
  have hc := head_plus_tail T
  have hc' := hp.size hu.full.head
  have hc'' := hq.size
  simp only [Fintype.card_sum,Fintype.card_fin] at hc hc' hc''
  let e : Fin r ≃ Head T := Fintype.equivOfCardEq (by rw [Fintype.card_fin];omega)
  let f : Fin s ≃ Tail T := Fintype.equivOfCardEq (by rw [Fintype.card_fin];omega)
  let P := (first T (bmat B)).submatrix id e
  let Q := (last T (bmat B)).submatrix id f
  have he : Uni (P.fromCols Q) := by
    have heq : P.fromCols Q = (Matrix.fromCols (first T (bmat B)) (last T (bmat B))).submatrix
        id (Equiv.sumCongr e f) := by
      ext i j
      cases j <;> rfl
    rw [heq]; exact hu.cut _
  have ho := hp.cut e
  refine ⟨P,Q,he,ho,?_⟩
  intro A
  obtain ⟨D,hD⟩ := ho.swap he.full.head
  have hdz : Z D := he.coordinates (by rw [← hD]; exact hy)
  have hdf : Full D := (show Full (P*D) by rw [← hD];exact hf).right
  rw [hD, ← Matrix.mul_assoc,vol_right]
  exact le_mul_of_one_le_right (vol_nn _) (hdz.det_ge hdf)

end Inhomogeneous.Frame
end
