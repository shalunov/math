module

public import Minkowski50.PackDef
public import Minkowski50.FrameGram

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

lemma vol_sq (X : Matrix I I ℝ) : vol X = X.det^2 := by
  simp [vol, sq]

lemma vol_mul {V : Matrix J K ℝ} (hv : Fintype.card J = Fintype.card K)
    (X : Matrix I J ℝ) : vol (X*V) = vol X * vol V := by
  let e : J ≃ K := Fintype.equivOfCardEq hv
  rw [← vol_reorder (X*V) e, ← vol_reorder V e, Matrix.submatrix_mul X V id id e
    Function.bijective_id, Matrix.submatrix_id_id, vol_right,vol_sq]

structure Uni (U : Matrix I J ℝ) : Prop where
  eq : Fintype.card I = Fintype.card J
  z : Z U
  unit : vol U = 1

lemma Uni.full {U : Matrix I J ℝ} (h : Uni U) : Full U :=
  (full_pos _).mpr (by rw [h.unit];norm_num)

lemma Uni.vol {U : Matrix I J ℝ} (h : Uni U) (X : Matrix K I ℝ) :
    vol (X*U) = vol X := by rw [vol_mul h.eq, h.unit, mul_one]

def back (U : Matrix I J ℝ) : Matrix J I ℝ := (Uᵀ*U)⁻¹ * Uᵀ

lemma Uni.l {U : Matrix I J ℝ} (h : Uni U) : back U * U = 1 := by
  have hd : IsUnit (Uᵀ*U).det := IsUnit.mk0 _ ((full_pos _).mp h.full).ne'
  rw [back, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd]

lemma Uni.rightInv {U : Matrix I J ℝ} (h : Uni U) : U * back U = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.eq)).mpr h.l

lemma Z.inv_one {X : Matrix I I ℝ} (h : Z X) (hd : X.det = 1) : Z X⁻¹ := by
  rw [Matrix.inv_def, hd, Ring.inverse_one, one_smul]
  intro i j
  rw [Matrix.adjugate_apply]
  apply Z.det
  intro r c
  by_cases hr : r = j
  · subst r
    by_cases hc : c = i
    · exact ⟨1,by simp [hc]⟩
    · exact ⟨0,by simp [hc]⟩
  · simpa [hr] using h r c

lemma Uni.backwards {U : Matrix I J ℝ} (h : Uni U) : Uni (back U) := by
  exact ⟨h.eq.symm, ((h.z.trans.mul h.z).inv_one h.unit).mul h.z.trans,
    by rw [← h.vol (back U),h.l,vol_sq,Matrix.det_one,one_pow]⟩

lemma Uni.mul {U : Matrix I J ℝ} {V : Matrix J K ℝ} (h : Uni U) (hv : Uni V) :
    Uni (U*V) := ⟨h.eq.trans hv.eq, h.z.mul hv.z, (hv.vol U).trans h.unit⟩

lemma Uni.cut {U : Matrix I J ℝ} (h : Uni U) (e : K ≃ J) :
    Uni (U.submatrix id e) :=
  ⟨h.eq.trans (Fintype.card_congr e).symm,h.z.cut id e,(vol_reorder U e).trans h.unit⟩

lemma Uni.one : Uni (1 : Matrix I I ℝ) :=
  ⟨rfl,Z.one,by rw [vol_sq, Matrix.det_one,one_pow]⟩

end Inhomogeneous.Frame
end
