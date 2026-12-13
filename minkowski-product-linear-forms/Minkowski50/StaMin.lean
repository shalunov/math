module

public import Minkowski50.ShortLink
public import Minkowski50.PackLocal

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

variable {A : Mat n}

def Lower (A : Mat n) : Prop := ∀ p : Pack n, 1 ≤ gram A p

lemma stable_lower (h : Stable A) : Lower A := by
  intro p
  by_contra! hh
  have hr := minimal_rank h.1 hh
  exact hh.not_ge (h.2 p.k hr.1 hr.2 p.X p.z (gram_pos (det_abs_ne h.1) p).ne')

lemma stable_of_lower (ha : |A.det| = 1) (hl : Lower A) : Stable A := by
  refine ⟨ha,?_⟩
  intro r _ _ X hZ G hG
  have hX : Full X := by
    apply Full.right (X:=A)
    rw [full_pos]
    exact lt_of_le_of_ne (vol_nn _) (Ne.symm hG)
  exact hl ⟨r,X,hZ,hX⟩

lemma Lower.short (h : Lower A) (hn : 0 < n) : 1 ≤ Inhomogeneous.short A := by
  apply short_ge hn
  intro z hz hnz
  have hv : 1 ≤ vol (A*vecCol z) := h ⟨1,vecCol z,fun i _ => hz i,col_full hnz⟩
  rwa [col_mul,col_vol] at hv

lemma Lower.rebase (h : Lower A) {U : Mat n} (hu : Uni U) : Lower (A*U) := by
  intro p
  unfold gram
  rw [Matrix.mul_assoc]
  exact h ⟨p.k,U*p.X,hu.z.mul p.z,hu.full.mul p.full⟩

lemma det_vol_one (ha : A.det^2 = 1) : |A.det| = 1 := by
  have hp := abs_nonneg A.det
  nlinarith [sq_abs A.det]

lemma stable_rebase (h : Stable A) {U : Mat n} (hu : Uni U) : Stable (A*U) := by
  apply stable_of_lower _ ((stable_lower h).rebase hu)
  rw [Matrix.det_mul,abs_mul,h.1,one_mul]
  exact det_vol_one ((vol_sq _).symm.trans hu.unit)

lemma Uni.transpose {U : Matrix I J ℝ} (hu : Uni U) : Uni Uᵀ := by
  refine ⟨hu.eq.symm, hu.z.trans,?_⟩
  have h₁ : Frame.vol (Uᵀ*U) = 1 := by
    rw [vol_sq]
    have := hu.unit
    unfold Frame.vol at this
    rw [this,one_pow]
  rwa [hu.vol] at h₁

lemma Uni.dual {U : Mat n} (hu : Uni U) : Uni (Inhomogeneous.dual U) := by
  rw [Inhomogeneous.dual,Matrix.inv_eq_left_inv hu.l]
  exact hu.backwards.transpose

lemma dual_mul (A U : Mat n) : dual (A*U) = dual A * dual U := by
  rw [dual,Matrix.mul_inv_rev,Matrix.transpose_mul];rfl

lemma Uni.short (hn : 0 < n) {U : Mat n} (hu : Uni U) (A : Mat n) :
    Inhomogeneous.short A ≤ Inhomogeneous.short (A*U) := by
  apply short_ge hn
  intro z hz hz'
  rw [←Matrix.mulVec_mulVec]
  exact short_le A (ZMat.act hu.z hz) (fun he => hz' (hu.full (he.trans (Matrix.mulVec_zero _).symm)))

lemma dual_short_rebase (hn : 0 < n) {U : Mat n} (hu : Uni U) (A : Mat n) :
    short (dual A) ≤ short (dual (A*U)) := by
  rw [dual_mul]
  exact hu.dual.short hn _

end Inhomogeneous.Frame
end
