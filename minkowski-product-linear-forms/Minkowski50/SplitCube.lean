module

public import Minkowski50.SplitRig
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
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

open MeasureTheory UnitAddTorus

lemma uni_sq {P : Mat n} (hp : ZMat P) (hu : |P.det| = 1) : Uni P :=
  ⟨rfl,hp,by rw [vol_sq,←sq_abs,hu,one_pow]⟩

lemma cubic_rect {J : Type} [Fintype J] [DecidableEq J]
    {U : Matrix (Fin n) J ℝ} (hu : Uni U) (h : (A*U)ᵀ * (A*U) = 1) : Cubic A := by
  let e := Fintype.equivOfCardEq hu.eq
  have hs := hu.cut e
  refine ⟨_,hs.z,det_vol_one ((vol_sq _).symm.trans hs.unit),?_⟩
  rw [show A * U.submatrix id e = (A*U).submatrix id e by
    rw [Matrix.submatrix_mul A U id id e Function.bijective_id, Matrix.submatrix_id_id],
    gram_perm,h,Matrix.submatrix_one_equiv]

lemma orthonormal_len {V : Mat s} (h : (C*V)ᵀ * (C*V) = 1) (j : Fin s) :
    squared (C *ᵥ V.col j) = 1 := by
  have hv := congrArg (fun M : Mat s => M j j) h
  change squared ((C*V).col j) = 1
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, squared, Matrix.col,
    _root_.sq] using hv

lemma Link.cubic (h : Link A B C W) (ha : A.det ≠ 0) (he : M B + M C ≤ M A)
    (hs : 1 ≤ short C) (hb : Cubic B) (hc : Cubic C) : Cubic A := by
  obtain ⟨U,hU,hu,hb⟩ := hb
  obtain ⟨V,hV,hv,hc⟩ := hc
  let Y := -(skew B W * V)
  have hy : Z Y := by
    intro i j
    have hz : ZVec (V.col j) := fun i => hV i j
    obtain ⟨z,hz'⟩ := h.skew_short ha he hs hz (orthonormal_len hc j) i
    exact ⟨-z,by rw [Int.cast_neg, ← hz'];rfl⟩
  let T := upper U V Y
  have ht : Uni T := (uni_sq hU hu).upper (uni_sq hV hv) hy
  have ht' : upper B C W * T = upper (B*U) (C*V) 0 := by
    have hm : B*Y = -(W*V) := by
      unfold Y skew
      rw [Matrix.mul_neg,← Matrix.mul_assoc,←Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (h.invert ha).1),Matrix.one_mul]
    simp [T,upper,Matrix.fromBlocks_multiply,hm]
  apply cubic_rect (h.uni.mul ht)
  rw [h.metric,ht',upper_gram,hb,hc]
  simp

end Inhomogeneous.Frame
end
