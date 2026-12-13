module

public import Minkowski50.SplitRig
public import Minkowski50.GFinite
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

open Real

lemma speed_gram (a : ℝ) (A : Mat n) (p : Pack n) :
    gram (a • A) p = (a^2)^p.k * gram A p := by
  unfold gram vol
  rw [Matrix.smul_mul,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ←_root_.sq,Matrix.det_smul,Fintype.card_fin]

lemma speed_M (ha : A.det ≠ 0) (a : ℝ) : M (a • A) ≤ a^2*M A := by
  rw [M,M,←integral_const_mul]
  apply integral_mono (Q_integrable _) ((Q_integrable _).const_mul _)
  intro x
  obtain ⟨y,rfl,he⟩ := nearest ha x
  have hh := Q_le_sq (a • A) y
  rw [Matrix.smul_mulVec,sqScale,← he] at hh
  exact hh

lemma speed_dual (ha : A.det ≠ 0) {a : ℝ} (h : a ≠ 0) :
    dual (a⁻¹ • A) = a • dual A := by
  have he : (a⁻¹ • A)⁻¹ = a • A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul, mul_inv_cancel₀ h,
      one_smul, Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ ha)]
  rw [dual,he,Matrix.transpose_smul,dual]

lemma speed_short (hn : 0 < n) (A : Mat n) (a : ℝ) :
    a^2 * short A ≤ short (a • A) := by
  apply short_ge hn
  intro z hz hn'
  rw [Matrix.smul_mulVec,sqScale]
  exact mul_le_mul_of_nonneg_left (short_le A hz hn') (sq_nonneg _)

lemma normal_stable (ha : A.det ≠ 0) (hn : 0 < n) {a : ℝ}
    (h : 1 ≤ a) (hl : Above A a) (he : A.det^2 = a^n) :
    ∃ D : Mat n, Stable D ∧ M A ≤ a * M D ∧ a * short (dual A) ≤ short (dual D) := by
  have hp := zero_lt_one.trans_le h
  let u := √a
  have hu : u^2 = a := Real.sq_sqrt hp.le
  have hnz : u ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  let D := u⁻¹ • A
  have hu' : u • D = A := smul_inv_smul₀ hnz _
  have hd : D.det^2 = 1 := by
    have hd' := congrArg (fun X : Mat n => X.det^2) hu'
    change (u • D).det^2 = A.det^2 at hd'
    rw [Matrix.det_smul, Fintype.card_fin,mul_pow,←pow_mul,Nat.mul_comm n 2,pow_mul,hu,he] at hd'
    exact mul_left_cancel₀ (pow_ne_zero n hp.ne') (hd'.trans (mul_one _).symm)
  have hs : Stable D := by
    apply stable_of_lower (det_vol_one hd)
    intro p
    have hq : a^p.k * gram D p = gram A p := by rw [←hu,←speed_gram,hu']
    exact le_of_mul_le_mul_left ((mul_one _).trans_le ((hl p).trans hq.ge))
      (pow_pos hp p.k)
  have hm := speed_M (det_abs_ne hs.1) u
  rw [hu',hu] at hm
  refine ⟨D,hs,hm,?_⟩
  unfold D
  rw [speed_dual ha hnz,← hu]
  exact speed_short hn _ _

end Inhomogeneous.Frame
end
