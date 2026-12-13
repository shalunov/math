module

public import Minkowski50.ShortLink
public import Minkowski50.Nearest
public import Mathlib.Topology.Semicontinuity.Basic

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

open MeasureTheory
variable {A : Mat n}

def drift (F : Mat n) := ∑ i, ∑ j, |(Fᵀ*F - 1) i j|

lemma drift_nonneg (F : Mat n) : 0 ≤ drift F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma drift_bound (F : Mat n) (x : Vec n) :
    |squared (F *ᵥ x) - squared x| ≤ drift F * squared x := by
  have he : squared (F *ᵥ x) - squared x = x ⬝ᵥ (Fᵀ*F - 1) *ᵥ x := by
    rw [sq_gram,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub]
    simp only [squared, dotProduct, _root_.sq]
  rw [he,drift,dotProduct,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul (sq_coord x i) (sq_coord x j) (abs_nonneg _) (Real.sqrt_nonneg _)).trans
      (Real.mul_self_sqrt (sq_nonnegative x)).le) (abs_nonneg _)

lemma Q_drift {A : Mat n} (ha : A.det ≠ 0) (F : Mat n) (x : Tor n) :
    Q (F*A) x ≤ (1+drift F) * Q A x := by
  obtain ⟨y,hy,hq⟩ := nearest ha x
  have h := (abs_le.mp (drift_bound F (A *ᵥ y))).2
  rw [Matrix.mulVec_mulVec] at h
  rw [hq, ← hy]
  exact (Q_le_sq _ y).trans (by linarith)

lemma M_drift (ha : A.det ≠ 0) (F : Mat n) :
    M (F*A) ≤ (1+drift F) * M A := by
  rw [M,M, ← integral_const_mul]
  exact integral_mono (Q_integrable _) ((Q_integrable _).const_mul _) (Q_drift ha F)

lemma drift_cont : Continuous (@drift n) := by
  unfold drift
  fun_prop

lemma M_upper (ha : A.det ≠ 0) : UpperSemicontinuousAt M A := by
  intro b hb
  let f := fun B : Mat n => (1+drift (B*A⁻¹))*M A
  have hc : Continuous f  := by
    unfold f
    exact (continuous_const.add (drift_cont.comp (continuous_id.matrix_mul continuous_const))).mul continuous_const
  have h₀ : f A = M A := by
    unfold f
    rw [Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ ha)]
    simp [drift]
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds (h₀.trans_lt hb))] with B hB
  have h := M_drift ha (B*A⁻¹)
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ ha),Matrix.mul_one] at h
  exact h.trans_lt hB

end Inhomogeneous.Frame
end
