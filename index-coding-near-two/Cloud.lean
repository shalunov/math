module

public import CutBasis
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]


def box (u : V) (F : Family V) : Family V := fun m x =>
  (∑ j ∈ range (m+1), F m (x + j • u)) / ((m:ℝ)+1)

def cloud (l : List V) (F : Family V) : Family V :=
  match l with
  | [] => F
  | u :: l => box u (cloud l F)

@[simp] lemma cloud_nil (F : Family V) : cloud [] F = F := rfl
@[simp] lemma cloud_cons (u : V) (l : List V) (F : Family V) :
    cloud (u::l) F = box u (cloud l F) := rfl

lemma box_abs {F : Family V} (u : V) (m : ℕ) {c : ℝ} (hc : ∀ x, |F m x| ≤ c) (x : V) :
    |box u F m x| ≤ c := by
  have hp : 0 < (m:ℝ)+1 := by positivity
  rw [box, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (m+1), c := Finset.sum_le_sum (fun i _ => hc _)
    _ = c * ((m:ℝ)+1) := by simp [mul_comm]

lemma cloud_abs {F : Family V} (l : List V) (m : ℕ) {c : ℝ}
    (hc : ∀ x, |F m x| ≤ c) (x : V) : |cloud l F m x| ≤ c := by
  induction l generalizing x with
  | nil => exact hc x
  | cons u l ih => exact box_abs u m ih x

lemma trans_box (u v : V) (F : Family V) :
    trans v (box u F) = box u (trans v F) := by
  funext m x
  simp [box, add_assoc, add_comm v]

lemma diff_box (u v : V) (F : Family V) :
    diff v (box u F) = box u (diff v F) := by
  funext m x
  simp [box, add_assoc, add_comm v, Finset.sum_sub_distrib, sub_div]

lemma trans_cloud (l : List V) (v : V) (F : Family V) :
    trans v (cloud l F) = cloud l (trans v F) := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [cloud_cons, trans_box, ih, cloud_cons]

lemma diff_cloud (l : List V) (v : V) (F : Family V) :
    diff v (cloud l F) = cloud l (diff v F) := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [cloud_cons, diff_box, ih, cloud_cons]

lemma box_tel (u : V) (F : Family V) (m : ℕ) (x : V) :
   diff u (box u F) m x =
      (F m (x + (m+1) • u) - F m x) / ((m:ℝ)+1) := by
  rw [diff_box, box]
  have h := Finset.sum_range_sub (fun j => F m (x + j • u)) (m+1)
  simp only [zero_smul, add_zero, succ_nsmul, ← add_assoc] at h
  rw [succ_nsmul, ← add_assoc]
  exact congrArg (fun z => z/((m:ℝ)+1)) h

lemma cloud_diff_bound {F : Family V} {u : V} {l : List V} (hu : u ∈ l)
    (m : ℕ) {c : ℝ} (hc : ∀ x, |F m x| ≤ c) (x : V) :
    |diff u (cloud l F) m x| ≤ (2*c)/((m:ℝ)+1) := by
  induction l generalizing x with
  | nil => simp at hu
  | cons v l ih =>
    rcases List.mem_cons.mp hu with rfl | h
    · rw [cloud_cons, box_tel, abs_div, abs_of_pos (show (0:ℝ)<(m:ℝ)+1 by positivity)]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
        ((add_le_add (cloud_abs l m hc _) (cloud_abs l m hc _)).trans_eq (two_mul c).symm)) (by positivity)
    · rw [cloud_cons, diff_box]
      exact box_abs v m (ih h) x

def inflate (F : Family V) : Family V := fun m x => ((m:ℝ)+1)^2 * F m x
def regularize (l : List V) (F : Family V) := inflate (cloud l (cloud l F))

lemma diff_inflate (u : V) (F : Family V) :
    diff u (inflate F) = inflate (diff u F) := by
  funext m x; simp [inflate, mul_sub]

lemma triple_bounded {F : Family V} {u v w : V} {l : List V}
    (hu : u ∈ l) (hv : v ∈ l) (hw : cl (diff w F) = 0) :
    cl (diff u (diff v (diff w (regularize l F)))) = 0 := by
  obtain ⟨C, hC⟩ := cl_zero.mp hw
  refine cl_zero.mpr ⟨4*C, ?_⟩
  intro m x
  unfold regularize
  rw [diff_inflate, diff_inflate, diff_inflate, diff_cloud l w, diff_cloud l w, diff_cloud l v]
  have h := cloud_diff_bound hu m (cloud_diff_bound hv m (hC m)) x
  rw [inflate, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  have hp : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp
  <;> ring
end CutBridge

