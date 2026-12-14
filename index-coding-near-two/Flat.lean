module

public import Cloud

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]


def Full (l : List V) : Prop :=
  ∀ H : AddSubgroup V, (∀ v ∈ l, v ∈ H) → ∀ v, v ∈ H

def stable (F : Family V) : AddSubgroup V where
  carrier := {v | cl (diff v F) = 0}
  zero_mem' := by
    have h : diff (0:V) F = 0 := by funext m x;simp
    change cl (diff (0:V) F) = 0
    rw [h,map_zero]
  add_mem' := by
    intro u v (hu : cl (diff u F) = 0) (hv : cl (diff v F) = 0)
    change cl (diff (u+v) F) = 0
    rw [diff_sum, map_add, map_add, hu, hv, cl_diff_zero hv, add_zero, add_zero]
  neg_mem' := by
    intro u (hu : cl (diff u F) = 0)
    change cl (diff (-u) F) = 0
    have e : diff (-u) F = -trans (-u) (diff u F) := by
      funext m x; simp [add_assoc]
    rw [e,map_neg,cl_trans_zero hu,neg_zero]

lemma gen_flat {l : List V} (hl : Full l) {F : Family V}
    (h : ∀ u ∈ l, cl (diff u F) = 0) : Flat F :=
  hl (stable F) h

lemma smooth3_regularize {l : List V} (hl : Full l) {F : Family V} (h : Flat F) :
    Smooth3 (regularize l F) := by
  intro v w
  apply gen_flat hl
  intro u hu
  rw [diff_comm u v]
  have hh : Flat (diff u (diff w (regularize l F))) :=
    gen_flat hl (fun _ hx => triple_bounded hx hu (h w))
  exact hh v

lemma cloud_nonpos {F : Family V} (l : List V)
    (h : ∀ m x, F m x ≤ 0) : ∀ m x, cloud l F m x ≤ 0 := by
  induction l with
  | nil => exact h
  | cons u l ih =>
    intro m x
    rw [cloud_cons,box]
    exact div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun j _ => ih m _) (by positivity)

lemma regularize_nonpos {F : Family V} (l : List V) (u v : V)
    (h : ∀ m x, diff u (diff v F) m x ≤ 0) :
    ∀ m x, diff u (diff v (regularize l F)) m x ≤ 0 := by
  intro m x
  unfold regularize
  rw [diff_inflate, diff_inflate, diff_cloud l v, diff_cloud l v, diff_cloud l u,
    diff_cloud l u, inflate]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (cloud_nonpos l (cloud_nonpos l h) m x)

lemma regularize_trans {F : Family V} (l : List V) (u : V) (h : trans u F = F) :
    trans u (regularize l F) = regularize l F := by
  have ht : trans u (cloud l (cloud l F)) = cloud l (cloud l F) := by
    rw [trans_cloud,trans_cloud,h]
  funext m x
  exact congrArg (fun z => ((m:ℝ)+1)^2 * z) (congrFun (congrFun ht m) x)

/-- A cloud changes a function by at most a linear amount. -/
def ErrorLinear (F G : Family V) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m x, |F m x - G m x| ≤ C*((m:ℝ)+1)

lemma ErrorLinear.trans {F G H : Family V} (a : ErrorLinear F G) (b : ErrorLinear G H) :
    ErrorLinear F H := by
  obtain ⟨A,hA,a⟩ := a
  obtain ⟨B,hB,b⟩ := b
  refine ⟨A+B, add_nonneg hA hB,fun m x => ?_⟩
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (a m x) (b m x))

lemma inc_abs {F : Family V} (u : V) (C : ℝ)
    (h : ∀ m x, |diff u F m x| ≤ C) (m : ℕ) (j : ℕ) (x : V) :
    |F m (x+j • u) - F m x| ≤ (j:ℝ)*C := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, ← add_assoc, Nat.cast_succ, add_mul, one_mul, add_comm ((j:ℝ)*C)]
    exact (abs_sub_le _ (F m (x+j • u)) _).trans (add_le_add (h m _) ih)

lemma box_error {F : Family V} (h : Flat F) (u : V) : ErrorLinear (box u F) F := by
  obtain ⟨C,hC⟩ := cl_zero.mp (h u)
  have h0 := (abs_nonneg _).trans (hC 0 0)
  refine ⟨C,h0,fun m x => ?_⟩
  let G : Family V := fun k y => F k y - F k x
  have eq : box u F m x - F m x = box u G m x := by
    unfold box G
    rw [Finset.sum_sub_distrib,Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_succ]
    have hp : (m:ℝ)+1≠0 := by positivity
    field_simp
  rw [eq,box,abs_div,abs_of_pos (show (0:ℝ)<(m:ℝ)+1 by positivity),div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (m+1), C*((m:ℝ)+1) := by
      apply Finset.sum_le_sum
      intro j hj
      refine (inc_abs u C hC m j x).trans ?_
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) h0
    _ = _ := by simp [mul_comm]

lemma cloud_flat {F : Family V} (h : Flat F) (l : List V) : Flat (cloud l F) := by
  intro u
  obtain ⟨C,hC⟩ := cl_zero.mp (h u)
  rw [diff_cloud]
  exact cl_zero.mpr ⟨C,fun m x => cloud_abs l m (hC m) x⟩

lemma cloud_error {F : Family V} (h : Flat F) (l : List V) : ErrorLinear (cloud l F) F := by
  induction l with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons u l ih => exact (box_error (cloud_flat h l) u).trans ih
end CutBridge

