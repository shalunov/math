import IU1077MarkerSize
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K M m δ : ℕ} (P : Spin G K) (W : Alphabet G)

structure Sequence (M m : ℕ) (f : ℤ → G) (t : G) : Prop where
  zero : f 0 = 1
  periodic : ∀ i n : ℤ, f (i+n*m) = t^n*f i
  line : P.Marked M f
  code : P.Coded M f t
  low : ∀ i, scale M m < P.jump f i
  length : ∀ i, W.d (f i) (f (i+1)) ≤ 2*scale M m
  excess : ∀ i, W.d (f i) (f (i+1)) ≤ P.jump f i + 4*M

theorem sequence_of_steps (z : ℤ → G) (hm : 3 ≤ m)
    (period : ∀ i, z (i+m) = z i)
    (good : ∀ i, P.Launch (z i) M ∧ level M m (phase m i) < P.d 1 1 (z i) ∧
       P.d 1 1 (z i) ≤ level M m (phase m i) + 4*M ∧ W.d 1 (z i) ≤ level M m (phase m i) + 4*M) :
    P.Sequence W M m (scan z) (scan z m) := by
  have read (i) : P.jump (scan z) i = P.d 1 1 (z i) := by
    rw [jump,scan_succ,← P.left (scan z i)⁻¹,inv_mul_cancel,inv_mul_cancel_left]
  have high (i) : scale M m < P.d 1 1 (z i) :=
    lt_of_le_of_lt (level_bound M (phase_lt (by omega : 0 < m) i)).1 (good i).2.1
  refine ⟨scan_zero _,scan_period z period,
    P.marked_scan z (fun i => (good i).1) (fun i => by
      have := high i; have := scale_bound M m; omega),P.coded_scan z period hm ?_,?_,?_,?_⟩
  · intro i j e
    rw [closeJump,read,read] at e
    exact level_eq ⟨(good i).2.1,(good i).2.2.1⟩ ⟨(good j).2.1,(good j).2.2.1⟩ e
  · intro i
    rw [read]
    exact high i
  · intro i
    rw [scan_succ,W.length_translate]
    exact (good i).2.2.2.trans (level_bound M (phase_lt (by omega : 0 < m) i)).2
  intro i
  rw [read,scan_succ,W.length_translate]
  exact (good i).2.2.2.trans (Nat.add_le_add_right (good i).2.1.le _)

theorem final_coset (z : ℤ → G) {H : Subgroup G} {x : G} (hm : 3 ≤ m)
    (early : ∀ i : ℕ, i+1 < m → z i ∈ H) (last : z ((m:ℤ)-1)*x⁻¹ ∈ H) :
    scan z m * x⁻¹ ∈ H := by
  have e (i : ℕ) (h : i < m) : scan z (i:ℤ) ∈ H := by
    induction i with
    | zero => rw [Int.natCast_zero,scan_zero]; exact one_mem _
    | succ i ih =>
      rw [Int.natCast_succ,scan_succ]
      exact mul_mem (ih (by omega)) (early i h)
  have p := e (m-1) (by omega)
  rw [show ((m-1:ℕ):ℤ) = (m:ℤ)-1 by omega] at p
  have u := scan_succ z ((m:ℤ)-1)
  rw [sub_add_cancel] at u
  rw [u,mul_assoc]
  exact mul_mem p last

end
end IU1077.Spin
