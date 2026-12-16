module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
A derandomised partition schedule. A placement is a colouring of sites;
a survivor must share a colour with a second defect. The truncated loss
min(m, 4 L times number of defects) never increases on average when the
nominal block size is multiplied by 4. In particular, no independence
assumption on the initial pattern distribution or lower bound on the speed
of convergence of its mean density is needed.
-/
open Finset
noncomputable section
namespace Marginal
variable {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [AddCommGroup B]

def crowded (f : A → B) (S : Finset A) : Finset A :=
  S.filter fun i => ∃ j ∈ S, i ≠ j ∧ f i = f j

def risk (L : ℕ) (S : Finset A) := min (Fintype.card A) (4 * L * S.card)

lemma risk_subset (L : ℕ) {S T : Finset A} (h : S ⊆ T) :
    risk L S ≤ risk L T :=
  min_le_min le_rfl (Nat.mul_le_mul_left _ (card_le_card h))

lemma pair_count (i j : A) (hne : i ≠ j) :
    Fintype.card B * (∑ f : A → B, if f i = f j then 1 else 0) =
    Fintype.card (A → B) := by
  have h (r : B) : (∑ f : A → B, if f i + r = f j then 1 else 0) =
                         ∑ f : A → B, if f i = f j then 1 else 0 := by
    refine Fintype.sum_equiv (Equiv.addRight (fun a : A => if a=i then r else 0)) _ _ ?_
    intro f
    change _ = if f i + (if i=i then r else 0) = f j + (if j=i then r else 0) then 1 else 0
    simp [Ne.symm hne]
  calc
    _ = ∑ _r : B, (∑ f : A → B, if f i = f j then 1 else 0) := by simp
    _ = ∑ r : B, (∑ f : A → B, if f i + r = f j then 1 else 0) := by simp_rw [h]
    _ = ∑ _ : A → B, (1:ℕ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      simp [← eq_sub_iff_add_eq']
    _ = _ := by simp

lemma crowded_count (S : Finset A) :
    Fintype.card B * (∑ f : A → B, (crowded f S).card) ≤
    S.card * S.card * Fintype.card (A → B) := by
  have point (f : A → B) (i : A) :
      (if ∃ j ∈ S, i ≠ j ∧ f i = f j then 1 else 0) ≤
      ∑ j ∈ S, if i ≠ j ∧ f i = f j then 1 else 0 := by
    split
    · next h =>
      obtain ⟨j,hj,h⟩ := h
      have hsingle := single_le_sum (f:=fun j => if i ≠ j ∧ f i = f j then (1:ℕ) else 0)
          (fun j _ => Nat.zero_le _) hj
      simpa only [if_pos h] using hsingle
    · exact Nat.zero_le _
  calc
    _ ≤ Fintype.card B * ∑ f : A → B, ∑ i ∈ S, ∑ j ∈ S,
          if i ≠ j ∧ f i = f j then 1 else 0 := by
      refine Nat.mul_le_mul_left _ (sum_le_sum fun f _ => ?_)
      simp only [crowded,card_filter]
      exact sum_le_sum fun i _ => point f i
    _ = ∑ i ∈ S, ∑ j ∈ S, Fintype.card B *
          ∑ f : A → B, if i ≠ j ∧ f i = f j then 1 else 0 := by
      rw [sum_comm]
      simp only [mul_sum]
      apply sum_congr rfl; intro i _
      rw [sum_comm]
    _ ≤ ∑ _i ∈ S, ∑ _j ∈ S, Fintype.card (A → B) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · subst j; simp
      · simp only [ne_eq,h,not_false_eq_true,true_and]; exact (pair_count (B:=B) i j h).le
    _ = _ := by simp [mul_assoc]

lemma total_risk (L : ℕ) (hL : 0 < L)
    (hc : Fintype.card A ≤ L * Fintype.card B) (S : Finset A) :
    (∑ f : A → B, risk (4*L) (crowded f S)) ≤
        Fintype.card (A → B) * risk L S := by
  by_cases h : Fintype.card A ≤ 4*L*S.card
  · rw [risk,min_eq_left h]
    simpa using (sum_le_sum (s:=univ) (f:=fun f : A → B => risk (4*L) (crowded f S))
      (g:=fun _ => Fintype.card A) (fun f _ => min_le_left _ _))
  rw [risk,min_eq_right (le_of_not_ge h)]
  have hb : 4*S.card ≤ Fintype.card B := by
    apply Nat.le_of_mul_le_mul_left _ hL
    rw [show L*(4*S.card)=4*L*S.card by ring]
    exact (le_of_not_ge h).trans hc
  calc
    _ ≤ ∑ f : A → B, 4*(4*L)*(crowded f S).card :=
      sum_le_sum (fun _ _ => min_le_right _ _)
    _ = 4*(4*L)*(∑ f : A → B, (crowded f S).card) := (mul_sum ..).symm
    _ ≤ 4*L*(S.card*Fintype.card (A → B)) := by
      have hk : 4 * (∑ f : A → B, (crowded f S).card) ≤ S.card*Fintype.card (A → B) := by
        by_cases hs : S.card=0
        · simp [card_eq_zero.mp hs,crowded]
        apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hs)
        rw [← mul_assoc,mul_comm S.card 4,← mul_assoc]
        exact (Nat.mul_le_mul_right _ hb).trans (crowded_count (B:=B) S)
      rw [show 4*(4*L)=4*L*4 by ring,mul_assoc]
      exact Nat.mul_le_mul_left _ hk
    _ = _ := by ring

lemma choose_placement (L : ℕ) (hL : 0 < L)
    (hc : Fintype.card A ≤ L * Fintype.card B)
    (p : Finset A → ℝ) (hp : ∀ S, 0 ≤ p S) :
    ∃ f : A → B, ∑ S, p S * risk (4*L) (crowded f S) ≤ ∑ S, p S * risk L S := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty univ_nonempty
      (fun f _ => h f)
  apply not_le_of_gt hh
  rw [sum_comm]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  rw [mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [← mul_sum,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hp S)
  exact_mod_cast total_risk (B:=B) L hL hc S

#print axioms choose_placement
end Marginal
end
