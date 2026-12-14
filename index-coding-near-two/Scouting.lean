module

public import Comparison
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]

variable {ι θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype θ] [Nonempty θ]

lemma exp_drop (A : Finset ι) (i j : ι) :
    Real.exp (-3/4 * sep A i j) ≤ 1 - sep A i j / 2 := by
  have he : (2:ℝ) ≤ Real.exp (3/4) := by
    linarith [Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 3/4 by norm_num)]
  have hv : Real.exp (-3/4) ≤ (1:ℝ)/2 := by
    rw [neg_div,Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have hs : sep A i j = 0 ∨ sep A i j = 1 := by
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [sep,ori,hi,hj]
  rcases hs with h | h <;> rw [h] <;> norm_num <;> linarith

def available (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  (univ : Finset (ι × ι)).filter (fun x => x.1 ≠ x.2)

def weight (l : List (Finset ι)) (x : ι × ι) :=
  Real.exp (-3/4 * crossings l x.1 x.2)

def score (l : List (Finset ι)) := ∑ x ∈ available ι, weight l x

lemma weight_pos (l : List (Finset ι)) (x : ι × ι) : 0 < weight l x := Real.exp_pos _

def Reliable (t : θ → Finset ι) : Prop :=
  ∀ i j, i ≠ j → 2*(Fintype.card θ:ℝ) ≤ 9 * ∑ a, sep (t a) i j

lemma improve_weight {t : θ → Finset ι} (ht : Reliable t) (l : List (Finset ι))
    (x : ι × ι) (hx : x ∈ available ι) :
    ∑ a, weight (t a :: l) x ≤ (Fintype.card θ : ℝ) * Real.exp (-1/9) * weight l x := by
  have hh := ht x.1 x.2 (mem_filter.mp hx).2
  calc
    _ ≤ ∑ a : θ, (1 - sep (t a) x.1 x.2/2) * weight l x := by
      apply Finset.sum_le_sum
      intro a _
      have he : weight (t a :: l) x = Real.exp (-3/4 * sep (t a) x.1 x.2) * weight l x := by
        simp only [weight,crossings,List.map_cons,List.sum_cons,mul_add,Real.exp_add]
      rw [he]
      exact mul_le_mul_of_nonneg_right (exp_drop _ _ _) (weight_pos l x).le
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (weight_pos l x).le
      rw [Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [show (∑ a, sep (t a) x.1 x.2/2) = (∑ a, sep (t a) x.1 x.2)/2 by
        simp only [div_eq_mul_inv,Finset.sum_mul]]
      linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-1/9)) (Nat.cast_nonneg (α:=ℝ) (Fintype.card θ))]

lemma improve_score {t : θ → Finset ι} (ht : Reliable t) (l : List (Finset ι)) :
    ∃ a, score (t a :: l) ≤ Real.exp (-1/9) * score l := by
  have h : ∑ a : θ, score (t a :: l) ≤ ∑ _a : θ, Real.exp (-1/9) * score l := by
    unfold score
    rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,Finset.mul_sum]
    exact Finset.sum_le_sum (improve_weight ht l)
  by_contra! hn
  exact h.not_gt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => hn a)

lemma score_list {t : θ → Finset ι} (ht : Reliable t) (L : ℕ) :
    ∃ u : List θ, u.length = L ∧ score (u.map t) ≤
      (Fintype.card ι : ℝ)^2 * Real.exp (-(L:ℝ)/9) := by
  induction L with
  | zero =>
    refine ⟨[],rfl,?_⟩
    have h : (available ι).card ≤ Fintype.card ι * Fintype.card ι := by
      simpa only [Fintype.card_prod] using card_le_univ (available ι)
    simp only [List.map_nil, score,weight,crossings,List.sum_nil,mul_zero,Real.exp_zero,sum_const,
      nsmul_eq_mul,mul_one,Nat.cast_zero,neg_zero,zero_div,sq]
    exact_mod_cast h
  | succ L ih =>
    obtain ⟨l,hl,hh⟩ := ih
    obtain ⟨a,ha⟩ := improve_score ht (l.map t)
    refine ⟨a::l, by simp [hl], ?_⟩
    rw [List.map_cons,Nat.cast_succ,show (-((L:ℝ)+1))/9 = -1/9 + (-(L:ℝ)/9) by ring, Real.exp_add]
    apply (ha.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)).trans
    exact le_of_eq (by ring)

lemma scouting {t : θ → Finset ι} (ht : Reliable t) (L : ℕ)
    (hc : (Fintype.card ι:ℝ)^2 ≤ Real.exp ((L:ℝ)/36)) :
    ∃ u : List θ, u.length = L ∧ ∀ i j, i ≠ j → (L:ℝ)/9 ≤ crossings (u.map t) i j := by
  obtain ⟨l,hl,hh⟩ := score_list ht L
  refine ⟨l,hl,?_⟩
  intro i j hij
  have hw : weight (l.map t) (i,j) ≤ score (l.map t) :=
    single_le_sum (fun x _ => (weight_pos (l.map t) x).le) (show (i,j) ∈ available ι by simp [available,hij])
  have he := hw.trans (hh.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le))
  rw [weight,← Real.exp_add,Real.exp_le_exp] at he
  linarith

end CutBridge
