module

public import Minkowski50.Core

@[expose] public section

open Finset
namespace Inhomogeneous
noncomputable section
variable {n : ℕ}

def IsSpin (x : Vec n) : Prop := ∀ i, x i = 1 ∨ x i = -1
def Cross (H : Mat n) (x : Vec n) : ℝ :=
  ∑ i, ∑ j, x i * H i j * x j
def Corner (H : Mat n) (b x : Vec n) (i : Fin n) : ℝ :=
  x i * ((x i + ∑ j, H i j * x j) + b i)

lemma spin_neg {x : Vec n} (h : IsSpin x) : IsSpin (-x) := by
  intro i
  rcases h i with q | q <;> simp [q]

lemma paired (H : Mat n) (b x : Vec n) (h : IsSpin x) :
    (∑ i, (Corner H b x i - 1)) + (∑ i, (Corner H b (-x) i - 1)) =
      2 * Cross H x := by
  rw [← sum_add_distrib, Cross, mul_sum]
  apply sum_congr rfl
  intro i _
  have he : (∑ j, x i * H i j * x j) = x i * ∑ j, H i j * x j := by
    rw [mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  rw [he]
  simp only [Corner, Pi.neg_apply, mul_neg, sum_neg_distrib]
  rcases h i with hi | hi <;> rw [hi] <;> ring

lemma cross_avg (H : Mat n) (hz : ∀ i, H i i = 0) (x : Vec n) (k : Fin n) (hk : x k = 0) :
    Cross H (Function.update x k 1) + Cross H (Function.update x k (-1)) = 2 * Cross H x := by
  unfold Cross
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [hi, hj, hz, hk]
  ring

lemma cross_extend (H : Mat n) (hz : ∀ i, H i i = 0) (r : ℝ)
    (hs : ∀ x : Vec n, IsSpin x → r < Cross H x)
    (x : Vec n) (hx : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) :
    r < Cross H x := by
  suffices h : ∀ s : Finset (Fin n), ∀ x : Vec n,
      (∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) →
      (∀ i, i ∉ s → x i = 1 ∨ x i = -1) → r < Cross H x by
    exact h univ x hx (fun i hi => (hi (mem_univ i)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y _ h
    exact hs y (fun i => h i (notMem_empty i))
  | @insert k s _ ih =>
    intro y h h'
    by_cases hk : y k = 0
    · have aux : ∀ a : ℝ, (a = 1 ∨ a = -1) → r < Cross H (Function.update y k a) := by
        intro a ha
        apply ih
        · intro i
          by_cases hi : i = k
          · rw [hi, Function.update_self]
            exact Or.inr ha
          · rw [Function.update_of_ne hi]
            exact h i
        · intro i hi
          by_cases hik : i = k
          · rw [hik, Function.update_self]; exact ha
          · rw [Function.update_of_ne hik]; exact h' i (by simp [hik,hi])
      linarith [cross_avg H hz y k hk, aux 1 (Or.inl rfl), aux (-1) (Or.inr rfl)]
    · apply ih y h
      intro i hi
      by_cases hik : i = k
      · exact hik.symm ▸ ((h k).resolve_left hk)
      · exact h' i (by simp [hik,hi])

lemma cross_pair (H : Mat n) (hz : ∀ i, H i i = 0) (i j : Fin n) (a : ℝ) :
    Cross H (fun k => (if k = i then 1 else 0) + (if k = j then a else 0)) =
    a * (H i j + H j i) := by
  simp only [Cross, add_mul, mul_add, ite_mul, mul_ite, zero_mul, mul_zero,
    one_mul, mul_one, sum_add_distrib, sum_ite_eq', mem_univ, if_true, hz]
  ring

lemma corner_symm (H : Mat n) (hz : ∀ i, H i i = 0) (b : Vec n)
    (hd : 1/2 ≤ (1+H).det)
    (hc : ∀ x, IsSpin x → (∀ i, 0 < Corner H b x i) ∧ (1+H).det < ∏ i, Corner H b x i) :
    0 < 1 - (1+H).det ∧ ∀ i j, i ≠ j → |H i j + H j i| ≤ 2*(1 - (1+H).det) := by
  have hdp : 0 < (1+H).det := by linarith
  have hl : ∀ x : Vec n, IsSpin x → Real.log (1+H).det < ∑ i, (Corner H b x i - 1) := by
    intro x hx
    exact (Real.log_lt_log hdp (hc x hx).2).trans_le
       (log_prod_le_sum_sub univ (Corner H b x) (fun i _ => (hc x hx).1 i))
  have hh : ∀ x : Vec n, IsSpin x → Real.log (1+H).det < Cross H x := by
    intro x hx
    linarith [hl x hx, hl (-x) (spin_neg hx), paired H b x hx]
  have hm : Real.log (1+H).det < 0 := by
    simpa [Cross] using cross_extend H hz _ hh (0 : Vec n) (fun _ => Or.inl rfl)
  have hn : (1 + H).det < 1 := lt_of_not_ge (fun h => hm.not_ge (Real.log_nonneg h))
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hdp)
  rw [Real.log_inv] at ht
  have hmul := mul_le_mul_of_nonneg_left ht hdp.le
  rw [mul_sub, mul_inv_cancel₀ hdp.ne', mul_one] at hmul
  have hlow : -2 * (1-(1+H).det) ≤ Real.log (1+H).det := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (neg_nonneg.mpr hm.le)]
  refine ⟨by linarith, ?_⟩
  intro i j hij
  have hp : ∀ a : ℝ, a=1 ∨ a= -1 → Real.log (1+H).det < a * (H i j + H j i) := by
    intro a ha
    rw [← cross_pair H hz i j]
    apply cross_extend H hz _ hh
    intro k
    by_cases hi : k=i
    · simp [hi,hij]
    · by_cases hj : k=j
      · simp only [if_neg hi, if_pos hj, zero_add]
        exact Or.inr ha
      · simp [hi,hj]
  exact abs_le.mpr ⟨by linarith [hp 1 (Or.inl rfl)], by linarith [hp (-1) (Or.inr rfl)]⟩

end
end Inhomogeneous
