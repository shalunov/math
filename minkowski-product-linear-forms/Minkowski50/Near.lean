module

public import Minkowski50.DetBound

@[expose] public section

open Finset
namespace Inhomogeneous
noncomputable section
variable {n : ℕ}

def offset (H : Mat n) (c : Vec n) : Vec n :=
  fun i => 2 * c i - ∑ j, (1+H) i j

lemma abs_of_spin (x : Vec n) (h : IsSpin x) (i : Fin n) : |x i| = 1 := by
  rcases h i with hx|hx <;> simp [hx]

lemma spin_square (x : Vec n) (h : IsSpin x) (i : Fin n) : x i * x i = 1 := by
  rcases h i with hx|hx <;> simp [hx]

lemma corner_pos (H : Mat n) (b : Vec n) (hsmall : ∀ i, (∑ j, |H i j|) + |b i| < 1)
    (x : Vec n) (h : IsSpin x) (i : Fin n) : 0 < Corner H b x i := by
  have hz : |(∑ j, H i j * x j) + b i| < 1 := by
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    apply lt_of_le_of_lt (add_le_add_left (abs_sum_le_sum_abs _ _) _)
    simpa [abs_mul, abs_of_spin x h] using hsmall i
  unfold Corner
  rw [add_assoc, mul_add, spin_square x h i]
  have hb : |x i * ((∑ j, H i j * x j) + b i)| < 1 := by
    simpa [abs_mul, abs_of_spin x h] using hz
  linarith [(abs_lt.mp hb).1]

lemma corner_value (H : Mat n) (c x : Vec n) (h : IsSpin x) (z : Fin n → ℤ)
    (hz : ∀ i, 2 * (z i : ℝ) = 1-x i) (i : Fin n) :
    |Corner H (offset H c) x i| = 2 * |(∑ j, (1+H) i j * (z j : ℝ)) - c i| := by
  have aux : ∑ j, (1 + H) i j * x j = x i + ∑ j, H i j * x j := by
    simp [Matrix.one_apply, add_mul, sum_add_distrib, ite_mul]
  have hz' : 2 * (∑ j, (1 + H) i j * (z j : ℝ)) =
      (∑ j, (1 + H) i j) - (∑ j, (1+H) i j * x j) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm, hz j]
    ring
  unfold Corner offset
  rw [abs_mul, abs_of_spin x h, one_mul, ← aux]
  have he : (∑ j, (1+H) i j * x j) + (2*c i - ∑ j, (1+H) i j) =
      -(2*((∑ j, (1+H) i j * (z j : ℝ)) - c i)) := by linarith
  rw [he, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem local_center_hit (H : Mat n) (c : Vec n)
    (hz : ∀ i, H i i = 0) (hd : 1/2 ≤ (1+H).det)
    (hs : ∀ i j, 4 * permCount n * |H i j| ≤ 1)
    (hc : ∀ i, (∑ j, |H i j|) + |offset H c i| < 1) :
    Hit (1+H) c := by
  by_contra hf
  have hcorner : ∀ x, IsSpin x → (∀ i, 0 < Corner H (offset H c) x i) ∧
      (1+H).det < ∏ i, Corner H (offset H c) x i := by
    intro x hx
    have hp := corner_pos H _ hc x hx
    refine ⟨hp, ?_⟩
    let z : Fin n → ℤ := fun i => if x i = 1 then 0 else 1
    have hz' : ∀ i, 2 * (z i : ℝ) = 1-x i := by
      intro i
      rcases hx i with hi|hi <;> norm_num [z,hi]
    have hlt : |(1+H).det| / 2^n < ∏ i, |(∑ j, (1+H) i j * (z j : ℝ)) - c i| :=
      lt_of_not_ge (fun h => hf ⟨z,h⟩)
    have ht : (1+H).det < (2:ℝ)^n * (∏ i, |(∑ j, (1+H) i j * (z j : ℝ)) - c i|) := by
      rw [mul_comm]
      exact lt_of_le_of_lt (le_abs_self _) ((div_lt_iff₀ (by positivity)).mp hlt)
    have eq : (∏ i, Corner H (offset H c) x i) =
        ∏ i, (2 * |(∑ j, (1+H) i j * (z j : ℝ)) - c i|) := by
      apply prod_congr rfl
      intro i _
      rw [← corner_value H c x hx z hz' i, abs_of_pos (hp i)]
    rw [eq, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    exact ht
  obtain ⟨hdef,hsym⟩ := corner_symm H hz _ hd hcorner
  exact det_obstruction H hz hs hdef hsym

lemma row_rescale (A : Mat n) (c d : Vec n) (hd : ∀ i, d i ≠ 0)
    (h : Hit (Matrix.diagonal d * A) (fun i => d i * c i)) : Hit A c := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x,?_⟩
  have ht : 0 < ∏ i, |d i| := prod_pos (fun i _ => abs_pos.mpr (hd i))
  have he : (∏ i, |(∑ j, (Matrix.diagonal d * A) i j * (x j : ℝ)) -
      (fun i => d i * c i) i|) =
      (∏ i, |d i|) * ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [Matrix.diagonal_mul, mul_assoc, ← mul_sum, ← mul_sub, abs_mul]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, abs_mul, abs_prod, mul_div_assoc] at hx
  exact (mul_le_mul_iff_right₀ ht).mp hx

end
end Inhomogeneous
