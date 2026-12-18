module

public import Paper3.Bernoulli
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
theorem weight (hn : 0 < n) (x y : Spin n) :
    Real.exp (n*rate |overlap x y|) = 2^n * mass x ((dist x y:ℝ)/n) y := by
  rw [rate_abs,rate,agreement hn,likelihood hn,mul_sub,sub_eq_add_neg,Real.exp_add,
    Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem all_weights (hn : 0 < n) (x : Spin n) :
    (∑ y, Real.exp (n*rate |overlap x y|)) ≤ 2^n * ((n:ℝ)+1) := by
  simp_rw [weight hn,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ y, ∑ k ∈ range (n+1), mass x ((k:ℝ)/n) y := by
      apply sum_le_sum
      intro y _
      exact single_le_sum (f:=fun k : ℕ => mass x ((k:ℝ)/n) y)
        (fun k hk => mass_nn x y (freq hn (Nat.lt_succ_iff.mp (mem_range.mp hk))))
        (mem_range.mpr (Nat.lt_succ_of_le (dist_le x y)))
    _ = _ := by rw [sum_comm]; simp [normalized]

theorem fiber (hn : 0 < n) (x : Spin n) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ((#{y | |overlap x y| = r} : ℕ) : ℝ) ≤ 2*2^n * Real.exp (-(n*rate r)) := by
  let s := univ.filter (fun y => |overlap x y| = r)
  let f := fun y => mass x ((1-r)/2) y + mass x ((1- -r)/2) y
  have h₁ := mass_nn x (u:=(1-r)/2)
  have h₂ := mass_nn x (u:=(1- -r)/2)
  have h₃ (y) := h₁ y (split_mem ⟨by linarith [hr.1],hr.2⟩)
  have h₄ (y) := h₂ y (split_mem ⟨by linarith [hr.2],by linarith [hr.1]⟩)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  calc
    _ = ∑ _y ∈ s, Real.exp (n*rate r) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ s, 2^n * f y := by
      apply sum_le_sum
      intro y hy
      have e := (mem_filter.mp hy).2
      rw [← e,weight hn,← agreement hn]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases (abs_eq hr.1).mp e with h|h
      · rw [h]; exact le_add_of_nonneg_right (h₄ y)
      rw [h]; exact le_add_of_nonneg_left (h₃ y)
    _ ≤ ∑ y, 2^n * f y := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun y _ _ => mul_nonneg (by positivity) (add_nonneg (h₃ y) (h₄ y)))
    _ = _ := by rw [← mul_sum]; unfold f; rw [sum_add_distrib,normalized,normalized]; ring

theorem pair_fraction (hn : 0 < n) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (∑ x : Spin n, ((#{y | |overlap x y| = r} : ℕ) : ℝ)) / ((2:ℝ)^n)^2 ≤
      2*Real.exp (-(n*rate r)) := by
  rw [div_le_iff₀ (by positivity : 0 < ((2:ℝ)^n)^2)]
  refine (sum_le_sum (s:=univ) (fun x _ => fiber hn x hr)).trans_eq ?_
  rw [sum_const,card_univ,card_spin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring
end Paper3.High
