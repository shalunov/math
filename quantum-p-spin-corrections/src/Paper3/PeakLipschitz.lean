module

public import Paper3.Maximum
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
theorem spin_cauchy (hn : 0 < n) (g f : Couplings n p) (x : Spin n) :
    (U g x - U f x)^2 ≤ n/2 * ∑ w, (g w - f w)^2 := by
  unfold U
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  have hc := sum_mul_sq_le_sq_mul_sq univ (coeff x) (fun w => g w-f w)
  have he : (∑ w : Word n p, (coeff x w)^2) = n/2 := by
    simp_rw [sq]
    rw [gram,overlap_self hn,one_pow,mul_one]
  rwa [he] at hc

theorem peak_lipschitz (hn : 0 < n) (g f : Couplings n p) :
    |peak g/n-peak f/n| ≤ 1/Real.sqrt (2*n) * Real.sqrt (∑ w, (g w-f w)^2) := by
  have aux (u v : Couplings n p) :
      peak u/n - peak v/n ≤ 1/Real.sqrt (2*n) * Real.sqrt (∑ w, (u w-v w)^2) := by
    obtain ⟨x,hx⟩ := peak_point u
    rw [hx,← sub_div]
    apply le_trans (div_le_div_of_nonneg_right
      (sub_le_sub le_rfl (below v x)) (by positivity : (0:ℝ) ≤ n))
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,mul_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    refine (div_le_div_of_nonneg_right (spin_cauchy hn u v x) (by positivity : (0:ℝ)≤(n:ℝ)^2)).trans_eq ?_
    field_simp
  have hh := aux f g
  have e (w) : (f w-g w)^2 = (g w-f w)^2 := by ring
  simp_rw [e] at hh
  exact abs_le.mpr ⟨by linarith,aux g f⟩

theorem many_peak (hm : 0 < mean n p t) (g : Couplings n p) (h : g ∈ many n p t) :
    n*t ≤ peak g := by
  have hy : 0 < Y t g := (half_pos hm).trans_le h
  by_contra! hb
  have he (x : Spin n) : hit t x g = 0 := if_neg ((below g x).trans_lt hb).not_ge
  simp [Y,he] at hy
end Paper3.High
