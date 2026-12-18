module

public import Paper3.Entropy
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
theorem tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (1/Real.cosh x^2) x := by
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  rw [show Real.tanh = fun u => Real.sinh u / Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
  simp only [← sq,Real.cosh_sq_sub_sinh_sq] at hd
  exact hd

theorem tanh_concave : ConcaveOn ℝ (Set.Ici 0) Real.tanh := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _)
  · exact fun u _ => (tanh_deriv u).continuousAt.continuousWithinAt
  · exact fun u _ => (tanh_deriv u).differentiableAt.differentiableWithinAt
  intro x hx y hy hxy
  have h₁ : 0 ≤ x := interior_subset hx
  have h₂ : 0 ≤ y := interior_subset hy
  have h₃ := Real.cosh_le_cosh.mpr (show |x| ≤ |y| by
    rw [abs_of_nonneg h₁,abs_of_nonneg h₂]; exact hxy)
  rw [(tanh_deriv x).deriv,(tanh_deriv y).deriv]
  exact one_div_le_one_div_of_le (pow_pos (Real.cosh_pos _) _)
    (pow_le_pow_left₀ (Real.cosh_pos _).le h₃ _)

theorem chord (hx : 0 ≤ x) (hu : x ≤ 4) : x*Real.tanh 2/4 ≤ Real.tanh (x/2) := by
  have hh := tanh_concave.2 (Set.mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 2))
    (Set.mem_Ici.mpr (le_refl 0)) (show 0 ≤ x/4 by positivity)
    (show 0 ≤ 1-x/4 by linarith) (by ring)
  simp only [smul_eq_mul,Real.tanh_zero,mul_zero,add_zero,show x/4*2=x/2 by ring] at hh
  linarith

def ratio (r : ℝ) := (1-r)/(1+r)
theorem ratio_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : ratio y ≤ ratio x := by
  have hy := hx.trans h
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem tanh_ratio (x : ℝ) : Real.tanh (x/2) = ratio (Real.exp (-x)) := by
  have hh : Real.exp (-x) = Real.exp (-(x/2)) / Real.exp (x/2) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,ratio,hh]
  have h₁ := Real.exp_pos (x/2)
  have h₂ := Real.exp_pos (-(x/2))
  field_simp

theorem tanh_mono : Monotone Real.tanh := by
  intro x y h
  have ht (z : ℝ) : Real.tanh z = ratio (Real.exp (-(2*z))) := by
    simpa using tanh_ratio (2*z)
  rw [ht x,ht y]
  exact ratio_anti (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))

theorem ratio_pow (p : ℕ) (hr : 0 ≤ r) : Real.tanh (p*(1-r)/2) ≤ ratio (r^p) := by
  rw [tanh_ratio,show -(p*(1-r)) = (p:ℝ)*(r-1) by ring,Real.exp_nat_mul]
  exact ratio_anti (pow_nonneg hr _) (pow_le_pow_left₀ hr
    (by linarith [Real.add_one_le_exp (r-1)]) _)

theorem tanh_two : 3/4 < Real.tanh 2 := by
  have h : 2 < Real.exp 1 := Real.exp_one_gt_two
  have h₄ : 7 < Real.exp 4 := by
    rw [show (4:ℝ) = (4:ℕ)* (1:ℝ) by norm_num,Real.exp_nat_mul]
    exact lt_trans (by norm_num : (7:ℝ) < 2^4) (pow_lt_pow_left₀ h (by norm_num) (by norm_num))
  have he : Real.exp (-4) < 1/7 := by rw [Real.exp_neg,← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) h₄
  have ht := tanh_ratio 4
  rw [show (4:ℝ)/2 = 2 by norm_num] at ht
  rw [ht,ratio,lt_div_iff₀ (by positivity)]
  linarith

theorem entropy_small (hx : x ∈ Set.Icc (0:ℝ) (1/10)) : h x < 2/5 := by
  obtain ⟨h₁,h₂⟩ := entropy_ceiling (x:=x) ⟨hx.1,by linarith [hx.2]⟩ 2
  have he : Real.exp (-2) < 1/6 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_lt_one_div_of_lt (by norm_num)
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  linarith [hx.2]
end Paper3.High
