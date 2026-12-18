module

public import Paper3.Uniform
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
def hit (t : ℝ) (x : Spin n) (g : Couplings n p) : ℝ :=
  if n*t ≤ U g x then 1 else 0
def density (b : ℝ) (x : Spin n) (g : Couplings n p) :=
  Real.exp (2*b*U g x - n*b^2)

theorem hit_meas (p : ℕ) (x : Spin n) (t : ℝ) : Measurable (hit (p:=p) t x) :=
  Measurable.ite (measurableSet_le measurable_const
    ((continuous_apply x).comp continuous_U).measurable) measurable_const measurable_const
theorem hit_nn (x : Spin n) (t : ℝ) (g : Couplings n p) : 0 ≤ hit t x g := by
  unfold hit; split <;> norm_num
theorem hit_B (p : ℕ) (x : Spin n) (t : ℝ) : Interp.B (hit (p:=p) t x) := by
  apply Interp.B.of_bound (hit_meas p x t) (c:=1)
  intro g; unfold hit; split <;> norm_num

theorem density_mean (hn : 0 < n) (p : ℕ) (x : Spin n) (b : ℝ) :
    (∫ g, density b x g ∂disorder n p) = 1 := by
  unfold density
  simp_rw [Real.exp_sub]
  rw [integral_div,potentialLaplace hn,show n*(2*b)^2/4 = n*b^2 by ring,
    div_self (Real.exp_pos _).ne']
theorem density_int (hn : 0 < n) (p : ℕ) (x : Spin n) (b : ℝ) :
    Integrable (density b x) (disorder n p) :=
  Integrable.of_integral_ne_zero ((density_mean hn p x b).trans_ne one_ne_zero)

theorem tilt_cover (ht : 0 ≤ t) {u : ℝ} (hu : 0 < u) (x : Spin n) (g : Couplings n p) :
    density (t+u) x g ≤
    Real.exp (-(n*u^2)) * (density t x g + density (t+2*u) x g) +
      Real.exp (n*((t+u)^2+2*(t+u)*u)) * hit t x g := by
  unfold density hit
  rw [mul_add (Real.exp _),← Real.exp_add,← Real.exp_add]
  split
  next hx =>
    rw [mul_one]
    by_cases hh : U g x ≤ n*(t+2*u)
    · exact le_add_of_nonneg_of_le (by positivity) (Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_left hh (add_nonneg ht hu.le)]))
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_add_of_nonneg_of_le (by positivity)
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hh) hu.le]
  next hx =>
    rw [mul_zero,add_zero]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) hu.le]

theorem tilted_lower (hn : 0 < n) (ht : 0 ≤ t) {u : ℝ} (hu : 0 < u) (x : Spin n) (p : ℕ) :
    1 ≤ Real.exp (-(n*u^2))*2 + Real.exp (n*((t+u)^2+2*(t+u)*u)) *
      ∫ g, hit t x g ∂disorder n p := by
  have hi := density_int hn p x
  have h₁ := (hi t).add (hi (t+2*u))
  have h₂ := (hit_B p x t).int (disorder n p)
  have hh := integral_mono (hi (t+u))
    ((h₁.const_mul (Real.exp (-(n*u^2)))).add
      (h₂.const_mul (Real.exp (n*((t+u)^2+2*(t+u)*u))))) (tilt_cover ht hu x)
  have h₃ : Integrable (fun g => density t x g + density (t+2*u) x g) (disorder n p) := h₁
  simp only [Pi.add_apply] at hh
  rw [density_mean hn,integral_add (h₃.const_mul _) (h₂.const_mul _),integral_const_mul,
    integral_const_mul,integral_add (hi t) (hi _),density_mean hn,density_mean hn,
    one_add_one_eq_two] at hh
  exact hh

theorem decay {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => Real.exp (-(n*d))) atTop (𝓝 0) := by
  simp_rw [← mul_neg,Real.exp_nat_mul]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))

theorem one_lower (p : ℕ) (ht : 0 ≤ t) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Spin n, Real.exp (-(n*(t^2+d))) ≤ ∫ g, hit t x g ∂disorder n p := by
  have hh : Continuous (fun u : ℝ => (t+u)^2+2*(t+u)*u) := by fun_prop
  have he := (hh.tendsto 0).eventually_lt_const
    (show (t+0)^2+2*(t+0)*0 < t^2+d by linarith)
  obtain ⟨u,h₁,h₂⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:= (0:ℝ)) (s:=Set.Ioi 0))).exists
  have hu : 0 < u := h₂
  let v := (t+u)^2+2*(t+u)*u
  have hv : 0 < t^2+d-v := sub_pos.mpr h₁
  filter_upwards [eventually_gt_atTop 0,
    (decay (pow_pos hu 2)).eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    (decay hv).eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn h₃ h₄
  intro x
  have hc := tilted_lower hn ht hu x p
  apply le_of_mul_le_mul_left _ (Real.exp_pos (n*v))
  rw [← Real.exp_add,show n*v + -(n*(t^2+d)) = -(n*(t^2+d-v)) by ring]
  unfold v at *
  linarith
end Paper3.High
