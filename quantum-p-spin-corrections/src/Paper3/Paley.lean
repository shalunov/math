module

public import Paper3.MomentRate
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
def many (n p : ℕ) (t : ℝ) := {g : Couplings n p | mean n p t / 2 ≤ Y t g}
def chance (n p : ℕ) (t : ℝ) := (disorder n p).real (many n p t)

theorem event_meas (n p : ℕ) (t : ℝ) : MeasurableSet (many n p t) :=
  measurableSet_le measurable_const (YB n p t).meas

theorem paley_aux (n p : ℕ) (t : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    k * mean n p t ≤ second n p t + chance n p t * k^2 := by
  let m := mean n p t
  have hi := ((YB n p t).int (disorder n p)).const_mul (2*k)
  have hj := (YsqB n p t).int (disorder n p)
  have hc : Integrable (fun _g => k*m) (disorder n p) := integrable_const _
  have he := (integrable_const (μ:=disorder n p) (k^2)).indicator (event_meas n p t)
  have hh := integral_mono hi ((hc.add hj).add he) (by
    intro g
    simp only [Pi.add_apply]
    by_cases h : g ∈ many n p t
    · rw [Set.indicator_of_mem h]
      have hm : 0 ≤ m := integral_nonneg fun z => sum_nonneg fun x _ => hit_nn x t z
      nlinarith [mul_nonneg hk hm,sq_nonneg (Y t g-k)]
    rw [Set.indicator_of_notMem h]
    have hu : Y t g < m/2 := lt_of_not_ge h
    nlinarith [mul_le_mul_of_nonneg_left hu.le hk,sq_nonneg (Y t g)])
  have ha : Integrable (fun g => k*m+(Y t g)^2) (disorder n p) := hc.add hj
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add ha he, integral_add hc hj,
    integral_const,probReal_univ,one_smul,integral_indicator_const _ (event_meas n p t),
    smul_eq_mul,← second,← mean] at hh
  unfold m at hh
  unfold chance
  linarith

theorem paley (hm : 0 < mean n p t) : 1 ≤ 4 * momentRatio n p t * chance n p t := by
  have hs := (pow_pos hm 2).trans_le (jensen n p t)
  have hh := paley_aux n p t (k:=2*second n p t/mean n p t) (by positivity)
  rw [div_mul_cancel₀ _ hm.ne'] at hh
  unfold momentRatio
  field_simp at hh ⊢
  linarith

theorem Guard.chance_lower {d : ℝ} (hg : Guard p t d) (ht : 0 ≤ t) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n*(d+u))) ≤ chance n p t := by
  filter_upwards [hg.ratio_upper ht (half_pos hu),mean_lower p ht zero_lt_one,
    (decay (half_pos hu)).eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with n h hl hh
  have hc : 0 ≤ chance n p t := measureReal_nonneg
  apply le_of_mul_le_mul_left _ (show 0 < 4 * Real.exp (n*(d+u/2)) by positivity)
  refine le_trans ?_ ((paley ((Real.exp_pos _).trans_le hl)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hc))
  rw [mul_assoc,← Real.exp_add,show n*(d+u/2)+ -(n*(d+u)) = -(n*(u/2)) by ring]
  linarith
end Paper3.High
