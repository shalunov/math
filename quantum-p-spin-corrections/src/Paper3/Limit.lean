module

public import Paper3.Transfer
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology
namespace Paper3

/-- The transfer lemma for arbitrary deterministic finite path measures.
The clipped weight may depend on the disorder. -/
theorem restricted_transfer (p : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (μ : (n : ℕ) → Measure (Paths n)) [∀ n, IsFiniteMeasure (μ n)]
    (W : (n : ℕ) → Couplings n p → ℝ)
    (hm : ∀ n, 0 < n → 0 < (μ n).real Set.univ)
    (hw : ∀ n, 0 < n → ∀ g, 0 ≤ W n g ∧ W n g ≤ pathTrace (μ n) L g)
    (hi : ∀ n, 0 < n → Integrable (W n) (disorder n p))
    (hi2 : ∀ n, 0 < n → Integrable (fun g => W n g ^ 2) (disorder n p))
    (hpos : ∀ n, 0 < n → 0 < ∫ g, W n g ∂disorder n p)
    (A : ℝ)
    (hfirst : Tendsto (fun n : ℕ => Real.log (∫ g, W n g ∂disorder n p) / n) atTop (𝓝 A))
    (hZ : Tendsto (fun n : ℕ => Real.log (∫ g, pathTrace (μ n) L g ∂disorder n p) / n)
      atTop (𝓝 A))
    (hsecond : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop,
      (∫ g, W n g ^ 2 ∂disorder n p)/(∫ g, W n g ∂disorder n p)^2 ≤ Real.exp (n*d)) :
    Tendsto (fun n : ℕ => (∫ g, logTrace (μ n) L g ∂disorder n p)/n) atTop (𝓝 A) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let r := (A-b)/3
    have hr : 0 < r := by unfold r; linarith
    let s := r / (1+2*L^2)
    have hs : 0 < s := by unfold s; positivity
    have hs' : 2*s*L^2 < r := by
      have he : s*(1+2*L^2)=r := div_mul_cancel₀ _ (by positivity)
      linarith
    filter_upwards [eventually_gt_atTop (0:ℕ),hsecond (r*s) (mul_pos hr hs),
      hfirst.eventually (lt_mem_nhds (show A-r < A by linarith))] with n hn h2 ha
    have h := restricted_lower (μ n) (hm n hn) hn hL (hw n hn) (hi n hn) (hi2 n hn)
      (hpos n hn) rfl (mul_pos hr hs).le hs h2
    rw [mul_div_cancel_right₀ r hs.ne'] at h
    apply lt_of_lt_of_le _ h
    linarith [show 3*r=A-b by unfold r; ring]
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℕ),hZ.eventually (gt_mem_nhds hb)] with n hn h
    have hu := restricted_upper (μ n) (hm n hn) p hL
    have hl := Real.log_le_log (Real.exp_pos _) hu
    rw [Real.log_exp] at hl
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hl (Nat.cast_nonneg n)) h
end Paper3
