module

public import Paper3.Envelopes
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology
namespace Paper3.Thermo
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {L : ℝ} {X : ℕ → Ω → ℝ}

def Bound (μ : Measure Ω) (L : ℝ) (X : ℕ → Ω → ℝ) :=
  ∀ n : ℕ, 0 < n → ∀ s : ℝ, Integrable (fun x => Real.exp (s*X n x)) μ ∧
    (∫ x, Real.exp (s*X n x) ∂μ) ≤ Real.exp (n*s^2*L^2/2)

theorem upper_tail (hL : 0 < L) (h : Bound μ L X) {δ : ℝ} (hd : 0 < δ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, X n x / n < δ := by
  let s := δ / L^2
  let r := Real.exp (-(s*δ/2))
  have hs : 0 < s := by unfold s; positivity
  have he : s*L^2 = δ := div_mul_cancel₀ _ (by positivity)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [mul_pos hs hd])
  let A (n : ℕ) := {x | δ ≤ X n x / n}
  have hb (n : ℕ) : μ (A n) ≤ ENNReal.ofReal (r^n) := by
    rw [← ofReal_measureReal (μ:=μ) (s:=A n)]
    apply ENNReal.ofReal_le_ofReal
    rcases Nat.eq_zero_or_pos n with hn|hn
    · simp [A,hn,not_le.mpr hd]
    obtain ⟨hi,hu⟩ := h n hn s
    have ha : A n ⊆ {x | Real.exp (s*(δ*n)) ≤ Real.exp (s*X n x)} := by
      intro x hx
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((le_div_iff₀ (by positivity : (0:ℝ)<n)).mp hx) hs.le)
    refine (measureReal_mono ha).trans ?_
    apply le_of_mul_le_mul_left _ (Real.exp_pos (s*(δ*n)))
    apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) hi _).trans
    apply hu.trans_eq
    unfold r
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    linear_combination n*s/2 * he
  have ht : (∑' n, μ (A n)) ≠ ⊤ := by
    apply ne_of_lt
    apply (ENNReal.tsum_le_tsum hb).trans_lt
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => pow_nonneg hr.le i)
      (summable_geometric_of_lt_one hr.le hr')]
    exact ENNReal.ofReal_lt_top
  exact (ae_eventually_notMem ht).mono fun x hx => hx.mono fun _ hn => lt_of_not_ge hn

theorem self_average (hL : 0 < L) (h : Bound μ L X) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => X n x / n) atTop (𝓝 0) := by
  have hn : Bound μ L (fun n x => -X n x) := by
    intro n hn s
    simpa only [mul_neg,neg_mul,neg_sq] using h n hn (-s)
  have hh (m : ℕ) : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, |X n x/n| < 1/((m:ℝ)+1) := by
    have hm : 0 < 1/((m:ℝ)+1) := by positivity
    filter_upwards [upper_tail hL h hm,upper_tail hL hn hm] with x hx hy
    filter_upwards [hx,hy] with n hu hl
    rw [neg_div] at hl
    exact abs_lt.mpr ⟨by linarith,hu⟩
  filter_upwards [ae_all_iff.mpr hh] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hx m] with n h'
  rw [Real.dist_eq,sub_zero]
  exact h'.trans hm
end Paper3.Thermo
