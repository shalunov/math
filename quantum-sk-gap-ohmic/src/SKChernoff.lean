module
public import SKMixTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

theorem tilt_choice {ε : ℝ} (he : 0 < ε) (Γ β : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ β*Γ*(Real.cosh θ-1) < θ/2*ε^2 := by
  have a : Tendsto (fun t : ℝ => β*Γ*((Real.cosh t-1)/t)) (𝓝[>] 0) (𝓝 0) := by
    have p := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_cosh 0)).mono_left
      (nhdsGT_le_nhdsNE 0)
    simpa only [zero_add,Real.sinh_zero,Real.cosh_zero,smul_eq_mul,← div_eq_inv_mul,mul_zero] using
      p.const_mul (β*Γ)
  obtain ⟨t,h,u⟩ := ((a.eventually (gt_mem_nhds (show 0 < ε^2/2 by positivity))).and
    eventually_mem_nhdsWithin).exists
  change 0 < t at u
  rw [← mul_div_assoc,div_lt_iff₀ u] at h
  exact ⟨t,u,by linarith⟩

theorem four_absorb {x y : ℝ} (h : x < y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, 4*Real.exp (n*x) ≤
      Real.exp (n*y)*Real.exp (-(c*n)) := by
  let c := (y-x)/2
  have p : 0 < c := by unfold c;linarith
  refine ⟨c,p,?_⟩
  filter_upwards [(volume_exp_zero p 4).eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [← Real.exp_add,show n*y + -(c*n) = n*x+n*c by unfold c;ring,Real.exp_add,mul_comm 4]
  rw [Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at hn
  exact mul_le_mul_of_nonneg_left hn.le (Real.exp_pos _).le

theorem exp_markov {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
    {f : P → ℝ} (a : Tame f) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Real.exp (t*u)*μ.real {p | u < f p} ≤ ∫ p, Real.exp (t*f p) ∂μ := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le)
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (tame_int (tame_exp (tame_mul (tame_const t) a))) (Real.exp (t*u)))
  intro p h
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt h) ht.le)

-- REPORTS
end SK
end
end
#check SK.tilt_choice
#print axioms SK.tilt_choice
#check SK.four_absorb
#print axioms SK.four_absorb
#check SK.exp_markov
#print axioms SK.exp_markov
