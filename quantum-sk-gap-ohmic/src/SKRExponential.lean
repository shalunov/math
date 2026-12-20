module
public import SKRTilt

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

theorem weighted_word_series (μ : Measure SingleLoop) [IsProbabilityMeasure μ]
    {W : SingleLoop → ℝ} (h : Tame W) (l : List ℝ) :
    HasSum (fun n : ℕ => (∫ p, W p ^ n * pinWord l p ∂μ) / n.factorial)
      (∫ p, Real.exp (W p) * pinWord l p ∂μ) := by
  have e (t : ℝ) : HasSum (fun n : ℕ => t ^ n / n.factorial) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  obtain ⟨B,b⟩ := h.2
  simp_rw [← integral_div]
  refine hasSum_integral_of_dominated_convergence
    (fun n (_ : SingleLoop) => B ^ n / n.factorial)
    (fun n => ((tame_mul (tame_power h n) (pin_tame l)).1.div_const _).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => (e B).summable)
    (integrable_const _) (Eventually.of_forall fun p => ?_)
  · rw [Real.norm_eq_abs,abs_div,abs_mul,pin_word_abs,mul_one,abs_pow,abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ _)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (b p) _) (Nat.cast_nonneg _)
  · apply ((e (W p)).mul_right (pinWord l p)).congr_fun
    intro n
    rw [div_mul_eq_mul_div]

theorem tilt_word_power (hg : 0 ≤ Γ) (j : GridGood Γ hb w)
    (d : unitProfile Γ hb w =ᵐ[clock2] D) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (q y : ℝ) (n : ℕ) :
    let W := spinExp β (shiftedMark (β^2/4) 0 D) q y
    cutInvariant (freeLoops 1 Γ β) β (β*a) (fun p => W p ^ n) := by
  intro W
  have := free_prob hg hb 1
  induction n with
  | zero =>
    intro l i
    simp only [pow_zero,one_mul]
    exact free_word_shift hg (clock_duration hb ha) l i
  | succ n ih =>
    let F := fun p => W p ^ n
    have t : Tame F := tame_power (spin_bounded ..) _
    have k := cut_linear y (β^2/2) (tame_mul t (mean_tame ..))
      (tame_mul t (tame_avg (pairTerm_tame hg hb w q) clock2))
      (insert_mean hb ha t ih) (insert_pair hg j ha q t ih)
    have e : (fun p => W p ^ (n+1)) = fun p =>
        y * (F p * timeMean β 0 p) + β^2/2 * (F p * (∫ v, pairTerm Γ hb w q (p,v) ∂clock2)) := by
      funext p
      rw [pow_succ]
      change F p * spinExp β (shiftedMark _ _ _) q y p = _
      rw [pair_exponent hg j d]
      ring
    rw [e];exact k

theorem conditional_word (hg : 0 ≤ Γ) (j : GridGood Γ hb w)
    (d : unitProfile Γ hb w =ᵐ[clock2] D) (hc : a ∈ Set.Icc 0 β)
    (q y : ℝ) (l : List ℝ) (i : ∀ t ∈ l, t ∈ Set.Icc 0 β) :
    let μ := conditionalSite Γ β (shiftedMark (β^2/4) 0 D) q y
    (∫ p, pinWord l p ∂μ) = ∫ p, pinWord (l.map (cutAt β a)) p ∂μ := by
  have := free_prob hg hb 1
  have h : a/β ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hc.1 hb.le,(div_le_one hb).mpr hc.2⟩
  let W := spinExp β (shiftedMark (β^2/4) 0 D) q y
  have t : Tame W := spin_bounded ..
  dsimp only [conditionalSite]
  rw [reweight_int t,reweight_int t]
  congr 1
  apply (weighted_word_series _ t l).unique
  apply (weighted_word_series _ t (l.map (cutAt β a))).congr_fun
  intro n
  have b := tilt_word_power hg j d h q y n l i
  rw [mul_div_cancel₀ _ hb.ne'] at b
  exact congrArg (· / (n.factorial:ℝ)) b

-- REPORTS
end SK
end
end
#check SK.weighted_word_series
#print axioms SK.weighted_word_series
#check SK.tilt_word_power
#print axioms SK.tilt_word_power
#check SK.conditional_word
#print axioms SK.conditional_word
