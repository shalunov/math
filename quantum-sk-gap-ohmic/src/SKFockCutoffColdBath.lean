module

public import SKFockBareTime
public import SKColdActualIterateMaps

@[expose] public section

namespace SKFock

open MeasureTheory Set

theorem bareTime_continuous (μ : Measure ℝ) (n : ℕ) : Continuous (bareTime μ n) := by
  unfold bareTime Transfer.free
  fun_prop

theorem bareTime_even (μ : Measure ℝ) (n : ℕ) : Function.Even (bareTime μ n) := by
  intro t
  simp only [bareTime,Transfer.free,abs_neg]

theorem bareTime_antitone (μ : Measure ℝ) (n : ℕ) : AntitoneOn (bareTime μ n) (Ici 0) := by
  intro s hs t ht h
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  unfold Transfer.free
  rw [abs_of_nonneg (show 0≤s from hs),abs_of_nonneg (show 0≤t from ht),Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (cutoffGrid_pos n j).le)

theorem bareTime_actual_mass_upper (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0<w) (hχ : Integrable (fun w => 2/w) μ) (n : ℕ) :
    (∫ t, bareTime μ n t) ≤ ∫ w, 2/w ∂μ := by
  have hh := bareTime_cosine μ n 0
  simp only [zero_mul,Real.cos_zero,one_mul,zero_pow (by decide : 2≠0)] at hh
  rw [hh]
  exact (original_bare_cutoff_axis μ hpos hχ 0 le_rfl).2 n

/-- The genuine finite positive oscillator approximation is an
admissible original fixed-input line bath. Not a circle-to-line proof. -/
noncomputable def canonicalCutoffColdBath (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0<w) (hmass : μ.real univ = 1) (n : ℕ) : SKCold.ColdIterBath := by
  have hμ : μ≠0 := by intro h; simp [h] at hmass
  refine ⟨bareTime μ n,(bareTime_continuous μ n).measurable,fun t => ?_⟩
  rw [abs_of_nonneg (bareTime_nonneg μ n t),← hmass]
  exact (bareTime_le_line μ n t hpos).trans (Transfer.line_bound ⟨hpos,hμ⟩ t)

theorem canonicalCutoffColdBath_exact (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0<w) (hmass : μ.real univ=1) (hχ : Integrable (fun w => 2/w) μ)
    (Γ : ℝ) (hstrict : (∫ w, 2/w ∂μ)<Γ) (n : ℕ) :
    let K := (canonicalCutoffColdBath μ hpos hmass n).val
    Continuous K ∧ Integrable K ∧ Function.Even K ∧ (∀ t, 0≤K t) ∧
      AntitoneOn K (Ici 0) ∧ (∫ t, K t)<Γ :=
  ⟨bareTime_continuous μ n,bareTime_integrable μ n,bareTime_even μ n,bareTime_nonneg μ n,
    bareTime_antitone μ n,(bareTime_actual_mass_upper μ hpos hχ n).trans_lt hstrict⟩

end SKFock

#print axioms SKFock.canonicalCutoffColdBath_exact
