module

public import PhysicalHalfCuts
@[expose] public section

noncomputable section
set_option maxHeartbeats 300000
set_option linter.style.haveILetI false
open MeasureTheory Filter
open scoped ENNReal
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Labels Paper3.Cut
variable {n : ℕ}

def uniformWindow (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b-a))⁻¹ • volume.restrict (Set.Icc a b)

theorem uniformWindow_prob {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (uniformWindow a b) := by
  refine ⟨?_⟩
  unfold uniformWindow
  rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    Real.volume_Icc,smul_eq_mul,ENNReal.inv_mul_cancel]
  · exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'
  · exact ENNReal.ofReal_lt_top.ne

theorem original_variance_action (hn : 0<n) (p : ℕ) {T : ℝ} (hT : 0<T)
    (ω : Paths n) :
    actionV T (fun s => ‖FrozenUpper.physical_feature p s - bareFeatureMean p T ω‖^2) ω
    = T*(1-‖bareFeatureMean p T ω‖^2) := by
  haveI : IsProbabilityMeasure (rotationProb T) := rotationProb_probability hT
  let v (t : ℝ) := FrozenUpper.physical_feature p (state ω t)
  let z := bareFeatureMean p T ω
  have hv : Measurable v := (measurable_of_countable (FrozenUpper.physical_feature (n:=n) p)).comp
    (measurable_state.comp (f := fun t : ℝ => (ω, t)) (measurable_const.prodMk measurable_id))
  have hu (t : ℝ) : ‖v t‖=1 := FrozenUpper.feature_unit hn p _
  have hi : Integrable v (rotationProb T) := Integrable.of_bound hv.aestronglyMeasurable 1
    (ae_of_all _ fun t => (hu t).le)
  have hh := FrozenUpper.unit_variance hi (ae_of_all _ hu)
  rw [rotationProb_mean p hT.le ω] at hh
  change (∫ t, ‖v t-z‖^2 ∂rotationProb T) = 1 - ‖z‖^2 at hh
  unfold rotationProb Latest.timeLaw at hh
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hT.le,smul_eq_mul] at hh
  have he := congrArg (fun b : ℝ => T*b) hh
  change T*(T⁻¹ * ∫ t in Set.Icc (0:ℝ) T, ‖v t-z‖^2) = _ at he
  rw [← mul_assoc,mul_inv_cancel₀ hT.ne',one_mul] at he
  exact he

/-- If a finite interval carries little mean-square deviation, so does each block. -/
theorem window_generic {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {v : ℝ → E} (hv : Measurable v) (hu : ∀ t, ‖v t‖=1)
    (z : E) (M : ℕ) {δ : ℝ} (hδ : 0<δ) {e : ℝ}
    (he : (∫ t in Set.Icc (0:ℝ) ((M:ℝ)*δ), ‖v t-z‖^2) ≤ ((M:ℝ)*δ)*e)
    (j : ℕ) (hj : j<M) :
    ‖δ⁻¹ • (∫ t in Set.Icc ((j:ℝ)*δ) (((j:ℝ)+1)*δ), v t)-z‖ ≤ Real.sqrt ((M:ℝ)*e) := by
  let a := (j:ℝ)*δ
  let b := ((j:ℝ)+1)*δ
  let ν := uniformWindow a b
  have hab : b-a=δ := by dsimp [a,b]; ring
  haveI : IsProbabilityMeasure ν := uniformWindow_prob (a:=a) (b:=b) (by linarith)
  let g (t : ℝ) := ‖v t-z‖^2
  have hg : Measurable g := ((hv.sub_const _).norm).pow_const 2
  have hh (t : ℝ) : ‖g t‖≤(1+‖z‖)^2 := by
    rw [show ‖g t‖=g t by exact abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [hu] using norm_sub_le (v t) z) 2
  have hiv : Integrable v ν := Integrable.of_bound hv.aestronglyMeasurable 1
    (ae_of_all _ fun t => (hu t).le)
  have hig : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable _ (ae_of_all _ hh)
  have hcalc {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℝ → A) :
      (∫ t, f t ∂ν) = δ⁻¹ • ∫ t in Set.Icc a b, f t := by
    unfold ν uniformWindow
    rw [hab,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hδ.le]
  have hsub : Set.Icc a b ⊆ Set.Icc 0 ((M:ℝ)*δ) := by
    intro t ht
    have hj' : (j:ℝ)+1≤M := by exact_mod_cast hj
    exact ⟨(mul_nonneg (Nat.cast_nonneg _) hδ.le).trans ht.1,
      ht.2.trans (mul_le_mul_of_nonneg_right hj' hδ.le)⟩
  haveI : IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) ((M:ℝ)*δ))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have higT : IntegrableOn g (Set.Icc (0:ℝ) ((M:ℝ)*δ)) :=
    Integrable.of_bound hg.aestronglyMeasurable _ (ae_of_all _ hh)
  have hgb₀ : (∫ t in Set.Icc a b, g t) ≤ (∫ t in Set.Icc (0:ℝ) ((M:ℝ)*δ), g t) :=
    setIntegral_mono_set higT (ae_of_all _ (fun t => sq_nonneg ‖v t-z‖)) (ae_of_all _ hsub)
  have hgb : (∫ t in Set.Icc a b,g t) ≤ ((M:ℝ)*δ)*e := hgb₀.trans he
  have hgν : (∫ t, g t ∂ν) ≤ (M:ℝ)*e := by
    rw [hcalc g,smul_eq_mul,← div_eq_inv_mul,div_le_iff₀ hδ]
    exact hgb.trans_eq (by ring)
  have hresult := FrozenUpper.block_mean_control (z:=z) hiv hig hgν
  rw [hcalc v] at hresult
  exact hresult

#print axioms original_variance_action
#print axioms window_generic
end Paper3.OpenGlue
