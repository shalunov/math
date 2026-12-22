module

public import PriceThreshold
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! The common threshold can be fixed at zero at an exact minimizing price.
This uses the same scalar calibration and Fubini proof as PriceThreshold. -/

public section
open scoped ENNReal Classical Topology
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.ThresholdRounding

namespace InvariantsUniversality.Transport.FiniteObservable

private theorem ae_threshold_inUnit : ∀ᵐ t ∂thresholdLaw, t ∈ Ico (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

private theorem roundFloor_measurable : Measurable (Int.floor : ℝ → ℤ) :=
  measurable_to_countable fun k => by
    simpa only [Int.preimage_floor_singleton] using measurableSet_Ico

private theorem roundCeil_measurable : Measurable (Int.ceil : ℝ → ℤ) :=
  measurable_to_countable fun k => by
    simpa only [Int.preimage_ceil_singleton] using measurableSet_Ioc

private theorem integral_threshold_cut (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ t, (Iio q).indicator (fun _ => (1 : ℝ)) t ∂thresholdLaw) = q := by
  change (∫ t, (Iio q).indicator (1 : ℝ → ℝ) t ∂thresholdLaw) = q
  rw [integral_indicator_one measurableSet_Iio, measureReal_def, thresholdLaw,
    Measure.restrict_apply measurableSet_Iio]
  have h : Iio q ∩ Ico (0 : ℝ) 1 = Ico 0 q := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le hq1⟩⟩
  rw [h, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hq0]

private theorem integral_threshold_leftRound (r : ℝ) :
    (∫ t, (leftRound t r : ℝ) ∂thresholdLaw) = r := by
  calc
    _ = ∫ t, ((⌊r⌋ : ℝ) + 1) - (Iio (1 - Int.fract r)).indicator (fun _ => (1 : ℝ)) t
        ∂thresholdLaw := by
      apply integral_congr_ae
      filter_upwards [ae_threshold_inUnit] with t ht
      rw [left_as_step _ _ ht.1 ht.2]
      rfl
    _ = r := by
      rw [integral_sub (integrable_const _) ((integrable_const 1).indicator measurableSet_Iio),
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
        integral_threshold_cut _ (sub_nonneg.mpr (Int.fract_lt_one r).le)
          (sub_le_self _ (Int.fract_nonneg r)), ← Int.self_sub_floor]
      ring

private theorem integral_threshold_rightRound (r : ℝ) :
    (∫ t, (rightRound t r : ℝ) ∂thresholdLaw) = r := by
  calc
    _ = ∫ t, (⌊r⌋ : ℝ) + (Iio (Int.fract r)).indicator (fun _ => (1 : ℝ)) t
        ∂thresholdLaw := by
      apply integral_congr_ae
      filter_upwards [ae_threshold_inUnit] with t ht
      rw [right_as_step _ _ ht.1 ht.2]
      rfl
    _ = r := by
      rw [integral_add (integrable_const _) ((integrable_const 1).indicator measurableSet_Iio),
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
        integral_threshold_cut _ (Int.fract_nonneg r) (Int.fract_lt_one r).le,
        ← Int.self_sub_floor]
      ring



theorem measurable_fixed_rightRound {X : Type*} [MeasurableSpace X] {F : X → ℝ}
    (hF : Measurable F) (t : ℝ) : Measurable (fun x => rightRound t (F x)) :=
  roundCeil_measurable.comp (hF.sub_const _)

theorem measurable_fixed_leftRound {X : Type*} [MeasurableSpace X] {F : X → ℝ}
    (hF : Measurable F) (t : ℝ) : Measurable (fun x => leftRound t (F x)) :=
  roundFloor_measurable.comp (hF.add_const _)

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

@[expose] noncomputable def thresholdPriceCost (μ : Measure A) (ν : Measure B)
    (F : A → ℝ) (G : B → ℝ) (t : ℝ) : ℝ :=
  (∫ x, (rightRound t (F x) : ℝ) ∂μ) + (∫ y, (leftRound t (G y) : ℝ) ∂ν)

/-- Fubini form of the already checked common-threshold calibration. -/
theorem thresholdPriceCost_integrable_mean (μ : Measure A) (ν : Measure B)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (W : ℕ)
    (F : A → ℝ) (G : B → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFbd : ∀ x, 0 ≤ F x ∧ F x ≤ (W : ℝ)) (hGbd : ∀ y, 0 ≤ G y ∧ G y ≤ (W : ℝ)) :
    Integrable (thresholdPriceCost μ ν F G) thresholdLaw ∧
      (∫ t, thresholdPriceCost μ ν F G t ∂thresholdLaw) = (∫ x, F x ∂μ) + (∫ y, G y ∂ν) := by
  let U : ℝ → A → ℝ := fun t x =>
    if t ∈ Ico (0 : ℝ) 1 then (rightRound t (F x) : ℝ) else 0
  let V : ℝ → B → ℝ := fun t y =>
    if t ∈ Ico (0 : ℝ) 1 then (leftRound t (G y) : ℝ) else 0
  have hcoe := measurable_of_countable (fun n : ℤ => (n : ℝ))
  have hUm : Measurable (Function.uncurry U) := by
    apply Measurable.ite (measurable_fst measurableSet_Ico) _ measurable_const
    exact hcoe.comp (roundCeil_measurable.comp ((hF.comp measurable_snd).sub measurable_fst))
  have hVm : Measurable (Function.uncurry V) := by
    apply Measurable.ite (measurable_fst measurableSet_Ico) _ measurable_const
    exact hcoe.comp (roundFloor_measurable.comp ((hG.comp measurable_snd).add measurable_fst))
  have hbU (t : ℝ) (x : A) : ‖U t x‖ ≤ (W : ℝ) := by
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · have h := right_bounds t (F x) (W : ℤ) ht.1 ht.2 (hFbd x).1 (by simpa using (hFbd x).2)
      have h₀ : 0 ≤ (rightRound t (F x) : ℝ) := by exact_mod_cast h.1
      simp only [U, ht, ite_true, Real.norm_eq_abs, abs_of_nonneg h₀]
      exact_mod_cast h.2
    · simp only [U, ite_eq_right ht, norm_zero, Nat.cast_nonneg]
  have hbV (t : ℝ) (y : B) : ‖V t y‖ ≤ (W : ℝ) := by
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · have h := left_bounds t (G y) (W : ℤ) ht.1 ht.2 (hGbd y).1 (by simpa using (hGbd y).2)
      have h₀ : 0 ≤ (leftRound t (G y) : ℝ) := by exact_mod_cast h.1
      simp only [V, ht, ite_true, Real.norm_eq_abs, abs_of_nonneg h₀]
      exact_mod_cast h.2
    · simp only [V, ite_eq_right ht, norm_zero, Nat.cast_nonneg]
  have hUi : Integrable (Function.uncurry U) (thresholdLaw.prod μ) :=
    Integrable.of_bound hUm.aestronglyMeasurable W (ae_of_all _ fun z => hbU z.1 z.2)
  have hVi : Integrable (Function.uncurry V) (thresholdLaw.prod ν) :=
    Integrable.of_bound hVm.aestronglyMeasurable W (ae_of_all _ fun z => hbV z.1 z.2)
  let H : ℝ → ℝ := fun t => (∫ x, U t x ∂μ) + (∫ y, V t y ∂ν)
  let v : ℝ := (∫ x, F x ∂μ) + (∫ y, G y ∂ν)
  have hHi : Integrable H thresholdLaw := hUi.integral_prod_left.add hVi.integral_prod_left
  have meanU (x : A) : (∫ t, U t x ∂thresholdLaw) = F x := by
    rw [← integral_threshold_rightRound (F x)]
    apply integral_congr_ae
    filter_upwards [ae_threshold_inUnit] with t ht
    simp only [U, ite_eq_left ht]
  have meanV (y : B) : (∫ t, V t y ∂thresholdLaw) = G y := by
    rw [← integral_threshold_leftRound (G y)]
    apply integral_congr_ae
    filter_upwards [ae_threshold_inUnit] with t ht
    simp only [V, ite_eq_left ht]
  have hmean : (∫ t, H t ∂thresholdLaw) = v := by
    change (∫ t, (∫ x, U t x ∂μ) + (∫ y, V t y ∂ν) ∂thresholdLaw) = _
    have hUi' : Integrable (fun t => ∫ x, U t x ∂μ) thresholdLaw := hUi.integral_prod_left
    have hVi' : Integrable (fun t => ∫ y, V t y ∂ν) thresholdLaw := hVi.integral_prod_left
    rw [integral_add hUi' hVi', integral_integral_swap hUi, integral_integral_swap hVi]
    simp only [meanU, meanV, v]

  have hEq : H =ᵐ[thresholdLaw] thresholdPriceCost μ ν F G := by
    filter_upwards [ae_threshold_inUnit] with t ht
    simp only [H, U, V, ite_eq_left ht, thresholdPriceCost]
  exact ⟨hHi.congr hEq, (integral_congr_ae hEq).symm.trans hmean⟩

private theorem small_rightRound_eq_zero (s : ℕ → ℝ) (hs : ∀ n, s n ∈ Ico (0 : ℝ) 1)
    (hsl : Tendsto s atTop (𝓝 0)) (r : ℝ) :
    ∀ᶠ n in atTop, (rightRound (s n) r : ℝ) = (rightRound 0 r : ℝ) := by
  by_cases h : Int.fract r = 0
  · refine Eventually.of_forall fun n => ?_
    rw [right_as_step _ _ (hs n).1 (hs n).2, right_as_step _ _ le_rfl zero_lt_one, h]
    simp only [not_lt.mpr (hs n).1, lt_irrefl, ite_false]
  · have hpos := lt_of_le_of_ne (Int.fract_nonneg r) (Ne.symm h)
    filter_upwards [hsl.eventually_lt_const hpos] with n hn
    rw [right_as_step _ _ (hs n).1 (hs n).2, right_as_step _ _ le_rfl zero_lt_one]
    simp only [ite_eq_left hn, ite_eq_left hpos]

private theorem small_leftRound_eq_zero (s : ℕ → ℝ) (hs : ∀ n, s n ∈ Ico (0 : ℝ) 1)
    (hsl : Tendsto s atTop (𝓝 0)) (r : ℝ) :
    ∀ᶠ n in atTop, (leftRound (s n) r : ℝ) = (leftRound 0 r : ℝ) := by
  have hpos := sub_pos.mpr (Int.fract_lt_one r)
  filter_upwards [hsl.eventually_lt_const hpos] with n hn
  rw [left_as_step _ _ (hs n).1 (hs n).2, left_as_step _ _ le_rfl zero_lt_one]
  simp only [ite_eq_left hn, ite_eq_left hpos]

/-- If a real price realizes the value and every common rounding costs at
least that value, the zero threshold realizes it as well. Thus a Borel
parameter field can round at zero without selecting a threshold. -/
theorem threshold_zero_cost_of_exact_price (μ : Measure A) (ν : Measure B)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (W : ℕ)
    (F : A → ℝ) (G : B → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFbd : ∀ x, 0 ≤ F x ∧ F x ≤ (W : ℝ)) (hGbd : ∀ y, 0 ≤ G y ∧ G y ≤ (W : ℝ))
    (v : ℝ) (hv : (∫ x, F x ∂μ) + (∫ y, G y ∂ν) = v)
    (hlower : ∀ t ∈ Ico (0 : ℝ) 1, v ≤ thresholdPriceCost μ ν F G t) :
    thresholdPriceCost μ ν F G 0 = v := by
  classical
  let H := thresholdPriceCost μ ν F G
  obtain ⟨hHi, hmean⟩ := thresholdPriceCost_integrable_mean μ ν W F G hF hG hFbd hGbd
  have hn : 0 ≤ᵐ[thresholdLaw] (fun t => H t - v) :=
    ae_threshold_inUnit.mono fun _ ht => sub_nonneg.mpr (hlower _ ht)
  have hzero : (∫ t, H t - v ∂thresholdLaw) = 0 := by
    rw [integral_sub hHi (integrable_const v), hmean, hv, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  have hEq : ∀ᵐ t ∂thresholdLaw, H t = v :=
    ((integral_eq_zero_iff_of_nonneg_ae hn (hHi.sub (integrable_const v))).mp hzero).mono
      (fun _ h => sub_eq_zero.mp h)
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hd1 (n : ℕ) : d n < 1 := by
    dsimp [d]
    apply (div_lt_one (by positivity)).mpr
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hs (n : ℕ) : ∃ t ∈ Ioo 0 (d n), H t = v := by
    by_contra! hbad
    have hae : ∀ᵐ t ∂thresholdLaw, t ∉ Ioo 0 (d n) :=
      hEq.mono fun t ht hin => hbad t hin ht
    have hnull : thresholdLaw (Ioo 0 (d n)) = 0 := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hae
    have hsub : Ioo (0 : ℝ) (d n) ⊆ Ico 0 1 :=
      fun _ ht => ⟨ht.1.le, ht.2.trans (hd1 n)⟩
    rw [thresholdLaw, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub,
      Real.volume_Ioo, sub_zero] at hnull
    exact (not_le_of_gt (hd n)) (ENNReal.ofReal_eq_zero.mp hnull)
  choose s hs hopt using hs
  have hs' (n : ℕ) : s n ∈ Ico (0 : ℝ) 1 := ⟨(hs n).1.le, (hs n).2.trans (hd1 n)⟩
  have hbound (n : ℕ) : s n ≤ 1 / ((n : ℝ) + 1) :=
    (hs n).2.le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hsl : Tendsto s atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hs n).1.le) hbound
  have hcoe := measurable_of_countable (fun z : ℤ => (z : ℝ))
  have hFr : Tendsto (fun n => ∫ x, (rightRound (s n) (F x) : ℝ) ∂μ) atTop
      (𝓝 (∫ x, (rightRound 0 (F x) : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (W : ℝ))
      (fun n => (hcoe.comp (measurable_fixed_rightRound hF (s n))).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) ?_
    · have h := right_bounds _ _ (W : ℤ) (hs' n).1 (hs' n).2 (hFbd x).1 (by simpa using (hFbd x).2)
      have h0 : 0 ≤ (rightRound (s n) (F x) : ℝ) := by exact_mod_cast h.1
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact_mod_cast h.2
    · exact Eventually.of_forall fun x =>
        tendsto_const_nhds.congr' ((small_rightRound_eq_zero s hs' hsl (F x)).mono fun _ hn => hn.symm)
  have hGl : Tendsto (fun n => ∫ y, (leftRound (s n) (G y) : ℝ) ∂ν) atTop
      (𝓝 (∫ y, (leftRound 0 (G y) : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (W : ℝ))
      (fun n => (hcoe.comp (measurable_fixed_leftRound hG (s n))).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun y => ?_) ?_
    · have h := left_bounds _ _ (W : ℤ) (hs' n).1 (hs' n).2 (hGbd y).1 (by simpa using (hGbd y).2)
      have h0 : 0 ≤ (leftRound (s n) (G y) : ℝ) := by exact_mod_cast h.1
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact_mod_cast h.2
    · exact Eventually.of_forall fun y =>
        tendsto_const_nhds.congr' ((small_leftRound_eq_zero s hs' hsl (G y)).mono fun _ hn => hn.symm)
  have hH := hFr.add hGl
  change Tendsto (fun n => H (s n)) atTop (𝓝 (H 0)) at hH
  simp_rw [hopt] at hH
  exact tendsto_nhds_unique hH tendsto_const_nhds

end InvariantsUniversality.Transport.FiniteObservable

