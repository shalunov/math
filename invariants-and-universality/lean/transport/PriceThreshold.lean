module

public import Threshold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! Unbiased common threshold rounding for arbitrary finite marginal measures. -/

public section
open scoped ENNReal Classical
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.ThresholdRounding

namespace InvariantsUniversality.Transport.FiniteObservable

@[expose] noncomputable def thresholdLaw : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure thresholdLaw := by
  constructor
  simp [thresholdLaw, Real.volume_Ico]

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

/-- Continuous threshold averaging. One shared threshold carries all integer
pointwise inequalities; the rounding does not increase integrated cost.
The two orientations are the book's ceil-left/floor-right convention. -/
theorem exists_measurable_bounded_integer_cover_le {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (w : A → B → ℤ) (W : ℕ)
    (F : A → ℝ) (G : B → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFbd : ∀ x, 0 ≤ F x ∧ F x ≤ (W : ℝ)) (hGbd : ∀ y, 0 ≤ G y ∧ G y ≤ (W : ℝ))
    (hcover : ∀ x y, (w x y : ℝ) ≤ F x + G y) :
    ∃ t ∈ Ico (0 : ℝ) 1,
      Measurable (fun x => rightRound t (F x)) ∧ Measurable (fun y => leftRound t (G y)) ∧
      (∀ x, 0 ≤ rightRound t (F x) ∧ rightRound t (F x) ≤ (W : ℤ)) ∧
      (∀ y, 0 ≤ leftRound t (G y) ∧ leftRound t (G y) ≤ (W : ℤ)) ∧
      (∀ x y, w x y ≤ rightRound t (F x) + leftRound t (G y)) ∧
      (∫ x, (rightRound t (F x) : ℝ) ∂μ) + (∫ y, (leftRound t (G y) : ℝ) ∂ν) ≤
        (∫ x, F x ∂μ) + (∫ y, G y ∂ν) := by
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
  have hchoose : ∃ t ∈ Ico (0 : ℝ) 1, H t ≤ v := by
    by_contra! hneg
    have hpos : ∀ᵐ t ∂thresholdLaw, 0 < H t - v :=
      ae_threshold_inUnit.mono fun _ ht => sub_pos.mpr (hneg _ ht)
    have hnonneg : 0 ≤ᵐ[thresholdLaw] (fun t => H t - v) := hpos.mono fun _ ht => ht.le
    have hsupp : ∀ᵐ t ∂thresholdLaw, t ∈ Function.support (fun t => H t - v) :=
      hpos.mono fun _ ht => ne_of_gt ht
    have hprob : 0 < thresholdLaw (Function.support (fun t => H t - v)) := by
      by_contra h
      have hzero : thresholdLaw (Function.support (fun t => H t - v)) = 0 :=
        le_antisymm (not_lt.mp h) bot_le
      have hempty : ∀ᵐ _t ∂thresholdLaw, False :=
        hsupp.and (ae_iff.mpr hzero) |>.mono (fun _ ht => ht.1 ht.2)
      have hbadAll : thresholdLaw = 0 := by simpa using hempty
      have hbadUniv := congrArg (fun m : Measure ℝ => m univ) hbadAll
      simp at hbadUniv
    have hstrict := (integral_pos_iff_support_of_nonneg_ae hnonneg
      (hHi.sub (integrable_const v))).2 hprob
    rw [integral_sub hHi (integrable_const v), hmean, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul, sub_self] at hstrict
    exact (lt_irrefl _ hstrict)
  obtain ⟨t, ht, hcost⟩ := hchoose
  refine ⟨t, ht, roundCeil_measurable.comp (hF.sub_const _),
    roundFloor_measurable.comp (hG.add_const _), ?_, ?_, ?_, ?_⟩
  · intro x
    exact right_bounds t (F x) (W : ℤ) ht.1 ht.2 (hFbd x).1 (by simpa using (hFbd x).2)
  · intro y
    exact left_bounds t (G y) (W : ℤ) ht.1 ht.2 (hGbd y).1 (by simpa using (hGbd y).2)
  · intro x y
    rw [add_comm]
    exact round_cover t (G y) (F x) (w x y) (by simpa only [add_comm] using hcover x y)
  · simpa only [H, U, V, ite_eq_left ht, v] using hcost

end InvariantsUniversality.Transport.FiniteObservable

