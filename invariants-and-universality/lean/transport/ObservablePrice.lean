module

public import CompactGridBracket
public import SupportedWeighted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Exact measurable marginal prices for a band cut out by finite observable pairs.
The ambient measures and spaces are not restricted to finite supports. -/

public section
open scoped ENNReal BigOperators Classical
open Set MeasureTheory
open InvariantsUniversality.Transport.ThresholdRounding
open InvariantsUniversality.Transport.FiniteWeighted

namespace InvariantsUniversality.Transport.FiniteObservable

variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype I] [Fintype J] [MeasurableSpace I] [MeasurableSpace J]
  [MeasurableSingletonClass I] [MeasurableSingletonClass J]

@[expose] def obsSupport (a : X → I) (b : Y → J) (E : I → J → Prop) : Set (X × Y) :=
  {z | E (a z.1) (b z.2)}

@[expose] def IsAmbientSubplan (μ : Measure X) (ν : Measure Y)
    (S : Set (X × Y)) (γ : Measure (X × Y)) : Prop :=
  γ.map Prod.fst ≤ μ ∧ γ.map Prod.snd ≤ ν ∧ γ Sᶜ = 0

private theorem isFinite_of_left_budget {γ : Measure (X × Y)} {μ : Measure X}
    [IsFiniteMeasure μ] (h : γ.map Prod.fst ≤ μ) : IsFiniteMeasure γ := by
  constructor
  have hle := Measure.le_iff'.mp h Set.univ
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hle
  exact hle.trans_lt (measure_lt_top μ _)

private theorem mapFinite {T : Type*} [MeasurableSpace T] {Z : Type*} [MeasurableSpace Z]
    {a : T → Z} (ha : Measurable a) (μ : Measure T) [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.map a) := by
  constructor
  rw [Measure.map_apply ha MeasurableSet.univ, preimage_univ]
  exact measure_lt_top μ _

omit [Fintype I] [Fintype J] [MeasurableSingletonClass I] [MeasurableSingletonClass J] in
theorem measurableSet_obsSupport {a : X → I} {b : Y → J} (ha : Measurable a) (hb : Measurable b)
    (E : I → J → Prop) [MeasurableSingletonClass (I × J)] [Countable (I × J)] :
    MeasurableSet (obsSupport a b E) := by
  change MeasurableSet ((pairObs a b) ⁻¹' {z : I × J | E z.1 z.2})
  exact measurable_pairObs ha hb (Set.to_countable _).measurableSet

theorem integral_obsReward {a : X → I} {b : Y → J} (ha : Measurable a) (hb : Measurable b)
    (γ : Measure (X × Y)) [IsFiniteMeasure γ] (w : I → J → ℤ) :
    (∫ z, (w (a z.1) (b z.2) : ℝ) ∂γ) =
      score w (fun z => γ.real (fiber a z.1 ×ˢ fiber b z.2)) := by
  have h := integral_finite_fiber (measurable_pairObs ha hb) γ
    (fun z : I × J => (w z.1 z.2 : ℝ))
  rw [Fintype.sum_prod_type] at h
  simpa only [fiber_pairObs, score, pairObs] using h

/-- Ambient weak duality against any integrable nonnegative pair of prices,
not merely prices factoring through the observations. -/
theorem observable_price_weak_dual {a : X → I} {b : Y → J}
    (ha : Measurable a) (hb : Measurable b) {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure Y} {γ : Measure (X × Y)} {E : I → J → Prop} (w : I → J → ℤ)
    (hγ : IsAmbientSubplan μ ν (obsSupport a b E) γ) {F : X → ℝ} {G : Y → ℝ}
    (hF : Integrable F μ) (hG : Integrable G ν) (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ y, 0 ≤ G y)
    (hcover : ∀ x y, E (a x) (b y) → (w (a x) (b y) : ℝ) ≤ F x + G y) :
    (∫ z, (w (a z.1) (b z.2) : ℝ) ∂γ) ≤ (∫ x, F x ∂μ) + (∫ y, G y ∂ν) := by
  have : IsFiniteMeasure γ := isFinite_of_left_budget hγ.1
  let c : I × J → ℝ := fun z => (w z.1 z.2 : ℝ)
  have : IsFiniteMeasure (γ.map (pairObs a b)) := mapFinite (measurable_pairObs ha hb) γ
  obtain ⟨C, hC⟩ := (Set.finite_range (fun z => ‖c z‖)).bddAbove
  have hc : Integrable c (γ.map (pairObs a b)) :=
    Integrable.of_bound (measurable_of_countable c).aestronglyMeasurable C
      (ae_of_all _ fun z => hC (mem_range_self z))
  have hF' := hF.mono_measure hγ.1
  have hG' := hG.mono_measure hγ.2.1
  have hAE : ∀ᵐ z ∂γ, z ∈ obsSupport a b E := ae_iff.mpr hγ.2.2
  calc
    _ ≤ ∫ z, F z.1 + G z.2 ∂γ := by
      apply integral_mono_ae (hc.comp_measurable (measurable_pairObs ha hb))
        ((hF'.comp_measurable measurable_fst).add (hG'.comp_measurable measurable_snd))
      filter_upwards [hAE] with z hz
      exact hcover z.1 z.2 hz
    _ = (∫ x, F x ∂γ.map Prod.fst) + (∫ y, G y ∂γ.map Prod.snd) := by
      exact (integral_add (hF'.comp_measurable measurable_fst)
        (hG'.comp_measurable measurable_snd)).trans (congrArg₂ (fun a b : ℝ => a + b)
          (integral_map measurable_fst.aemeasurable hF'.aestronglyMeasurable).symm
          (integral_map measurable_snd.aemeasurable hG'.aestronglyMeasurable).symm)
    _ ≤ _ := add_le_add
      (integral_mono_measure hγ.1 (ae_of_all _ hF0) hF)
      (integral_mono_measure hγ.2.1 (ae_of_all _ hG0) hG)

/-- Exact measurable prices on pairs of finite observations, with arbitrary finite
measure budgets on the original spaces. Scores and allowed support factor through
the observations; the ambient admissible measures themselves are unrestricted. -/
theorem measurable_price_of_finite_observations {a : X → I} {b : Y → J}
    (ha : Measurable a) (hb : Measurable b) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] (E : I → J → Prop) (w : I → J → ℤ) (W : ℕ)
    (hw : ∀ i j, E i j → 0 ≤ w i j ∧ w i j ≤ (W : ℤ)) :
    ∃ (γ : Measure (X × Y)) (f : I → ℤ) (g : J → ℤ),
      IsAmbientSubplan μ ν (obsSupport a b E) γ ∧
      Measurable (fun x => f (a x)) ∧ Measurable (fun y => g (b y)) ∧
      (∀ i, 0 ≤ f i ∧ f i ≤ (W : ℤ)) ∧ (∀ j, 0 ≤ g j ∧ g j ≤ (W : ℤ)) ∧
      (∀ i j, E i j → w i j ≤ f i + g j) ∧
      ((∫ x, (f (a x) : ℝ) ∂μ) + (∫ y, (g (b y) : ℝ) ∂ν) =
        ∫ z, (w (a z.1) (b z.2) : ℝ) ∂γ) ∧
      (∀ σ : Measure (X × Y), IsAmbientSubplan μ ν (obsSupport a b E) σ →
        (∫ z, (w (a z.1) (b z.2) : ℝ) ∂σ) ≤ ∫ z, (w (a z.1) (b z.2) : ℝ) ∂γ) ∧
      (∀ (F : X → ℝ) (G : Y → ℝ), Integrable F μ → Integrable G ν →
        (∀ x, 0 ≤ F x) → (∀ y, 0 ≤ G y) →
        (∀ x y, E (a x) (b y) → (w (a x) (b y) : ℝ) ≤ F x + G y) →
        (∫ x, (f (a x) : ℝ) ∂μ) + (∫ y, (g (b y) : ℝ) ∂ν) ≤
          (∫ x, F x ∂μ) + (∫ y, G y ∂ν)) := by
  classical
  let α : I → ℝ := fun i => μ.real (fiber a i)
  let β : J → ℝ := fun j => ν.real (fiber b j)
  obtain ⟨p, f, g, hp, hMax, hf, hg, hCover, hcost⟩ :=
    exists_weighted_supported_optimum α β E w W (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_nonneg) hw
  obtain ⟨γ, hγx, hγy, hcell⟩ :=
    finiteLift_real_subplan ha hb μ ν (fun i j => p (i, j)) hp.nonneg hp.row_le hp.col_le
  have : IsFiniteMeasure γ := isFinite_of_left_budget hγx
  have hγS : γ (obsSupport a b E)ᶜ = 0 := by
    change γ ((pairObs a b) ⁻¹' {z : I × J | ¬ E z.1 z.2}) = 0
    rw [measure_finite_pred γ (measurable_pairObs ha hb)]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h : E z.1 z.2
    · simp [h]
    · rcases z with ⟨i, j⟩
      rw [ite_eq_left h, fiber_pairObs, ← ENNReal.ofReal_toReal (measure_ne_top γ _)]
      change ENNReal.ofReal (γ.real (fiber a i ×ˢ fiber b j)) = 0
      rw [hcell, hp.off i j h, ENNReal.ofReal_zero]
  have hγPay : (∫ z, (w (a z.1) (b z.2) : ℝ) ∂γ) = score w p := by
    rw [integral_obsReward ha hb]
    apply congrArg (score w)
    funext z
    exact hcell z.1 z.2
  refine ⟨γ, f, g, ⟨hγx, hγy, hγS⟩, (measurable_of_countable f).comp ha,
    (measurable_of_countable g).comp hb, hf, hg, hCover, ?_, ?_, ?_⟩
  · rw [integral_finite_fiber ha μ (fun i => (f i : ℝ)),
      integral_finite_fiber hb ν (fun j => (g j : ℝ)), hγPay]
    exact hcost
  · intro σ hσ
    have : IsFiniteMeasure σ := isFinite_of_left_budget hσ.1
    have : IsFiniteMeasure (σ.map Prod.fst) := mapFinite measurable_fst σ
    obtain ⟨hR, hC⟩ := finiteProjection_real ha hb (μ := σ.map Prod.fst)
      (ν := σ.map Prod.snd) (γ := σ) rfl rfl
    let q : I × J → ℝ := fun z => σ.real (fiber a z.1 ×ˢ fiber b z.2)
    have hq : FiniteHall.IsSubplan α β E (fun i j => q (i, j)) := by
      refine ⟨fun _ _ => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
      · intro i j hij
        have hsub : fiber a i ×ˢ fiber b j ⊆ (obsSupport a b E)ᶜ := by
          rintro z ⟨hx, hy⟩ hz
          have hi : a z.1 = i := hx
          have hj : b z.2 = j := hy
          change E (a z.1) (b z.2) at hz
          rw [hi, hj] at hz
          exact hij hz
        have hzero := le_antisymm ((measure_mono (μ := σ) hsub).trans_eq hσ.2.2) bot_le
        change (σ (fiber a i ×ˢ fiber b j)).toReal = 0
        rw [hzero, ENNReal.toReal_zero]
      · intro i
        exact (hR i).trans_le (ENNReal.toReal_mono (measure_ne_top μ _)
          (Measure.le_iff'.mp hσ.1 _))
      · intro j
        exact (hC j).trans_le (ENNReal.toReal_mono (measure_ne_top ν _)
          (Measure.le_iff'.mp hσ.2.1 _))
    rw [integral_obsReward ha hb, hγPay]
    exact hMax q hq

  · intro F G hF hG hF0 hG0 hFG
    rw [integral_finite_fiber ha μ (fun i => (f i : ℝ)),
      integral_finite_fiber hb ν (fun j => (g j : ℝ))]
    have h := observable_price_weak_dual ha hb w ⟨hγx, hγy, hγS⟩ hF hG hF0 hG0 hFG
    rw [hγPay] at h
    exact hcost.trans_le h

#print axioms integral_obsReward
#print axioms observable_price_weak_dual
#print axioms measurable_price_of_finite_observations

end InvariantsUniversality.Transport.FiniteObservable
