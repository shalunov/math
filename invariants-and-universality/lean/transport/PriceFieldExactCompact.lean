module

public import PriceFieldValue
public import PriceFieldRealJoint
public import PriceFieldThresholdZero
import CompactAttainment
import Mathlib.Tactic.Positivity

/-! Exact jointly Borel integer prices for compact closed-level fields. -/

public section
open scoped ENNReal BigOperators Classical
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.ThresholdRounding

namespace InvariantsUniversality.Transport.FiniteObservable

variable {T A B R : Type*} [MeasurableSpace T] [MetricSpace A] [MetricSpace B]
  [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B] [Fintype R]

/-- With fixed compact metric endpoints, measurably varying probability
marginals, and upper-measurable closed-level data, select jointly Borel
integer prices attaining the exact value and covering every pair.
Primal attainment is per fiber; no common Borel primal selector is used
or returned. -/
theorem exists_borel_compact_exact_integer_prices
    (μ : T → Measure A) (ν : T → Measure B)
    (hμp : ∀ t, IsProbabilityMeasure (μ t)) (hνp : ∀ t, IsProbabilityMeasure (ν t))
    (hμ : ∀ U : Set A, MeasurableSet U → Measurable (fun t => (μ t).real U))
    (hν : ∀ U : Set B, MeasurableSet U → Measurable (fun t => (ν t).real U))
    (K : T → R → Set (A × B)) (hclosed : ∀ t j, IsClosed (K t j))
    (hK : ∀ j U, IsOpen U → MeasurableSet {t | K t j ⊆ U}) :
    ∃ (v : T → ℝ) (f : T × A → ℤ) (g : T × B → ℤ),
      Measurable v ∧ Measurable f ∧ Measurable g ∧
      (∀ t x, 0 ≤ f (t, x) ∧ f (t, x) ≤ (Fintype.card R : ℤ)) ∧
      (∀ t y, 0 ≤ g (t, y) ∧ g (t, y) ≤ (Fintype.card R : ℤ)) ∧
      (∀ t x y, (∑ j, if (x, y) ∈ K t j then (1 : ℤ) else 0) ≤ f (t,x) + g (t,y)) ∧
      (∀ t, (∫ x, (f (t,x) : ℝ) ∂μ t) + (∫ y, (g (t,y) : ℝ) ∂ν t) = v t) ∧
      ∀ t, ∃ γ : Measure (A × B), γ.map Prod.fst = μ t ∧ γ.map Prod.snd = ν t ∧
        (∑ j, γ.real (K t j)) = v t ∧
        ∀ σ : Measure (A × B), σ.map Prod.fst = μ t → σ.map Prod.snd = ν t →
          (∑ j, σ.real (K t j)) ≤ v t := by
  classical
  obtain ⟨v, hv, hprimal, happ⟩ :=
    exists_borel_compact_price_value_and_near_prices μ ν hμp hνp hμ hν K hclosed hK
  let W := Fintype.card R
  let w : T → A → B → ℝ := fun t x y => ∑ j, if (x, y) ∈ K t j then 1 else 0
  let wZ : T → A → B → ℤ := fun t x y => ∑ j, if (x, y) ∈ K t j then 1 else 0
  have hwcast (t : T) (x : A) (y : B) : ((wZ t x y : ℤ) : ℝ) = w t x y := by
    simp only [wZ, w, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]
  have hwb (t : T) (x : A) (y : B) : w t x y ≤ (W : ℝ) := by
    calc
      _ ≤ ∑ _j : R, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        by_cases h : (x, y) ∈ K t j <;> simp [h]
      _ = _ := by simp [W]
  have hμf (t : T) : IsFiniteMeasure (μ t) := by
    have := hμp t
    infer_instance
  have hνf (t : T) : IsFiniteMeasure (ν t) := by
    have := hνp t
    infer_instance
  have hcoe := measurable_of_countable (fun z : ℤ => (z : ℝ))
  have hreal (n : ℕ) : ∃ (f : T × A → ℝ) (g : T × B → ℝ), Measurable f ∧ Measurable g ∧
      (∀ z, 0 ≤ f z ∧ f z ≤ (W : ℝ)) ∧ (∀ z, 0 ≤ g z ∧ g z ≤ (W : ℝ)) ∧
      (∀ t x y, w t x y ≤ f (t,x) + g (t,y)) ∧
      ∀ t, (∫ x, f (t,x) ∂μ t) + (∫ y, g (t,y) ∂ν t) ≤ v t + 1 / (n+1) := by
    obtain ⟨f, g, hf, hg, hfbd, hgbd, hcover, hcost⟩ := happ (1 / (n + 1)) (by positivity)
    refine ⟨fun z => (f z : ℝ), fun z => (g z : ℝ), hcoe.comp hf, hcoe.comp hg, ?_, ?_, ?_, hcost⟩
    · rintro ⟨t, x⟩
      have h : 0 ≤ f (t,x) ∧ f (t,x) ≤ (W : ℤ) := hfbd t x
      change 0 ≤ (f (t,x) : ℝ) ∧ (f (t,x) : ℝ) ≤ (W : ℝ)
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · rintro ⟨t, y⟩
      have h : 0 ≤ g (t,y) ∧ g (t,y) ≤ (W : ℤ) := hgbd t y
      change 0 ≤ (g (t,y) : ℝ) ∧ (g (t,y) : ℝ) ≤ (W : ℝ)
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · intro t x y
      change w t x y ≤ (f (t,x) : ℝ) + (g (t,y) : ℝ)
      have hcast := Int.cast_le (R := ℝ).mpr (show wZ t x y ≤ f (t,x) + g (t,y) from hcover t x y)
      simpa only [Int.cast_add, hwcast] using hcast
  obtain ⟨F, G, hF, hG, hFbd, hGbd, hcov, hcost⟩ :=
    exists_jointly_measurable_exact_real_prices μ ν hμf hνf hμ hν
      (fun _ => w) w W (Nat.cast_nonneg _) (fun _ _ _ => monotone_const)
      hwb (fun _ _ _ => Eventually.of_forall fun _ => le_rfl) v hreal
  let f : T × A → ℤ := fun z => rightRound 0 (F z)
  let g : T × B → ℤ := fun z => leftRound 0 (G z)
  have hround (s : ℝ) (t : T) (x : A) (y : B) :
      wZ t x y ≤ rightRound s (F (t,x)) + leftRound s (G (t,y)) := by
    rw [add_comm]
    apply round_cover
    rw [hwcast, add_comm]
    exact hcov t x y
  have hf0 (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) (z : T × A) :
      0 ≤ rightRound s (F z) ∧ rightRound s (F z) ≤ (W : ℤ) :=
    right_bounds _ _ _ hs.1 hs.2 (hFbd z).1 (by simpa using (hFbd z).2)
  have hg0 (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) (z : T × B) :
      0 ≤ leftRound s (G z) ∧ leftRound s (G z) ≤ (W : ℤ) :=
    left_bounds _ _ _ hs.1 hs.2 (hGbd z).1 (by simpa using (hGbd z).2)
  refine ⟨v, f, g, hv, measurable_fixed_rightRound hF 0, measurable_fixed_leftRound hG 0,
    (fun t x => hf0 0 ⟨le_rfl, zero_lt_one⟩ (t,x)),
    (fun t y => hg0 0 ⟨le_rfl, zero_lt_one⟩ (t,y)), hround 0, ?_, hprimal⟩
  intro t
  have := hμp t
  have := hνp t
  obtain ⟨γ, hx, hy, hγv, _⟩ := hprimal t
  have : IsFiniteMeasure γ := isFiniteMeasure_of_map_fst hx
  have hFI : Integrable (fun x => F (t,x)) (μ t) := by
    refine Integrable.of_bound (hF.comp measurable_prodMk_left).aestronglyMeasurable W
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hFbd (t,x)).1]
    exact (hFbd (t,x)).2
  have hGI : Integrable (fun y => G (t,y)) (ν t) := by
    refine Integrable.of_bound (hG.comp measurable_prodMk_left).aestronglyMeasurable W
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hGbd (t,y)).1]
    exact (hGbd (t,y)).2
  have heq : (∫ x, F (t,x) ∂μ t) + (∫ y, G (t,y) ∂ν t) = v t := by
    refine le_antisymm (hcost t) (hγv.symm.trans_le ?_)
    exact closedLevel_weak_dual (μ t) (ν t) γ hx hy (K t)
      (fun j => (hclosed t j).measurableSet) hFI hGI (hcov t)
  have hlow (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      v t ≤ thresholdPriceCost (μ t) (ν t) (fun x => F (t,x)) (fun y => G (t,y)) s := by
    have hFI' : Integrable (fun x => (rightRound s (F (t,x)) : ℝ)) (μ t) := by
      refine Integrable.of_bound (hcoe.comp
        (measurable_fixed_rightRound (hF.comp measurable_prodMk_left) s)).aestronglyMeasurable W
        (Eventually.of_forall fun x => ?_)
      have h : 0 ≤ (rightRound s (F (t,x)) : ℝ) := by exact_mod_cast (hf0 s hs (t,x)).1
      rw [Real.norm_eq_abs, abs_of_nonneg h]
      exact_mod_cast (hf0 s hs (t,x)).2
    have hGI' : Integrable (fun y => (leftRound s (G (t,y)) : ℝ)) (ν t) := by
      refine Integrable.of_bound (hcoe.comp
        (measurable_fixed_leftRound (hG.comp measurable_prodMk_left) s)).aestronglyMeasurable W
        (Eventually.of_forall fun y => ?_)
      have h : 0 ≤ (leftRound s (G (t,y)) : ℝ) := by exact_mod_cast (hg0 s hs (t,y)).1
      rw [Real.norm_eq_abs, abs_of_nonneg h]
      exact_mod_cast (hg0 s hs (t,y)).2
    refine hγv.symm.trans_le (closedLevel_weak_dual (μ t) (ν t) γ hx hy (K t)
      (fun j => (hclosed t j).measurableSet) hFI' hGI' ?_)
    intro x y
    change w t x y ≤ (rightRound s (F (t,x)) : ℝ) + (leftRound s (G (t,y)) : ℝ)
    have hcast := Int.cast_le (R := ℝ).mpr (hround s t x y)
    simpa only [Int.cast_add, hwcast] using hcast
  exact threshold_zero_cost_of_exact_price (μ t) (ν t) W
    (fun x => F (t,x)) (fun y => G (t,y)) (hF.comp measurable_prodMk_left)
    (hG.comp measurable_prodMk_left) (fun x => hFbd (t,x)) (fun y => hGbd (t,y)) (v t) heq hlow

end InvariantsUniversality.Transport.FiniteObservable

