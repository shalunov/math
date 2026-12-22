module

public import CompactAttainment
public import PriceRealLimit
public import PriceThreshold
import Mathlib.Tactic.Positivity

/-! Attaining bounded Borel integer prices, not only their infimum. -/

public section
open scoped ENNReal BigOperators Classical
open Filter Set MeasureTheory
open InvariantsUniversality.Transport.ThresholdRounding

namespace InvariantsUniversality.Transport.FiniteObservable

/-- For fixed finite marginal budgets, if pointwise bounded measurable integer
covers approach a cost from above, a pointwise cover realizes cost at most
that value. No topology, support regularity, or measurability of the score
is needed for this closure step. -/
theorem exists_integer_price_at_limit {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : A → B → ℤ) (W : ℕ) (v : ℝ)
    (hw : ∀ x y, w x y ≤ (W : ℤ))
    (happ : ∀ ε > (0 : ℝ), ∃ (f : A → ℤ) (g : B → ℤ), Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (W : ℤ)) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ (W : ℤ)) ∧
      (∀ x y, w x y ≤ f x + g y) ∧
      (∫ x, (f x : ℝ) ∂μ) + (∫ y, (g y : ℝ) ∂ν) ≤ v + ε) :
    ∃ (f : A → ℤ) (g : B → ℤ), Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (W : ℤ)) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ (W : ℤ)) ∧
      (∀ x y, w x y ≤ f x + g y) ∧
      (∫ x, (f x : ℝ) ∂μ) + (∫ y, (g y : ℝ) ∂ν) ≤ v := by
  have happ' (n : ℕ) : ∃ (f : A → ℝ) (g : B → ℝ), Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (W : ℝ)) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ (W : ℝ)) ∧
      (∀ x y, (w x y : ℝ) ≤ f x + g y) ∧ (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ≤ v + 1 / (n + 1) := by
    obtain ⟨f, g, hf, hg, hfbd, hgbd, hcov, hcost⟩ := happ (1 / (n + 1)) (by positivity)
    have hcoe := measurable_of_countable (fun z : ℤ => (z : ℝ))
    refine ⟨fun x => (f x : ℝ), fun y => (g y : ℝ), hcoe.comp hf, hcoe.comp hg, ?_, ?_, ?_, hcost⟩
    · intro x
      constructor
      · change (0 : ℝ) ≤ (f x : ℝ)
        exact_mod_cast (hfbd x).1
      · change (f x : ℝ) ≤ (W : ℝ)
        exact_mod_cast (hfbd x).2
    · intro y
      constructor
      · change (0 : ℝ) ≤ (g y : ℝ)
        exact_mod_cast (hgbd y).1
      · change (g y : ℝ) ≤ (W : ℝ)
        exact_mod_cast (hgbd y).2
    · intro x y
      change (w x y : ℝ) ≤ (f x : ℝ) + (g y : ℝ)
      exact_mod_cast hcov x y
  obtain ⟨F, G, hF, hG, hFbd, hGbd, hcov, hcost⟩ :=
    exists_real_price_limit μ ν (fun _ x y => (w x y : ℝ)) (fun x y => (w x y : ℝ)) W v
      (Nat.cast_nonneg _) (fun _ _ => monotone_const) (fun x y => by exact_mod_cast hw x y)
      (fun _ _ => Eventually.of_forall fun _ => le_rfl) happ'
  obtain ⟨t, _, hf, hg, hfbd, hgbd, hround, hn⟩ :=
    exists_measurable_bounded_integer_cover_le μ ν w W F G hF hG hFbd hGbd hcov
  exact ⟨fun x => rightRound t (F x), fun y => leftRound t (G y), hf, hg, hfbd, hgbd, hround,
    hn.trans hcost⟩

private theorem bounded_int_price_integrable {D : Type*} [MeasurableSpace D]
    (ρ : Measure D) [IsFiniteMeasure ρ] (W : ℕ) (q : D → ℤ) (hq : Measurable q)
    (hbd : ∀ z, 0 ≤ q z ∧ q z ≤ (W : ℤ)) : Integrable (fun z => (q z : ℝ)) ρ := by
  have hcoe := measurable_of_countable (fun z : ℤ => (z : ℝ))
  refine Integrable.of_bound (hcoe.comp hq).aestronglyMeasurable W (ae_of_all _ fun z => ?_)
  have h0 : 0 ≤ (q z : ℝ) := by exact_mod_cast (hbd z).1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact_mod_cast (hbd z).2

section Compact

variable {A B R : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B] [Fintype R]

/-- Finite closed levels on a compact metric product: the exact probability
primal maximum equals an attained minimum of bounded Borel integer prices
covering every physical pair. -/
theorem exists_compact_closed_level_optimal_integer_prices (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure B) [IsProbabilityMeasure ν] (K : R → Set (A × B)) (hK : ∀ j, IsClosed (K j)) :
    ∃ (γ : Measure (A × B)) (f : A → ℤ) (g : B → ℤ), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      (∀ σ : Measure (A × B), σ.map Prod.fst = μ → σ.map Prod.snd = ν →
        (∑ j, σ.real (K j)) ≤ ∑ j, γ.real (K j)) ∧
      Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (Fintype.card R : ℤ)) ∧
      (∀ y, 0 ≤ g y ∧ g y ≤ (Fintype.card R : ℤ)) ∧
      (∀ x y, (∑ j, if (x, y) ∈ K j then (1 : ℤ) else 0) ≤ f x + g y) ∧
      ((∫ x, (f x : ℝ) ∂μ) + (∫ y, (g y : ℝ) ∂ν) = ∑ j, γ.real (K j)) ∧
      IsLeast (compactIntegerPriceCosts μ ν K) (∑ j, γ.real (K j)) := by
  obtain ⟨γ, hx, hy, hmax, happ, hweak⟩ := compact_closed_level_primal_and_price_inf μ ν K hK
  let w : A → B → ℤ := fun x y => ∑ j, if (x, y) ∈ K j then 1 else 0
  let W := Fintype.card R
  have hw (x : A) (y : B) : w x y ≤ (W : ℤ) := by
    exact (Finset.sum_le_sum fun j _ => by by_cases h : (x, y) ∈ K j <;> simp [h]).trans_eq
      (show (∑ _j : R, (1 : ℤ)) = (W : ℤ) by simp [W])
  obtain ⟨f, g, hf, hg, hfbd, hgbd, hcover, hcost⟩ :=
    exists_integer_price_at_limit μ ν w W (∑ j, γ.real (K j)) hw happ
  have hweak' (i : A → ℤ) (j : B → ℤ) (hi : Measurable i) (hj : Measurable j)
      (hibd : ∀ x, 0 ≤ i x ∧ i x ≤ (W : ℤ)) (hjbd : ∀ y, 0 ≤ j y ∧ j y ≤ (W : ℤ))
      (hij : ∀ x y, w x y ≤ i x + j y) :
      (∑ k, γ.real (K k)) ≤ (∫ x, (i x : ℝ) ∂μ) + (∫ y, (j y : ℝ) ∂ν) := by
    refine hweak _ _ (bounded_int_price_integrable μ W i hi hibd)
      (bounded_int_price_integrable ν W j hj hjbd) (fun x y => ?_)
    have hcast := Int.cast_le (R := ℝ).mpr (hij x y)
    simp only [w, Int.cast_sum, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero] at hcast
    exact hcast
  have heq := le_antisymm hcost (hweak' f g hf hg hfbd hgbd hcover)
  refine ⟨γ, f, g, hx, hy, hmax, hf, hg, hfbd, hgbd, hcover, heq, ?_, ?_⟩
  · exact ⟨f, g, hf, hg, hfbd, hgbd, hcover, heq⟩
  · rintro _ ⟨i, j, hi, hj, hibd, hjbd, hij, rfl⟩
    exact hweak' i j hi hj hibd hjbd hij

end Compact

end InvariantsUniversality.Transport.FiniteObservable

