module

public import PriceFieldHits
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Jointly Borel compact finite-grid prices, with exact original budgets. -/

public section
open scoped ENNReal BigOperators Classical
open Set MeasureTheory
open InvariantsUniversality.Transport.FiniteWeighted
open InvariantsUniversality.Transport.ThresholdRounding

namespace InvariantsUniversality.Transport.FiniteObservable

variable {T A B R : Type*} [MeasurableSpace T] [MetricSpace A] [MetricSpace B]
  [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B] [Fintype R]

/-- One scale of the compact-level bracket, jointly Borel in actual varying
probability marginals (measurable evaluation) and upper-measurable levels.
There are exact-budget lifted optimizers in each fiber; the sequence of
those optimizers is not asserted to be a Borel field. -/
theorem exists_jointly_measurable_compact_grid_prices
    (μ : T → Measure A) (ν : T → Measure B)
    (hμp : ∀ t, IsProbabilityMeasure (μ t)) (hνp : ∀ t, IsProbabilityMeasure (ν t))
    (hμ : ∀ U : Set A, MeasurableSet U → Measurable (fun t => (μ t).real U))
    (hν : ∀ U : Set B, MeasurableSet U → Measurable (fun t => (ν t).real U))
    (K : T → R → Set (A × B))
    (hK : ∀ j U, IsOpen U → MeasurableSet {t | K t j ⊆ U})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (f : T × A → ℤ) (g : T × B → ℤ) (v : T → ℝ),
      Measurable f ∧ Measurable g ∧ Measurable v ∧
      (∀ t x, 0 ≤ f (t, x) ∧ f (t, x) ≤ (Fintype.card R : ℤ)) ∧
      (∀ t y, 0 ≤ g (t, y) ∧ g (t, y) ≤ (Fintype.card R : ℤ)) ∧
      (∀ t x y, (∑ j, if (x, y) ∈ K t j then (1 : ℤ) else 0) ≤ f (t, x) + g (t, y)) ∧
      (∀ t, (∫ x, (f (t, x) : ℝ) ∂μ t) + (∫ y, (g (t, y) : ℝ) ∂ν t) = v t) ∧
      (∀ t (σ : Measure (A × B)), σ.map Prod.fst = μ t → σ.map Prod.snd = ν t → (∑ j, σ.real (K t j)) ≤ v t) ∧
      (∀ t, ∃ γ : Measure (A × B), γ.map Prod.fst = μ t ∧ γ.map Prod.snd = ν t ∧
        v t ≤ ∑ j, γ.real (Metric.thickening (ε + ε) (K t j))) := by
  classical
  obtain ⟨s, a, ha, hda, hsa⟩ := exists_closedExhaustion_quantizer (X := A) ε hε
  obtain ⟨t₀, b, hb, hdb, hsb⟩ := exists_closedExhaustion_quantizer (X := B) ε hε
  let α : T → ↥s → ℝ := fun t i => (μ t).real (fiber a i)
  let β : T → ↥t₀ → ℝ := fun t j => (ν t).real (fiber b j)
  let w : T → ↥s → ↥t₀ → ℤ := fun t => gridReward a b (K t)
  have hα i : Measurable (fun t => α t i) := hμ _ (measurableSet_fiber ha i)
  have hβ j : Measurable (fun t => β t j) := hν _ (measurableSet_fiber hb j)
  have hw (i : ↥s) (j : ↥t₀) : Measurable (fun t => w t i j) := by
    change Measurable (fun t => ∑ r, if cellHits a b (K t r) i j then (1 : ℤ) else 0)
    apply Finset.measurable_sum
    intro r _
    exact Measurable.ite (measurableSet_cellHits_of_upper_tests
      (fun t => K t r) (hK r) a b i j (hsa i) (hsb j)) measurable_const measurable_const
  obtain ⟨F, G, v, hF, hG, hv, hFbd, hGbd, hFG, hcost, hval⟩ :=
    exists_jointly_measurable_finite_prices α β (fun _ _ _ => True) w (Fintype.card R)
      hα hβ (by intro i j; simp) hw (fun _ _ => ENNReal.toReal_nonneg)
      (fun _ _ => ENNReal.toReal_nonneg) (fun t i j _ => gridReward_bounds a b (K t) i j)
  let f : T × A → ℤ := fun z => F (z.1, a z.2)
  let g : T × B → ℤ := fun z => G (z.1, b z.2)
  have hf : Measurable f := hF.comp (measurable_fst.prodMk (ha.comp measurable_snd))
  have hg : Measurable g := hG.comp (measurable_fst.prodMk (hb.comp measurable_snd))
  have hcov (t : T) (x : A) (y : B) :
      (∑ j, if (x, y) ∈ K t j then (1 : ℤ) else 0) ≤ f (t, x) + g (t, y) :=
    (levelReward_le_grid a b (K t) (x, y)).trans (hFG t (a x) (b y) trivial)
  have hc (t : T) :
      (∫ x, (f (t, x) : ℝ) ∂μ t) + (∫ y, (g (t, y) : ℝ) ∂ν t) = v t := by
    have := hμp t
    have := hνp t
    change (∫ x, (F (t, a x) : ℝ) ∂μ t) + (∫ y, (G (t, b y) : ℝ) ∂ν t) = v t
    rw [integral_finite_fiber ha (μ t) (fun i => (F (t, i) : ℝ)),
      integral_finite_fiber hb (ν t) (fun j => (G (t, j) : ℝ))]
    exact hcost t
  refine ⟨f, g, v, hf, hg, hv, (fun t x => hFbd t (a x)), (fun t y => hGbd t (b y)),
    hcov, hc, ?_, ?_⟩
  · intro t σ hσx hσy
    have := hμp t
    have := hνp t
    have : IsFiniteMeasure σ := isFiniteMeasure_of_map_fst hσx
    let q : ↥s × ↥t₀ → ℝ := fun z => σ.real (fiber a z.1 ×ˢ fiber b z.2)
    obtain ⟨hqR, hqC⟩ := finiteProjection_real ha hb hσx hσy
    have hq : IsSubcoupling (α t) (β t) q :=
      ⟨fun _ _ => ENNReal.toReal_nonneg, fun _ _ hh => (hh trivial).elim,
        (fun i => (hqR i).le), fun j => (hqC j).le⟩
    obtain ⟨_, _, _, hmax⟩ := hval t
    calc
      (∑ r, σ.real (K t r)) ≤ ∑ r, σ.real (cellEnvelope a b (K t r)) :=
        Finset.sum_le_sum fun r _ => ENNReal.toReal_mono (measure_ne_top σ _)
          (measure_mono (subset_cellEnvelope a b (K t r)))
      _ = score (w t) q := (gridScore_eq_sum_envelopes ha hb (K t) σ).symm
      _ ≤ v t := hmax q hq
  · intro t
    have := hμp t
    have := hνp t
    obtain ⟨p, pF, pG, hp, _, hpF, hpG, hpC, hpV⟩ :=
      exists_weighted_optimum (α t) (β t) (w t) (Fintype.card R)
        (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
        (sum_real_fibers ha (μ t)) (sum_real_fibers hb (ν t)) (gridReward_bounds a b (K t))
    obtain ⟨q, hq, hqv, _⟩ := hval t
    have hvp : v t ≤ score (w t) p := by
      rw [← hqv, ← hpV]
      refine subscore_le_price hq (fun i => by exact_mod_cast (hpF i).1)
        (fun j => by exact_mod_cast (hpG j).1) ?_
      intro i j
      exact_mod_cast hpC i j
    obtain ⟨γ, hγx, hγy, hcell⟩ :=
      finiteLift_real_exact ha hb (μ t) (ν t) (fun i j => p (i, j)) hp.nonneg hp.row_eq hp.col_eq
    have : IsFiniteMeasure γ := isFiniteMeasure_of_map_fst hγx
    refine ⟨γ, hγx, hγy, hvp.trans ?_⟩
    have hrepr : (∑ r, γ.real (cellEnvelope a b (K t r))) = score (w t) p := by
      rw [← gridScore_eq_sum_envelopes ha hb (K t) γ]
      apply congrArg (score (w t))
      funext z
      exact hcell z.1 z.2
    rw [← hrepr]
    exact Finset.sum_le_sum fun r _ => ENNReal.toReal_mono (measure_ne_top γ _)
      (measure_mono (cellEnvelope_subset_thickening a b Subtype.val Subtype.val ε hda hdb (K t r)))

end InvariantsUniversality.Transport.FiniteObservable

