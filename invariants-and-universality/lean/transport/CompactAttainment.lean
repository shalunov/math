module

public import CompactMoving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Primal attainment and exact infimum of grid-derived prices for closed levels. -/

public section
open scoped ENNReal BigOperators Classical Topology
open Set MeasureTheory Filter

namespace InvariantsUniversality.Transport.FiniteObservable

/-- Any pointwise, integrable real cover upper-bounds every exact-marginal
coupling's finite measurable-level score. No factorization is required. -/
theorem closedLevel_weak_dual {A B R : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Fintype R] (μ : Measure A) (ν : Measure B) (γ : Measure (A × B)) [IsFiniteMeasure γ]
    (hγx : γ.map Prod.fst = μ) (hγy : γ.map Prod.snd = ν)
    (K : R → Set (A × B)) (hK : ∀ j, MeasurableSet (K j))
    {F : A → ℝ} {G : B → ℝ} (hF : Integrable F μ) (hG : Integrable G ν)
    (hcover : ∀ x y, (∑ j, if (x, y) ∈ K j then (1 : ℝ) else 0) ≤ F x + G y) :
    (∑ j, γ.real (K j)) ≤ (∫ x, F x ∂μ) + (∫ y, G y ∂ν) := by
  let c : R → A × B → ℝ := fun j => (K j).indicator (fun _ => 1)
  have hc (j : R) : Integrable (c j) γ := (integrable_const 1).indicator (hK j)
  have hF' : Integrable F (γ.map Prod.fst) := hγx ▸ hF
  have hG' : Integrable G (γ.map Prod.snd) := hγy ▸ hG
  have hFp := hF'.comp_measurable measurable_fst
  have hGp := hG'.comp_measurable measurable_snd
  calc
    (∑ j, γ.real (K j)) = ∫ z, ∑ j, c j z ∂γ := by
      rw [integral_finsetSum _ (fun j _ => hc j)]
      exact Finset.sum_congr rfl fun j _ => (integral_indicator_one (hK j)).symm
    _ ≤ ∫ z, F z.1 + G z.2 ∂γ := by
      apply integral_mono (integrable_finsetSum _ (fun j _ => hc j)) (hFp.add hGp)
      intro z
      exact hcover z.1 z.2
    _ = (∫ x, F x ∂μ) + (∫ y, G y ∂ν) := by
      calc
        _ = (∫ z, F z.1 ∂γ) + (∫ z, G z.2 ∂γ) := by
          simpa only [Function.comp_apply] using integral_add hFp hGp
        _ = _ := by
          rw [← integral_map measurable_fst.aemeasurable hF'.aestronglyMeasurable,
            ← integral_map measurable_snd.aemeasurable hG'.aestronglyMeasurable, hγx, hγy]

section Compact

variable {A B R : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B] [Fintype R]

/-- For any finite closed level list on two compact metric spaces, the
closed-level score attains its maximum among all exact probability couplings.
For every strict tolerance there are legal pointwise integer prices in
`[0, #R]` with cost within that tolerance, and all integrable real covers
upper-bound the maximum. The infimum over integer prices is therefore exact;
this does not assert an attaining integer price pair. -/
theorem compact_closed_level_primal_and_price_inf (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure B) [IsProbabilityMeasure ν] (K : R → Set (A × B)) (hK : ∀ j, IsClosed (K j)) :
    ∃ γ : Measure (A × B), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      (∀ σ : Measure (A × B), σ.map Prod.fst = μ → σ.map Prod.snd = ν →
        (∑ j, σ.real (K j)) ≤ ∑ j, γ.real (K j)) ∧
      (∀ ε > (0 : ℝ), ∃ (f : A → ℤ) (g : B → ℤ), Measurable f ∧ Measurable g ∧
        (∀ x, 0 ≤ f x ∧ f x ≤ (Fintype.card R : ℤ)) ∧
        (∀ y, 0 ≤ g y ∧ g y ≤ (Fintype.card R : ℤ)) ∧
        (∀ x y, (∑ j, if (x, y) ∈ K j then (1 : ℤ) else 0) ≤ f x + g y) ∧
        (∫ x, (f x : ℝ) ∂μ) + (∫ y, (g y : ℝ) ∂ν) ≤ (∑ j, γ.real (K j)) + ε) ∧
      (∀ (F : A → ℝ) (G : B → ℝ), Integrable F μ → Integrable G ν →
        (∀ x y, (∑ j, if (x, y) ∈ K j then (1 : ℝ) else 0) ≤ F x + G y) →
        (∑ j, γ.real (K j)) ≤ (∫ x, F x ∂μ) + (∫ y, G y ∂ν)) := by
  let d : ℕ → ℝ := fun n => 1 / (n + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  choose γ f g v hγx hγy hf hg hfbd hgbd hcover hcost hupper hthick using
    (fun n => compact_grid_price_bracket μ ν K (d n) (hd n))
  have hγmap (n : ℕ) : IsProbabilityMeasure ((γ n).map Prod.fst) := hγx n ▸ inferInstance
  have hγprob (n : ℕ) : IsProbabilityMeasure (γ n) :=
    Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  let Q : ℕ → ProbabilityMeasure (A × B) := fun n => ⟨γ n, hγprob n⟩
  have hx (n : ℕ) : (Q n).map Prod.fst = μ.toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (hγx n)
  have hy (n : ℕ) : (Q n).map Prod.snd = ν.toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (hγy n)
  obtain ⟨u, Q₀, hu, hlim, hQ₀x, hQ₀y⟩ :=
    exists_cofinal_probabilityCoupling_limit μ.toProbabilityMeasure ν.toProbabilityMeasure Q hx hy
  have hμ₀ : (Q₀ : Measure (A × B)).map Prod.fst = μ :=
    congrArg (fun q : ProbabilityMeasure A => q.toMeasure) hQ₀x
  have hν₀ : (Q₀ : Measure (A × B)).map Prod.snd = ν :=
    congrArg (fun q : ProbabilityMeasure B => q.toMeasure) hQ₀y
  have hdlim : Tendsto d (u : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hu
  have hdlim' : Tendsto (fun n => d n + d n) (u : Filter ℕ) (𝓝 0) := by
    simpa only [add_zero] using hdlim.add hdlim
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in (u : Filter ℕ), v n ≤ (∑ j, (Q₀ : Measure (A × B)).real (K j)) + ε := by
    filter_upwards [eventually_sum_measureReal_thickening_le_of_tendsto hlim K hK hdlim' hε]
      with n hn
    exact (hthick n).trans hn
  refine ⟨Q₀, hμ₀, hν₀, ?_, ?_, ?_⟩
  · intro σ hσx hσy
    apply _root_.le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n, hn⟩ := (hnear ε hε).exists
    exact (hupper n σ hσx hσy).trans hn
  · intro ε hε
    obtain ⟨n, hn⟩ := (hnear ε hε).exists
    exact ⟨f n, g n, hf n, hg n, hfbd n, hgbd n, hcover n, (hcost n).trans_le hn⟩
  · intro F G hF hG hFG
    exact closedLevel_weak_dual μ ν Q₀ hμ₀ hν₀ K (fun j => (hK j).measurableSet) hF hG hFG

/-- Costs of bounded, Borel integer covers of the original list of levels. -/
@[expose] def compactIntegerPriceCosts (μ : Measure A) (ν : Measure B)
    (K : R → Set (A × B)) : Set ℝ :=
  {v | ∃ (f : A → ℤ) (g : B → ℤ), Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (Fintype.card R : ℤ)) ∧
      (∀ y, 0 ≤ g y ∧ g y ≤ (Fintype.card R : ℤ)) ∧
      (∀ x y, (∑ j, if (x, y) ∈ K j then (1 : ℤ) else 0) ≤ f x + g y) ∧
      (∫ x, (f x : ℝ) ∂μ) + (∫ y, (g y : ℝ) ∂ν) = v}

omit [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
    [BorelSpace A] [BorelSpace B] in
private theorem integrable_bounded_nonneg_int {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℤ} (hf : Measurable f) {N : ℕ}
    (hbd : ∀ x, 0 ≤ f x ∧ f x ≤ (N : ℤ)) : Integrable (fun x => (f x : ℝ)) μ := by
  have hmeas : Measurable (fun x => (f x : ℝ)) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp hf
  refine Integrable.of_bound hmeas.aestronglyMeasurable N (ae_of_all _ fun x => ?_)
  have h0 : 0 ≤ (f x : ℝ) := by exact_mod_cast (hbd x).1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact_mod_cast (hbd x).2

/-- The same attained primal value is the greatest lower bound of the
set of pointwise Borel integer-cover costs. -/
theorem exists_compact_closed_level_max_isGLB (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure B) [IsProbabilityMeasure ν] (K : R → Set (A × B)) (hK : ∀ j, IsClosed (K j)) :
    ∃ γ : Measure (A × B), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      (∀ σ : Measure (A × B), σ.map Prod.fst = μ → σ.map Prod.snd = ν →
        (∑ j, σ.real (K j)) ≤ ∑ j, γ.real (K j)) ∧
      IsGLB (compactIntegerPriceCosts μ ν K) (∑ j, γ.real (K j)) := by
  obtain ⟨γ, hx, hy, hmax, happ, hweak⟩ := compact_closed_level_primal_and_price_inf μ ν K hK
  refine ⟨γ, hx, hy, hmax, ?_, ?_⟩
  · rintro _ ⟨f, g, hf, hg, hfbd, hgbd, hcover, rfl⟩
    refine hweak (fun x => (f x : ℝ)) (fun y => (g y : ℝ))
      (integrable_bounded_nonneg_int μ hf hfbd) (integrable_bounded_nonneg_int ν hg hgbd) ?_
    intro x y
    have hf' := Int.cast_le (R := ℝ).mpr (hcover x y)
    push_cast at hf'
    simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using hf'
  · intro w hw
    apply _root_.le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨f, g, hf, hg, hfbd, hgbd, hcover, hclose⟩ := happ ε hε
    exact (hw ⟨f, g, hf, hg, hfbd, hgbd, hcover, rfl⟩).trans hclose

end Compact

end InvariantsUniversality.Transport.FiniteObservable

