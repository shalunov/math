module

public import E0OrdinaryConverse

/-! Theorem 13.3.1, formula (geo:eq:moment-price). -/

@[expose] public section

open scoped Classical BigOperators
open Set MeasureTheory Filter
open InvariantsUniversality.HKLColoring
open InvariantsUniversality.Transport.Quotas InvariantsUniversality.Transport.MomentSchedule

namespace InvariantsUniversality.Transport.ContinuousTests

universe u v

variable {X : Type u} [MeasurableSpace X] {I : Type v}

/-- Physical agreement scores of the exact moment fibre. -/
def scores (E : Setoid X) (μ ν : ProbabilityMeasure X) (F : I → X × X → ℝ)
    (r : I → ℝ) : Set ℝ :=
  {w | ∃ p : CompactQuotaLaw μ ν, (∀ i, (∫ z, F i z ∂p.measure) = r i) ∧
    p.measure.real (graphOf E) = w}

/-- Every finite signed multiplier contributes its actual unrestricted
supremum minus the target price. The zero multiplier has empty support. -/
def prices (E : Setoid X) (μ ν : ProbabilityMeasure X) (F : I → X × X → ℝ)
    (r : I → ℝ) : Set ℝ :=
  {w | ∃ m : I →₀ ℝ,
    sSup (range fun p : CompactQuotaLaw μ ν =>
      ∫ z, (graphOf E).indicator 1 z + ∑ i ∈ m.support, m i * F i z ∂p.measure) -
        ∑ i ∈ m.support, m i * r i = w}

variable [TopologicalSpace X]

/-- The full condition (5), an equality of values for every feasible family. -/
def ContinuousPrices (E : Setoid X) : Prop :=
  ∀ (J : Type v) (μ ν : ProbabilityMeasure X) (F : J → X × X → ℝ) (C r : J → ℝ),
    (∀ i, Continuous (F i)) → (∀ i z, |F i z| ≤ C i) →
    (∃ p : CompactQuotaLaw μ ν, ∀ i, (∫ z, F i z ∂p.measure) = r i) →
    sSup (scores E μ ν F r) = sInf (prices E μ ν F r)

variable [PolishSpace X] [BorelSpace X]

/-- The same multiplier and coupling give the split expression used by
`SmoothAgreement`. This calculation does not optimize either variable. -/
theorem signed_integral (E : Setoid X) (hE : MeasurableSet (graphOf E))
    {μ ν : ProbabilityMeasure X} (F : I → X × X → ℝ) (C : I → ℝ)
    (hc : ∀ i, Continuous (F i)) (hb : ∀ i z, |F i z| ≤ C i)
    (m : I →₀ ℝ) (p : CompactQuotaLaw μ ν) :
    (∫ z, (graphOf E).indicator 1 z + ∑ i ∈ m.support, m i * F i z ∂p.measure) =
      p.measure.real (graphOf E) + momentPrice m (fun i => ∫ z, F i z ∂p.measure) := by
  have hi : Integrable ((graphOf E).indicator (1 : X × X → ℝ)) p.measure :=
    (integrable_const _).indicator hE
  have hf (i : I) (_ : i ∈ m.support) :
      Integrable (fun z => m i * F i z) p.measure := by
    have h : Integrable (F i) p.measure :=
      Integrable.of_bound (hc i).measurable.aestronglyMeasurable (C i)
        (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb i z)
    exact h.const_mul _
  rw [integral_add hi (integrable_finsetSum _ hf), integral_indicator_one hE,
    integral_finsetSum _ hf]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => integral_const_mul (m i) (F i))

/-- Equality of the full sets of dual values before taking the infimum. -/
theorem prices_eq_signed_values (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (μ ν : ProbabilityMeasure X) (F : I → X × X → ℝ) (C r : I → ℝ)
    (hc : ∀ i, Continuous (F i)) (hb : ∀ i z, |F i z| ≤ C i) :
    prices E μ ν F r =
      {w | ∃ m : I →₀ ℝ, quotaSupport (fun p : CompactQuotaLaw μ ν =>
        p.measure.real (graphOf E) + momentPrice m (fun i => ∫ z, F i z ∂p.measure)) -
          momentPrice m r = w} := by
  unfold prices
  simp only [signed_integral E hE F C hc hb]
  rfl

#print axioms signed_integral
#print axioms prices_eq_signed_values

end InvariantsUniversality.Transport.ContinuousTests
