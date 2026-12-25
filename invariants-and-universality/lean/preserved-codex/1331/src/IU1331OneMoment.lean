module

public import IU1331SignedValues

/-! Theorem 13.3.1, the specialization of (5) needed by the ordinary gap. -/

@[expose] public section

open scoped Classical
open Set MeasureTheory
open InvariantsUniversality.HKLColoring
open InvariantsUniversality.Transport.Quotas InvariantsUniversality.Transport.MomentSchedule
open InvariantsUniversality.Transport.E0Converse

namespace InvariantsUniversality.Transport.ContinuousTests

universe u v

variable {X : Type u} [MeasurableSpace X]

/-- The prices indexed by all real slopes for the one zero moment. -/
def scalarZeroValues (E : Setoid X) (μ : ProbabilityMeasure X) (F : X × X → ℝ) : Set ℝ :=
  range fun a : ℝ => quotaSupport (fun p : CompactQuotaLaw μ μ =>
    p.measure.real (graphOf E) + a * ∫ z, F z ∂p.measure)

/- Use the coefficient at the only index in one direction, and a
single finitely supported coefficient in the other. This handles both
the lifted index of (5) and the public converse's index `Unit`. -/
private theorem singleton_range (E : Setoid X) (μ : ProbabilityMeasure X)
    (F : X × X → ℝ) {J : Type v} [Subsingleton J] (j : J) :
    {w | ∃ m : J →₀ ℝ, quotaSupport (fun p : CompactQuotaLaw μ μ =>
      p.measure.real (graphOf E) + momentPrice m (fun _ => ∫ z, F z ∂p.measure)) = w} =
    scalarZeroValues E μ F := by
  have eval (m : J →₀ ℝ) (t : ℝ) : momentPrice m (fun _ => t) = m j * t :=
    Finsupp.sum_eq_single j (fun i _ hn => (hn (Subsingleton.elim i j)).elim)
      (fun _ => zero_mul t)
  simp only [eval]
  ext w
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨m j,rfl⟩
  · rintro ⟨a,rfl⟩
    refine ⟨Finsupp.single j a,?_⟩
    rw [Finsupp.single_eq_same]

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

/-- The primal fibre and the two representations of the entire signed
dual range for a singleton continuous family. No extremizer is used. -/
theorem single_zero_value_sets (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (μ : ProbabilityMeasure X) (F : X × X → ℝ) (C : ℝ)
    (hc : Continuous F) (hb : ∀ z, |F z| ≤ C) :
    scores E μ μ (fun _ : ULift.{v} Unit => F) (fun _ => 0) =
      {w | ∃ p : CompactQuotaLaw μ μ,
        (∫ z, F z ∂p.measure) = 0 ∧ p.measure.real (graphOf E) = w} ∧
    prices E μ μ (fun _ : ULift.{v} Unit => F) (fun _ => 0) = scalarZeroValues E μ F ∧
    scalarZeroValues E μ F = oneZeroMomentOrdinaryValues μ (graphOf E) F := by
  refine ⟨?_,?_,(singleton_range E μ F ()).symm⟩
  · ext w
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,hp ⟨()⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,fun _ => hp,rfl⟩
  · rw [prices_eq_signed_values E hE μ μ _ (fun _ => C) _ (fun _ => hc) (fun _ => hb)]
    have hz (m : ULift.{v} Unit →₀ ℝ) : momentPrice m (fun _ => 0) = 0 := by
      simp [momentPrice]
    simp only [hz,sub_zero]
    exact singleton_range E μ F (ULift.up ())

/-- Specialize the full (5) to the public one-moment equality. The
function need only be bounded and continuous. Neither side is assumed
to attain its value, including the infimum over ordinary slopes. -/
theorem single_zero_of_continuous_prices (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (h5 : ContinuousPrices.{u,v} E) (μ : ProbabilityMeasure X)
    (F : X × X → ℝ) (C : ℝ) (hc : Continuous F) (hb : ∀ z, |F z| ≤ C)
    (hf : ∃ p : CompactQuotaLaw μ μ, (∫ z, F z ∂p.measure) = 0) :
    sSup {w : ℝ | ∃ p : CompactQuotaLaw μ μ,
      (∫ z, F z ∂p.measure) = 0 ∧ p.measure.real (graphOf E) = w} =
    sInf (oneZeroMomentOrdinaryValues μ (graphOf E) F) := by
  have h := h5 (ULift.{v} Unit) μ μ (fun _ => F) (fun _ => C) (fun _ => 0)
    (fun _ => hc) (fun _ => hb) (hf.imp fun _ hp _ => hp)
  obtain ⟨hs,hp,ho⟩ := single_zero_value_sets.{u,v} E hE μ F C hc hb
  rwa [hs,hp,ho] at h

#print axioms single_zero_value_sets
#print axioms single_zero_of_continuous_prices

end InvariantsUniversality.Transport.ContinuousTests
