
public section
open MeasureTheory
open InvariantsUniversality.Transport.Quotas
namespace InvariantsUniversality.Transport.OneTarget

/-- Introduction rule for the abstract replay interface. This exposes
the interface proposition without redesigning the checked analytic base. -/
theorem hasReplaySampling_intro {X U : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace U]
    (μ : ProbabilityMeasure X) (m : ProbabilityMeasure U)
    (h : ∀ (ν : ProbabilityMeasure X) (q : CompactQuotaLaw μ ν),
      ∃ F : X × U → X, Measurable F ∧
      ((MeasureTheory.ProbabilityMeasure.prod μ m : ProbabilityMeasure (X × U)) : Measure (X × U)).map
        (fun z => (z.1,F z)) = q.measure) : HasReplaySampling μ m := h

end InvariantsUniversality.Transport.OneTarget
