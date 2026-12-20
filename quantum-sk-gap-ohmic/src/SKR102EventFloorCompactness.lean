module

public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section


open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace SK

/-- A weakly precompact comparison family with a fixed positive event
floor is enough for precompactness. A single exceptional law is allowed
outside the indices on which the event comparison is available. -/
theorem r102_compact_range_of_real_event_floor
    {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    (P Q : ℕ → ProbabilityMeasure X) (E : ProbabilityMeasure X) (good : ℕ → Prop)
    {c : ℝ} (hc : 0 < c) (hQ : IsCompact (closure (Set.range Q)))
    (hE : ∀ k, ¬ good k → P k = E)
    (hfloor : ∀ k, good k → ∀ U : Set X, MeasurableSet U →
      c * (P k).toMeasure.real U ≤ (Q k).toMeasure.real U) :
    IsCompact (closure (Set.range P)) := by
  have hQ' := isTightMeasureSet_of_isCompact_closure hQ
  have hE' : IsTightMeasureSet {E.toMeasure} := isTightMeasureSet_singleton
  have hp : IsTightMeasureSet {(P k).toMeasure | (k : ℕ) (_ : good k)} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hQ' ⊢
    intro ε hε
    by_cases he : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun _ _ => he.symm ▸ le_top⟩
    have hεr := ENNReal.toReal_pos hε.ne' he
    obtain ⟨A, hA, hQA⟩ := hQ' (ENNReal.ofReal (c * ε.toReal))
      (ENNReal.ofReal_pos.mpr (mul_pos hc hεr))
    refine ⟨A, hA, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have hq := hQA _ ⟨Q k, Set.mem_range_self k, rfl⟩
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (mul_pos hc hεr).le] at hq
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) he).mp
      (le_of_mul_le_mul_left ((hfloor k hk Aᶜ hA.isClosed.measurableSet.compl).trans hq) hc)
  apply isCompact_closure_of_isTightMeasureSet
  apply (hE'.union hp).subset
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  by_cases hk : good k
  · exact Or.inr ⟨k, hk, rfl⟩
  · exact Or.inl (by rw [hE k hk]; exact Set.mem_singleton _)

end SK
