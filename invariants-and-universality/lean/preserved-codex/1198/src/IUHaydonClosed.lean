import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic.NormNum

/-! The closed splitting set in (C4), avoiding the countable list of null
sets required at a successor stage of the Haydon construction. -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace Haydon

/-- The countable list may include arbitrary null sets, since a measurable
null cover can be taken after adjoining the countable dense set. -/
theorem exists_closed_avoiding {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {ι : Type*} [Countable ι] (N : ι → Set X) (hN : ∀ i, μ (N i) = 0) :
    ∃ F : Set X, IsClosed F ∧ IsNowhereDense F ∧ 3 / 4 ≤ μ F ∧ ∀ i, Disjoint F (N i) := by
  obtain ⟨D, hcount, hdense⟩ := exists_countable_dense X
  obtain ⟨Z, hZ, hm, hzero⟩ := exists_measurable_superset_of_null
    (measure_union_null (hcount.measure_zero μ) (measure_iUnion_null hN))
  have hlarge : 3 / 4 < μ Zᶜ := by
    rw [prob_compl_eq_one_sub hm, hzero, tsub_zero]
    exact ENNReal.div_lt_of_lt_mul (by norm_num)
  obtain ⟨F, hF, hcompact, hmass⟩ := hm.compl.exists_lt_isCompact hlarge
  refine ⟨F, hcompact.isClosed, ?_, hmass.le, ?_⟩
  · apply hcompact.isClosed.isNowhereDense_iff.mpr
    apply interior_eq_empty_iff_dense_compl.mpr
    exact hdense.mono fun x hx hxF => hF hxF (hZ (Or.inl hx))
  · exact fun i => Set.disjoint_left.mpr fun x hx hi =>
      hF hx (hZ (Or.inr (mem_iUnion.mpr ⟨i, hi⟩)))

#print axioms exists_closed_avoiding

end Haydon
