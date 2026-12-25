import IU1852OriginalBorelExactlyCountableM
import IU1852AnalyticP
import IU1852CompactComparison

open Set Function MeasureTheory Topology
open scoped Topology Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

universe u

variable {N : Type u} [Countable N] [Infinite N]

theorem nonBorel_actualP_not_small {I : PrintedIdeal N} (hF : IsFrechet I)
    (R : CantorRepresentation I) (hNB : ¬ MeasurableSet (analyticIdealCodes I)) :
    ¬ SmallIn R.P R.P := by
  rintro ⟨C,hC,hcover⟩
  apply hNB
  apply (printed_1852_borel_iff_actualP_countable_compact_cover I hF R).2
  refine ⟨range C,⟨⟨C 0,mem_range_self 0⟩,?_,?_⟩,countable_range C⟩
  · rintro _ ⟨n,rfl⟩
    exact hC n
  · intro p hp
    obtain ⟨n,hn⟩ := mem_iUnion.1 (hcover hp)
    exact mem_iUnion.2 ⟨C n,mem_iUnion.2 ⟨mem_range_self n,hn⟩⟩

/-- The surjection, closed copy and cardinal bounds all refer to the
opposite part of the given representation. Its ambient K is the set of
accumulation points of this very discrete image. -/
theorem printed_1852_actual_nonBorel {I : PrintedIdeal N} (hF : IsFrechet I)
    (R : CantorRepresentation I) (hCo : AnalyticSet (analyticIdealCodes I)ᶜ)
    (hNB : ¬ MeasurableSet (analyticIdealCodes I)) :
    AnalyticSet R.P ∧
    (∃ Φ : BaireCode → Cantor, Continuous Φ ∧ range Φ = R.P) ∧
    (∃ f : BaireCode → R.P, IsClosedEmbedding f) ∧
    compactCoverNumber.{u} R.P = Cardinal.lift.{u} dominatingNumber ∧
    omegaWitnessNumber I = Cardinal.lift.{u} dominatingNumber := by
  have ha := actual_P_analytic R hCo
  have hns := nonBorel_actualP_not_small hF R hNB
  refine ⟨ha,?_⟩
  rw [AnalyticSet] at ha
  rcases ha with h0 | ⟨Φ,hc,hr⟩
  · apply False.elim
    apply hns
    rw [h0]
    exact smallIn_empty _
  have hK : IsClosed (accumulation R.e univ) := accumulationSet_isClosed _
  have hPK : R.P ⊆ accumulation R.e univ := by
    rw [← R.full]
    exact subset_union_right
  obtain ⟨f,hf⟩ := actual_relatively_closed_baire_copy hK hPK hc hr hns
  have he : compactCoverNumber.{u} R.P = Cardinal.lift.{u} dominatingNumber :=
    le_antisymm (compactCoverNumber_le_dominatingNumber hc hr)
      (dominatingNumber_le_compactCoverNumber hf)
  exact ⟨⟨Φ,hc,hr⟩,⟨f,hf⟩,he,
    (printed_1851_omegaWitnessNumber_eq_compactCoverNumber R).trans he⟩

/-- Corollary 18.5.2, Coanalytic ideals (end:dominating). The coanalytic
hypothesis means that the complement of the original ideal codes is
analytic. The countable equivalence is given separately by
printed_1852_borel_iff_countable_m, even without coanalyticity. -/
theorem printed_1852_coanalytic_ideals (I : PrintedIdeal N)
    (hF : IsFrechet I) (hSep : IsCountablySeparated I)
    (hCo : AnalyticSet (analyticIdealCodes I)ᶜ) :
    (omegaWitnessNumber I = 1 ∨ omegaWitnessNumber I = ℵ₀ ∨
      omegaWitnessNumber I = Cardinal.lift.{u} dominatingNumber) ∧
    (omegaWitnessNumber I = Cardinal.lift.{u} dominatingNumber ↔
      ¬ MeasurableSet (analyticIdealCodes I)) := by
  obtain ⟨R⟩ := cantorRepresentation_of_countablySeparated I hF hSep
  have hb := printed_1852_borel_iff_countable_m I hF hSep
  have hlast (hNB : ¬ MeasurableSet (analyticIdealCodes I)) :
      omegaWitnessNumber I = Cardinal.lift.{u} dominatingNumber :=
    (printed_1852_actual_nonBorel hF R hCo hNB).2.2.2.2
  constructor
  · by_cases h : MeasurableSet (analyticIdealCodes I)
    · rcases printed_1852_countable_cases R (hb.1 h) with he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (hlast h))
  · refine ⟨?_,hlast⟩
    intro hd hB
    have hle := hb.1 hB
    rw [hd] at hle
    exact (not_le_of_gt aleph0_lt_dominatingNumber) (Cardinal.lift_le_aleph0.1 hle)

#print axioms nonBorel_actualP_not_small
#print axioms printed_1852_actual_nonBorel
#print axioms printed_1852_coanalytic_ideals

end InvariantsUniversality.Return.CountableSeparation
