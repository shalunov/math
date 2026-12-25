import IU1851ChristensenActualCantorLimit

open Set Function MeasureTheory TopologicalSpace
open scoped Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

universe u

theorem compactCodesOf_nonempty (H : Set Cantor) : (compactCodesOf H).Nonempty :=
  ⟨compactHitCode ∅,⟨∅,⟨isCompact_empty,empty_subset _⟩,rfl⟩⟩

theorem actual_analytic_cantorRepresentation_sigmaCompact
    {N : Type u} [Countable N] {I : PrintedIdeal N} (R : CantorRepresentation I)
    (hI : AnalyticSet (analyticIdealCodes I)) :
    IsGδ R.H ∧ ∃ F : ℕ→Set Cantor,
      (∀ n,IsCompact (F n) ∧ F n⊆R.P) ∧ (⋃ n,F n)=R.P := by
  have h : AnalyticSet (compactCodesOf R.H) := actual_compactCodesOf_analytic R hI
  rw [AnalyticSet] at h
  rcases h with h0 | ⟨Φ,hCont,hΦ⟩
  · exact False.elim ((compactCodesOf_nonempty R.H).ne_empty h0)
  · exact ⟨christensen_actual_H_GDelta hΦ hCont,
      christensen_actual_P_compact_sequence R hΦ hCont⟩

theorem compactCoverNumber_le_aleph0_of_actual_sequence {P : Set Cantor}
    {F : ℕ→Set Cantor} (hF : ∀ n,IsCompact (F n) ∧ F n⊆P) (hUnion : (⋃ n,F n)=P) :
    compactCoverNumber.{u} P ≤ ℵ₀ := by
  let C : Set (Set Cantor) := range F
  have hC : CompactCoverOf P C := by
    refine ⟨⟨F 0,mem_range_self 0⟩,?_,?_⟩
    · rintro _ ⟨n,rfl⟩
      exact hF n
    · intro p hp
      obtain ⟨n,hn⟩ := mem_iUnion.1 (hUnion.symm ▸ hp)
      exact mem_iUnion.2 ⟨F n,mem_iUnion.2 ⟨mem_range_self n,hn⟩⟩
  have hMem : Cardinal.lift.{u} (Cardinal.mk ↑C)∈compactCoverCardinals.{u} P := ⟨C,hC,rfl⟩
  have hCard : Cardinal.mk ↑C ≤ (ℵ₀ : Cardinal.{0}) := by
    exact (Cardinal.mk_range_le (f:=F)).trans (Cardinal.mk_le_aleph0 (α:=ℕ))
  have hLift : Cardinal.lift.{u} (Cardinal.mk ↑C) ≤ (ℵ₀ : Cardinal.{u}) := by
    simpa only [Cardinal.lift_aleph0] using (Cardinal.lift_le.2 hCard)
  exact (csInf_le' hMem).trans hLift

/-- The first original analytic implication, using the same
partition and positive-size (possibly singleton-empty) cover. -/
theorem printed_1851_countablySeparated_implies_m_le_aleph0
    {N : Type u} [Countable N] [Infinite N] (I : PrintedIdeal N)
    (hFrechet : IsFrechet I) (hI : AnalyticSet (analyticIdealCodes I))
    (hSep : IsCountablySeparated I) : omegaWitnessNumber I ≤ ℵ₀ := by
  obtain ⟨R⟩ := cantorRepresentation_of_countablySeparated I hFrechet hSep
  obtain ⟨_,F,hF,hJoin⟩ := actual_analytic_cantorRepresentation_sigmaCompact R hI
  rw [printed_1851_omegaWitnessNumber_eq_compactCoverNumber R]
  exact compactCoverNumber_le_aleph0_of_actual_sequence hF hJoin

#print axioms actual_analytic_cantorRepresentation_sigmaCompact
#print axioms printed_1851_countablySeparated_implies_m_le_aleph0

end InvariantsUniversality.Return.CountableSeparation
