import IU1851OriginalAnalyticSeparationForward
import IU1851OriginalCountablyGeneratedIntersections

open Set Function MeasureTheory
open scoped Topology Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

universe u

/-- The sequence formulation of a countable intersection has the
same meaning as a countable family, including the empty family. -/
theorem countableIntersection_iff_countable_set_of_constituents
    {N : Type u} (I : PrintedIdeal N) :
    IsCountableIntersectionOfCountablyGenerated I ↔
      ∃ 𝒞 : Set (PrintedIdeal N), 𝒞.Countable ∧ (∀ J∈𝒞,IsCountablyGenerated J) ∧
        ∀ A,A∈I.carrier ↔ ∀ J∈𝒞,A∈J.carrier := by
  classical
  constructor
  · rintro ⟨J,hG,hInter⟩
    refine ⟨range J,countable_range J,?_,?_⟩
    · rintro _ ⟨n,rfl⟩
      exact hG n
    · intro A
      rw [hInter A]
      exact ⟨fun h _ ⟨n,hn⟩ => hn ▸ h n,fun h n => h (J n) (mem_range_self n)⟩
  · rintro ⟨𝒞,hCount,hG,hInter⟩
    by_cases hNE : 𝒞.Nonempty
    · let _ : Nonempty 𝒞 := hNE.to_subtype
      let _ : Countable 𝒞 := Set.countable_coe_iff.2 hCount
      obtain ⟨f,hf⟩ := exists_surjective_nat 𝒞
      refine ⟨fun n => (f n).val,fun n => hG (f n).val (f n).property,?_⟩
      intro A
      rw [hInter A]
      constructor
      · exact fun h n => h (f n).val (f n).property
      · intro h J hJ
        obtain ⟨n,hn⟩ := hf ⟨J,hJ⟩
        have hA : A∈(f n).val.carrier := h n
        rwa [hn] at hA
    · let J : PrintedIdeal N := boundedOnIdeal (fun _ : N => 0)
      refine ⟨fun _ => J,fun _ => boundedOnIdeal_countablyGenerated _,?_⟩
      intro A
      exact ⟨fun _ _ => ⟨0,fun _ _ => le_rfl⟩,
        fun _ => (hInter A).2 (fun j hj => (hNE ⟨j,hj⟩).elim)⟩

/-- All exact assertions of the original numbered theorem at the
original countably infinite Fréchet scope. Analyticity is used only
for the three-way equivalence, not assumed for the first two clauses. -/
theorem printed_1851_countable_separation
    {N : Type u} [Countable N] [Infinite N] (I : PrintedIdeal N) (hF : IsFrechet I) :
    (IsCountablySeparated I ↔ Nonempty (CantorRepresentation I)) ∧
    (∀ R : CantorRepresentation I, omegaWitnessNumber I = compactCoverNumber.{u} R.P ∧
      IsLeast (compactCoverCardinals.{u} R.P) (compactCoverNumber.{u} R.P)) ∧
    (AnalyticSet (analyticIdealCodes I) →
      (IsCountablySeparated I ↔ omegaWitnessNumber I ≤ ℵ₀) ∧
      (omegaWitnessNumber I ≤ ℵ₀ ↔ IsCountableIntersectionOfCountablyGenerated I) ∧
      (IsCountableIntersectionOfCountablyGenerated I ↔ IsCountablySeparated I)) := by
  refine ⟨printed_1851_countableSeparation_cantor_iff I hF,?_,?_⟩
  · exact fun R => ⟨printed_1851_omegaWitnessNumber_eq_compactCoverNumber R,
      (exact_least_cardinalities_of_cantorRepresentation R).2⟩
  · intro hAnalytic
    have h12 := printed_1851_countablySeparated_implies_m_le_aleph0 I hF hAnalytic
    have h23 := printed_1851_m_le_aleph0_iff_countableIntersection I hF
    have h31 := printed_1851_countableIntersection_implies_countablySeparated I
    exact ⟨⟨h12,fun h => h31 (h23.1 h)⟩,h23,⟨h31,fun h => h23.1 (h12 h)⟩⟩

/-- At the allowed improper ideal the opposite part is actually
empty, and the minimum is 1, not 0. The empty compact itself gives
a genuine one-element cover. No analyticity is needed. -/
theorem printed_1851_improper_same_partition {N : Type u} {I : PrintedIdeal N}
    (hAll : I.carrier=univ) (R : CantorRepresentation I) :
    R.P=∅ ∧ omegaWitnessNumber I=1 := by
  have hUniv : (univ : Set N)∈I.carrier := hAll.symm ▸ mem_univ _
  have hK := (R.ideal_iff univ).1 hUniv
  have hP : R.P=∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hp
    have hpK : p∈accumulation R.e univ := R.full ▸ (show p∈R.H∪R.P from Or.inr hp)
    exact Set.disjoint_left.1 R.disjoint (hK hpK) hp
  exact ⟨hP,by rw [printed_1851_omegaWitnessNumber_eq_compactCoverNumber R,hP,compactCoverNumber_empty]⟩

#print axioms countableIntersection_iff_countable_set_of_constituents
#print axioms printed_1851_countable_separation
#print axioms printed_1851_improper_same_partition

end InvariantsUniversality.Return.CountableSeparation
