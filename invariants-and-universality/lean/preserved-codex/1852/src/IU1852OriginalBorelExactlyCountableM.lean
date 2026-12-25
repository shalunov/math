import IU1851PrintedCountableSeparation

open Set Function MeasureTheory TopologicalSpace
open scoped Topology Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

universe u

section Borel

variable {N : Type u} [Countable N]

theorem isClosed_bitSubset_subset (A : Set N) :
    IsClosed {a : N→Bool | bitSubset a⊆A} := by
  classical
  have e : {a : N→Bool | bitSubset a⊆A} =
      ⋂ i : {i : N // i∉A}, {a | a i.val=false} := by
    ext a
    constructor
    · intro ha
      apply mem_iInter.2
      intro i
      exact Bool.eq_false_of_not_eq_true (fun h => i.property (ha h))
    · intro h
      intro i hi
      by_contra hn
      have h0 : a i=false := mem_iInter.1 h (⟨i,hn⟩ : {i : N // i∉A})
      have h1 : a i=true := hi
      rw [h0] at h1
      contradiction
  rw [e]
  exact isClosed_iInter fun i =>
    (isClosed_discrete ({false} : Set Bool)).preimage (continuous_apply (A := fun _ : N => Bool) i.val)

theorem measurableSet_codes_of_countablyGenerated {J : PrintedIdeal N}
    (hJ : IsCountablyGenerated J) : MeasurableSet (analyticIdealCodes J) := by
  obtain ⟨C,_,hC⟩ := hJ
  have e : analyticIdealCodes J = ⋃ n : ℕ,{a : N→Bool | bitSubset a⊆C n} := by
    ext a
    exact (hC (bitSubset a)).trans (by simp only [mem_iUnion,mem_ofPred_eq])
  rw [e]
  exact MeasurableSet.iUnion fun n => (isClosed_bitSubset_subset (C n)).measurableSet

theorem measurableSet_codes_of_countableIntersection {I : PrintedIdeal N}
    (hI : IsCountableIntersectionOfCountablyGenerated I) :
    MeasurableSet (analyticIdealCodes I) := by
  obtain ⟨J,hG,hInter⟩ := hI
  have e : analyticIdealCodes I = ⋂ n,analyticIdealCodes (J n) := by
    ext a
    rw [mem_iInter]
    exact hInter (bitSubset a)
  rw [e]
  exact MeasurableSet.iInter fun n => measurableSet_codes_of_countablyGenerated (hG n)

theorem printed_1852_borel_iff_countable_m [Infinite N] (I : PrintedIdeal N)
    (hFrechet : IsFrechet I) (hSep : IsCountablySeparated I) :
    MeasurableSet (analyticIdealCodes I) ↔ omegaWitnessNumber I≤ℵ₀ := by
  constructor
  · intro h
    have : PolishSpace (N → Bool) := by constructor
    exact printed_1851_countablySeparated_implies_m_le_aleph0 I hFrechet h.analyticSet hSep
  · intro h
    exact measurableSet_codes_of_countableIntersection
      ((printed_1851_m_le_aleph0_iff_countableIntersection I hFrechet).1 h)

theorem printed_1852_borel_iff_actualP_countable_compact_cover [Infinite N] (I : PrintedIdeal N)
    (hFrechet : IsFrechet I) (R : CantorRepresentation I) :
    MeasurableSet (analyticIdealCodes I) ↔
      ∃ C : Set (Set Cantor), CompactCoverOf R.P C ∧ C.Countable := by
  rw [printed_1852_borel_iff_countable_m I hFrechet (countablySeparated_of_cantorRepresentation I R),
    printed_1851_omegaWitnessNumber_eq_compactCoverNumber R]
  constructor
  · intro h
    obtain ⟨C,hC,hEq⟩ := (exact_least_cardinalities_of_cantorRepresentation R).2.1
    exact ⟨C,hC,Cardinal.le_aleph0_iff_set_countable.1
      (Cardinal.lift_le_aleph0.1 (hEq.trans_le h))⟩
  · rintro ⟨C,hC,hCount⟩
    have hM : Cardinal.lift.{u} (Cardinal.mk ↑C)∈compactCoverCardinals.{u} R.P := ⟨C,hC,rfl⟩
    exact (csInf_le' hM).trans
      (Cardinal.lift_le_aleph0.2 (Cardinal.le_aleph0_iff_set_countable.2 hCount))

end Borel

theorem compactCoverNumber_eq_one_of_isCompact {P : Set Cantor} (hP : IsCompact P) :
    compactCoverNumber.{u} P=1 := by
  have hC : CompactCoverOf P ({P} : Set (Set Cantor)) := by
    refine ⟨⟨P,mem_singleton P⟩,?_,?_⟩
    · intro F hF
      have hEq : F=P := mem_singleton_iff.1 hF
      rw [hEq]
      exact ⟨hP,subset_rfl⟩
    · exact fun p hp => mem_iUnion.2 ⟨P,mem_iUnion.2 ⟨mem_singleton P,hp⟩⟩
  have hS : Cardinal.lift.{u} (Cardinal.mk ↑({P} : Set (Set Cantor)))∈
      compactCoverCardinals.{u} P := ⟨{P},hC,rfl⟩
  have hNonempty : (compactCoverCardinals.{u} P).Nonempty := ⟨_,hS⟩
  apply le_antisymm
  · simpa only [compactCoverNumber,Cardinal.mk_singleton,Cardinal.lift_one] using (csInf_le' hS)
  · obtain ⟨C,hCover,hRead⟩ := csInf_mem hNonempty
    let _ : Nonempty C := hCover.1.to_subtype
    have hBound : 1 ≤ Cardinal.mk ↑C := Cardinal.one_le_iff_ne_zero.2 (Cardinal.mk_ne_zero _)
    exact ((by simpa only [Cardinal.lift_one] using Cardinal.lift_le.2 hBound :
      1≤Cardinal.lift.{u} (Cardinal.mk ↑C))).trans_eq hRead

theorem printed_1852_countable_cases {N : Type u} {I : PrintedIdeal N} (R : CantorRepresentation I)
    (h : omegaWitnessNumber I≤ℵ₀) : omegaWitnessNumber I=1 ∨ omegaWitnessNumber I=ℵ₀ := by
  classical
  by_cases hEq : omegaWitnessNumber I=ℵ₀
  · exact Or.inr hEq
  · have hLt : omegaWitnessNumber I<ℵ₀ := lt_of_le_of_ne h hEq
    rw [printed_1851_omegaWitnessNumber_eq_compactCoverNumber R] at hLt
    obtain ⟨C,hC,hRead⟩ := (exact_least_cardinalities_of_cantorRepresentation R).2.1
    have hCard : Cardinal.lift.{u} (Cardinal.mk ↑C)<(ℵ₀ : Cardinal.{u}) := hRead.trans_lt hLt
    have hFin : C.Finite := Set.finite_coe_iff.1
      (Cardinal.lt_aleph0_iff_finite.1 (Cardinal.lift_lt_aleph0.1 hCard))
    have e : (⋃ F∈C,F)=R.P :=
      Set.Subset.antisymm (fun p hp => by
        obtain ⟨F,hF⟩ := mem_iUnion.1 hp
        obtain ⟨hFC,hpF⟩ := mem_iUnion.1 hF
        exact (hC.2.1 F hFC).2 hpF) hC.2.2
    have hCompact : IsCompact R.P :=
      e ▸ (hFin.isCompact_biUnion (fun F hF => (hC.2.1 F hF).1))
    exact Or.inl ((printed_1851_omegaWitnessNumber_eq_compactCoverNumber R).trans
      (compactCoverNumber_eq_one_of_isCompact hCompact))

#print axioms printed_1852_borel_iff_actualP_countable_compact_cover
#print axioms printed_1852_countable_cases

end InvariantsUniversality.Return.CountableSeparation
