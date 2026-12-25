import IU1853RamseyUnionFailure

open Set Function TopologicalSpace MeasurableSpace

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

attribute [local instance] approximationTopology

theorem TreeRamsey.compl {O : Set Tree} (h : TreeRamsey O) : TreeRamsey Oᶜ := by
  intro n T
  obtain ⟨W,⟨hw,hc⟩|⟨hw,hc⟩⟩ := h n T
  · exact ⟨W,Or.inr ⟨hw,fun S hs hnot => hnot (hc S hs)⟩⟩
  · exact ⟨W,Or.inl ⟨hw,hc⟩⟩

/-- Borel induction in the topology of the actual approximations.
Each failure supplies a bad one-step partition at some finite stem.
This does not assume existence of homogeneous subtrees. -/
theorem front_failure_of_borel {O : Set Tree} (h : @MeasurableSet Tree (borel Tree) O) :
    ¬ TreeRamsey O → FrontFailure := by
  change GenerateMeasurable {s : Set Tree | IsOpen s} O at h
  induction h with
  | basic O ho => exact front_failure_of_open ho
  | empty => exact front_failure_of_open isOpen_empty
  | compl O _ ih => exact fun hbad => ih (fun hr => hbad hr.compl)
  | iUnion X _ ih =>
    intro hbad
    by_cases hgood : ∀ i, TreeRamsey (X i)
    · exact front_failure_of_union hgood hbad
    · obtain ⟨i,hi⟩ := not_forall.1 hgood
      exact ih i hi

#print axioms TreeRamsey.compl
#print axioms front_failure_of_borel

end InvariantsUniversality.Return.CountableSeparation.Milliken
