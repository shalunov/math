import IUPrintedComparableBoundaryStock
import IUPrintedTheorem455Stock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 4300000
variable {b : Ordinal.{u}} [Countable (Rank b)]

/-- At an actual first difference, S is exactly the incomparable branch;
outside S at least one direction of inclusion holds. -/
def ComparableDifferencePattern (H : Set (RawPlacementPresentation b)) (S : Set (Rank b)) : Prop :=
  ∀ x∈H,∀ y∈H,∀ (r : Rank b), PlacementFirstDifference x y r →
    (r ∈ S → ¬PlacementRosterLe x y r ∧ ¬PlacementRosterLe y x r) ∧
    (r ∉ S → PlacementRosterLe x y r ∨ PlacementRosterLe y x r)

structure PrintedComparableDifferencesConclusion (H : Set (RawPlacementPresentation b))
    (S : Set (Rank b)) : Prop where
  smooth_if_empty : S=∅→
    ∃ f : RawPlacementPresentation b→Cantor.carrier,Measurable f ∧
      ∀ x∈H,∀ y∈H,PlacementEq x y ↔ f x=f y
  incomparable_compression_if_nonempty : S.Nonempty→
    ∃ F : RawPlacementPresentation b→RawPlacementPresentation (retainedOrderType S), Measurable F ∧
      (∀ x,ExtensionalRecordBits (F x)) ∧
      (∀ x∈H,∀ y∈H,PlacementEq x y ↔ PlacementEq (F x) (F y)) ∧
      (∀ x∈H,∀ y∈H,∀ t : Rank (retainedOrderType S),PlacementFirstDifference (F x) (F y) t→
        ¬PlacementRosterLe (F x) (F y) t ∧ ¬PlacementRosterLe (F y) (F x) t)

/-- Compression of comparable differences (tf:xor). The empty selection
is smooth; any nonempty selection gives actual saturated record
presentations at its order type, with only incomparable first differences. -/
theorem printed_compression_comparable_differences_4_5_8
    (H : Set (RawPlacementPresentation b)) (S : Set (Rank b)) (hH : AnalyticSet H)
    (hPattern : ComparableDifferencePattern H S) :
    PrintedComparableDifferencesConclusion H S := by
  constructor
  · intro e
    exact comparableDifferences_empty_smooth hH (fun x hx y hy r hr=>
      (hPattern x hx y hy r hr).2 (by simp [e]))
  · rintro ⟨r₀,hr₀⟩
    let : Nonempty (NameFlagDescription b) := ⟨⟨r₀,0,[],.nil⟩⟩
    let e := retainedRankIso S
    let : Countable (Rank (retainedOrderType S)) := e.symm.injective.countable
    have hRank : (e ⟨r₀,hr₀⟩).1<retainedOrderType S := (e ⟨r₀,hr₀⟩).2
    have hc : 0<retainedOrderType S := zero_le.trans_lt hRank
    let D : ErasureReaders H S := fun r hr=> (omittedReader_of_chain hH
      (fixedPrefixChain_of_comparable H r (fun x hx y hy hr' =>
        (hPattern x hx y hy r hr').2 hr))).some
    let K := nameDecoration e D
    let F := saturatedRaw ∘ decoratedRaw K
    have hF : Measurable F := saturatedRaw_measurable.comp (nameDecoration_measurable e D)
    have boundary {x y : RawPlacementPresentation b} (hx : x∈H) (hy : y∈H)
        (h : ¬PlacementEq x y) : ∃ t,DecorationBoundary K x y t := by
      obtain ⟨r,hr⟩ := placementFirstDifference_exists h
      exact nameDecoration_boundary e D hx hy hr (hPattern x hx y hy r hr).1 hc
    have hEq {x y : RawPlacementPresentation b} (hx : x∈H) (hy : y∈H) :
        PlacementEq x y ↔ PlacementEq (F x) (F y) := by
      rw [show PlacementEq (F x) (F y) ↔ PlacementEq (decoratedRaw K x) (decoratedRaw K y) from
        placementEq_saturated _ _]
      refine ⟨nameDecoration_preserves e D hx hy,fun hh=>?_⟩
      by_contra h
      obtain ⟨t,ht⟩ := boundary hx hy h
      exact ht.2.1 (hh t).1
    refine ⟨F,hF,fun x=>saturatedRaw_extensionalBits (decoratedRaw K x),fun x hx y hy=>hEq hx hy,?_⟩
    intro x hx y hy t hT
    have hNE : ¬PlacementEq x y := fun h=>hT.2 ((hEq hx hy).mp h t)
    obtain ⟨q,hq⟩ := boundary hx hy hNE
    have h := decorated_incomparable_first K x y q (nameDecoration_stable e D hx)
      (nameDecoration_stable e D hy) hq.1 hq.2 t ((firstDifference_saturated _ _ t).mp hT)
    exact ⟨fun hL=>h.1 ((rosterLe_saturated _ _ t).mp hL),
      fun hL=>h.2 ((rosterLe_saturated _ _ t).mp hL)⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.printed_compression_comparable_differences_4_5_8
