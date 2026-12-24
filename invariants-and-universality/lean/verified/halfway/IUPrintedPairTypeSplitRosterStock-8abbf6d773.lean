import IUHeadlineFiberCanonizationClosedStock

universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function
open scoped Classical
noncomputable section

/-- At the first difference, the complete left alphabet has a mate
exactly when the actual left roster is contained in the right roster.
All older recursive marker names already have mates. -/
theorem printedLeftAlphabet_mates_iff_roster_subset
    {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D) (k : Rank a)
    (hP : Prefix D k.1 x y) :
    (∀ p : PrintedAlphabetName D k, ∃ q, AlphabetNameEq D x y p q) ↔
      (∀ i,∃ j,vertexEq D x y k i j) := by
  constructor
  · intro h i
    obtain ⟨q,hq⟩ := h (.actual k i)
    cases q with
    | actual _ j => exact ⟨j,(alphabetNameEq_actual D x y k i j).mp hq⟩
    | dummy _ => exact (show False from hq.2.2).elim
    | marker hw q => have hn := hq.1; simp [PrintedAlphabetName.code] at hn
  · intro h p
    cases p with
    | actual _ i =>
      obtain ⟨j,hj⟩ := h i
      exact ⟨.actual k j,(alphabetNameEq_actual D x y k i j).mpr hj⟩
    | dummy _ => exact ⟨.dummy k,⟨rfl,rfl,trivial⟩⟩
    | marker hw p =>
      obtain ⟨q,hq⟩ := printedNameCounterpart_below_prefix D hP (printedAllowsMarker_lt D hw) p
      exact ⟨.marker hw q,(alphabetNameEq_marker_iff D x y hw hw p q).mpr hq⟩

theorem printedPhysicalSplitPrivate_false_eq_iff_roster_subset
    {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D) (k : Rank a)
    (hP : Prefix D k.1 x y) :
    printedPhysicalSplitPrivate D x y k false = false ↔
      (∀ i,∃ j,vertexEq D x y k i j) := by
  change decide (∃ q : PrintedAlphabetName D k, q∉PrintedSharedNamesLeft D x y k)=false ↔ _
  rw [decide_eq_false_iff_not,not_exists]
  simp only [not_not]
  exact printedLeftAlphabet_mates_iff_roster_subset D x y k hP

theorem printedPhysicalSplitPrivate_true_eq_iff_roster_subset
    {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (x y : Diagram D) (k : Rank a) (hP : Prefix D k.1 x y) :
    printedPhysicalSplitPrivate D x y k true = false ↔
      (∀ j,∃ i,vertexEq D x y k i j) := by
  have h := printedPhysicalSplitPrivate_false_eq_iff_roster_subset D y x k
    ((prefixEquivalence L hc D k.1).symm hP)
  refine h.trans ⟨?_,?_⟩
  · intro hs j
    obtain ⟨i,e⟩ := hs j
    exact ⟨i,(alphabetNameEq_actual D x y k i j).mp
      (alphabetNameEq_symm D L hc ((alphabetNameEq_actual D y x k j i).mpr e))⟩
  · intro hs j
    obtain ⟨i,e⟩ := hs j
    exact ⟨i,(alphabetNameEq_actual D y x k j i).mp
      (alphabetNameEq_symm D L hc ((alphabetNameEq_actual D x y k i j).mpr e))⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedLeftAlphabet_mates_iff_roster_subset
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalSplitPrivate_false_eq_iff_roster_subset
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalSplitPrivate_true_eq_iff_roster_subset
