import IUGregoryActualFirstGammaClosedWithOneBaireWire
import IUGregoryActualFixedHullSecondGamma
import IUGregoryActualPrintedInjectiveOrderedReads

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.HomogeneousHost InvariantsUniversality.GregoryPairs
open scoped Classical
universe gregoryPrintedRaisedX gregoryPrintedRaisedW

/-- The separate post-hull Γ construction chooses the checked
original unary fragment after b. The proof comes directly from
the actual unary-roster producer, not the first analytic Γ wire. -/
theorem fixedHullProperGamma_of_actual_unary_roster : FixedHullProperGamma :=
  fixed_borel_hull_actual_unary_roster_proper_model

/-- ar:arrow's three clauses with neither Γ input assumed.
The printed universe is the original injective host; the exact
notion of pinned forcing and positive Borel dependence stays the
one in the independent Boolean original-code theorem. -/
theorem printed_firstJump_equivalences_actual
    {X : Type gregoryPrintedRaisedX} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (mF : MeasurableSet {p : X×X | F.r p.1 p.2}) :
    (BorelHostArrow injectiveFirstJumpSetoid F ↔
      PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpGroundPinned F) ∧
    ((PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpGroundPinned F) ↔
      PrintedFirstJumpInclusionAntichain F) :=
  printed_firstJump_equivalences_from_actual_hull_and_proper_pair F mF
    fixedHullProperGamma_of_actual_unary_roster

/-- The printed refinement to simultaneously all countably many
invariant ordered maps into arbitrary standard Borel spaces. No
symmetry assumption or separate Borel homogeneous domain per map. -/
theorem actual_printedFirstJump_arrow_to_all_ordered_reads
    {X : Type gregoryPrintedRaisedX} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (mF : MeasurableSet {p : X×X | F.r p.1 p.2})
    (arrow : BorelHostArrow injectiveFirstJumpSetoid F)
    {I : Type*} [Countable I] {W : I→Type gregoryPrintedRaisedW}
    [∀ i,MeasurableSpace (W i)] [∀ i,StandardBorelSpace (W i)]
    (read : ∀ i,PairApart injectiveFirstJumpSetoid→W i)
    (mRead : ∀ i,Measurable (read i))
    (inv : ∀ i (p r : PairApart injectiveFirstJumpSetoid),
      injectiveFirstJumpSetoid.r p.val.1 r.val.1 →
      injectiveFirstJumpSetoid.r p.val.2 r.val.2 → read i p=read i r) :
    ∃ (K : Set InjectiveFirstJumpList) (g : X→K),
      MeasurableSet K ∧ (∀ x∈K,∀ y,injectiveFirstJumpSetoid.r x y→y∈K) ∧ Measurable g ∧
      (∀ x y,F.r x y↔injectiveFirstJumpSetoid.r (g x).val (g y).val) ∧
      ∀ i (x y u v : K) (h : ¬injectiveFirstJumpSetoid.r x.val y.val)
        (k : ¬injectiveFirstJumpSetoid.r u.val v.val),
        read i ⟨(x.val,y.val),h⟩=read i ⟨(u.val,v.val),k⟩ := by
  have equivalences := printed_firstJump_equivalences_actual F mF
  obtain ⟨q,mq,red,anti⟩ := equivalences.2.mp (equivalences.1.mp arrow)
  exact actual_printedFirstJump_injective_reads_from_antichain F q mq red anti read mRead inv

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.printed_firstJump_equivalences_actual
#print axioms InvariantsUniversality.GregoryFragment.actual_printedFirstJump_arrow_to_all_ordered_reads
