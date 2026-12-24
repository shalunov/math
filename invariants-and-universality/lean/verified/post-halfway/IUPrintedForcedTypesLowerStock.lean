import IUPrintedForcedTypesBadStock
import IUPrintedForcedTypesIncomparabilityStock
import IUPrintedTheorem452Stock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal MeasureTheory
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Literal symbols L(T): I and G at each active level, B only at adjacent
active levels. The ambient symbol type already excludes terminal B. -/
def PrintedForcedAlphabet {a : Ordinal.{u}} (T : Set (Rank a)) : Set (PrintedPairSymbols a) :=
  {v | v.1.1∈T ∧ (v.1.2=.bad → ∃ r∈T,r.1=v.1.1.1+1)}

private theorem printedForcedSymbol_mem_reduction_range {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (f : ActualDiagram M→ActualDiagram N)
    (red : ∀ x y,ActualPrefix M b x y↔ActualPrefix N a (f x) (f y))
    (v : PrintedPairSymbols a) (x y : ActualDiagram M)
    (hP : ActualPrefix N v.1.1.1 (f x) (f y))
    (hR : ¬rosterEq (printedDiagramSpec N.schedule) (f x) (f y) v.1.1)
    (hType : printedPairOriginalType (printedDiagramSpec N.schedule) v.1.1 (f x) (f y)=v.1.2) :
    v∈range (printedPairSymbol N.schedule ∘ printedReductionPair N (ActualPrefix M b) f red) := by
  let p : {p : ActualDiagram M×ActualDiagram M // ¬ActualPrefix M b p.1 p.2} :=
    ⟨(x,y),fun h=>hR ((red x y).mp h v.1.1 v.1.1.2)⟩
  exact ⟨p,(printedPairSymbol_fibre N.schedule _ v).mpr ⟨⟨hP,hR⟩,hType⟩⟩

/-- The all-height forced inclusion, the first clause of Theorem 4.5.3.
The finite sharp-attainment clause is separate. -/
theorem printed_forced_types_4_5_3_lower {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Rank b)) (ha : Countable (Rank a)) (hb : 0<b)
    (f : ActualDiagram M→ActualDiagram N) (mf : Measurable f)
    (red : ∀ x y,ActualPrefix M b x y↔ActualPrefix N a (f x) (f y)) :
    ∃ T : Set (Rank a),Nonempty (T ≃o Rank b) ∧
      PrintedForcedAlphabet T ⊆
        range (printedPairSymbol N.schedule ∘ printedReductionPair N (ActualPrefix M b) f red) := by
  obtain ⟨g,J,mg,eg,read⟩ := printedForcedTypes_actual_cut_vector M N hc ha hb f mf red
  let F := f ∘ g
  have mF : Measurable F := mf.comp mg
  have rf (x y : ActualDiagram M) : ActualPrefix M b x y ↔ ActualPrefix N a (F x) (F y) :=
    (eg x y).trans (red _ _)
  let T : Set (Rank a) := {k | J.cut (printedBeforeLevel k)<J.cut (printedAfterLevel k)}
  refine ⟨T,⟨J.activeOrderIso⟩,?_⟩
  intro v hv
  let r : J.Active := ⟨v.1.1,hv.1⟩
  have join (x y : ActualDiagram M) (hP : ActualPrefix N v.1.1.1 (F x) (F y))
      (hR : ¬rosterEq (printedDiagramSpec N.schedule) (F x) (F y) v.1.1)
      (hp : printedPairOriginalType (printedDiagramSpec N.schedule) v.1.1 (F x) (F y)=v.1.2) :
      v∈range (printedPairSymbol N.schedule ∘ printedReductionPair N (ActualPrefix M b) f red) :=
    printedForcedSymbol_mem_reduction_range M N f red v (g x) (g y) hP hR hp
  cases he : v.1.2 with
  | incomparable =>
    obtain ⟨x,y,hp,hr,he'⟩ := printedForcedTypes_incomparable_at_active M N hc ha F mF J read r
    exact join x y hp hr (he'.trans he.symm)
  | good =>
    obtain ⟨x,y,h⟩ := printedForcedTypes_good_at_active M N hc ha F mF rf J read r
    obtain ⟨hp,hr,he'⟩ := h.firstDifference M N ha F
    exact join x y hp hr (he'.trans he.symm)
  | bad =>
    obtain ⟨k,hk,e⟩ := hv.2 he
    let t : J.Active := ⟨k,hk⟩
    obtain ⟨x,y,h⟩ := printedForcedTypes_good_at_active M N hc ha F mF rf J read r
    obtain ⟨z,hp,hr,he'⟩ :=
      printedForcedTypes_bad_at_consecutive_active M N hc ha F mF J read r t e.symm x y h
    exact join z y hp hr (he'.trans he.symm)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printed_forced_types_4_5_3_lower
