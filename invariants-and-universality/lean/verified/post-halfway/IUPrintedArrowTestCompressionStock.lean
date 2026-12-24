import IUPrintedArrowCanonicalTestStock
import IUPrintedTheorem459CompressionStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open ErasureNames Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
variable {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
variable [Countable (Rank a)] {X : Type v} [MeasurableSpace X] [StandardBorelSpace X]
local notation "D" => printedDiagramSpec M.schedule
local notation "Pair" => PrintedInequivalentPair D

def ArrowLocalCompression {p : ℕ} (part : Rank a→Fin p) (F : X→X→Prop) : Prop :=
  ∃ (s : Fin p) (G : X→RawPlacementPresentation a),Measurable G ∧
    (∀ x y,F x y↔PlacementEq (G x) (G y)) ∧
    PrintedComparableDifferencesConclusion (range G) {r | part r=s} ∧
    ∀ lam : Rank a,part lam=s→IsSuccLimit lam.1→TransferCofinal {r | part r=s} lam→
      PrintedLimitTransferCompressionConclusion (range G) {r | part r=s} lam

theorem arrow_explicit_test_compresses (F : X→X→Prop) {p : ℕ} (hp : 2≤p) (part : Rank a→Fin p)
    (h : PrintedPairRestrictionFor M F 1 (arrowCanonicalActualColor M (by omega) part)) :
    ArrowLocalCompression part F := by
  let _ : PolishSpace (ActualDiagram M) := diagramPolish D
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel inferInstance M
  let zero : Fin p := ⟨0,by omega⟩
  obtain ⟨B,_,⟨f,mf,hB,hred⟩,T,hT,hColors⟩ := h
  let G := arrowReadRaw M ∘ f
  have hG : Measurable G := (arrowReadRaw_measurable M).comp mf
  have hAnalytic : AnalyticSet (range G) := by
    simpa only [image_univ] using MeasurableSet.univ.analyticSet_image hG
  have hRed (x y) : F x y↔PlacementEq (G x) (G y) :=
    (hred x y).trans (arrowReadRaw_eq M (f x) (f y))
  have hc : ∃ s : Fin p, ∀ z : Pair,z.1.1∈range f→z.1.2∈range f→
      arrowCanonicalActualColor M (by omega) part z=s := by
    by_cases hNE : T.Nonempty
    · obtain ⟨s,hs⟩ := hNE
      refine ⟨s,fun z hx hy=>?_⟩
      have hz := hColors z (hB hx) (hB hy)
      have key : ↑T ⊆ ({s} : Set (Fin p)) := by
        intro t ht
        by_contra hn
        have hts : t≠s := hn
        have hP : ({t,s} : Finset (Fin p))⊆T := by
          intro y hy
          simp only [Finset.mem_insert,Finset.mem_singleton] at hy
          exact hy.elim (fun h=>h.symm ▸ ht) (fun h=>h.symm ▸ hs)
        have hh := Finset.card_le_card hP
        simp [hts] at hh
        omega
      exact key hz
    · refine ⟨zero,fun z hx hy=>?_⟩
      exact False.elim (hNE ⟨_,hColors z (hB hx) (hB hy)⟩)
  obtain ⟨s,hs⟩ := hc
  have eq : arrowReadRaw M '' range f=range G := by
    change arrowReadRaw M '' range f=range (arrowReadRaw M ∘ f)
    rw [range_comp]
  have hPat := arrowColor_classifies_firsts M hp part s (range f) hs
  rw [eq] at hPat
  refine ⟨s,G,hG,hRed,printed_compression_comparable_differences_4_5_8 _ _ hAnalytic hPat,?_⟩
  intro lam hS hLim hCof
  obtain ⟨schema,hPath⟩ := arrowReadRaw_usesPaths M lam hLim
  have hPathG : SourceUsesTypedPaths schema (range G) :=
    fun x hx i=>hPath x (by rcases hx with ⟨t,rfl⟩; exact ⟨f t,rfl⟩) i
  exact printed_limit_transfer_compression_4_5_9 _ _ hAnalytic hPat lam hS hLim hCof schema hPathG

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.arrow_explicit_test_compresses
