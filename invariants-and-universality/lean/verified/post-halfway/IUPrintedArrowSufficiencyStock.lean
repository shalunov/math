import IUPrintedArrowPlacementSequenceStock
import IUPrintedArrowLiteralSourceStock
import IUPrintedLimitTransferPlacementStock
import IUPrintedPlacingLevelsStock
import IUPrintedTheorem452Stock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open ErasureNames DegreeOrdinal Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
variable {a : Ordinal.{u}} {X : Type v} [MeasurableSpace X]
variable (p : ℕ) (A : DegreeCNF a) (F : X→X→Prop)

def ArrowRawClassification : Prop :=
  ∃ G : X→RawPlacementPresentation (arrowHeight p a),Measurable G ∧
    (∀ x y,F x y↔PlacementEq (G x) (G y)) ∧
    (∀ x y k,PlacementFirstDifference (G x) (G y) k→
      ¬PlacementRosterLe (G x) (G y) k ∧ ¬PlacementRosterLe (G y) (G x) k) ∧
    (arrowExceptional p A→∃ beta : Rank (arrowHeight p a),beta.1=arrowGamma p A ∧
      ∃ schema : ℕ→ℕ→Option (Before beta),SourceUsesTypedPaths schema (range G))

variable (M : InstantiatedPrintedIntervalTheorem a)
local notation "D" => printedDiagramSpec M.schedule
local notation "Pair" => PrintedInequivalentPair D

theorem arrow_symbol_incomparable (z : Pair) (k : Rank a)
    (hPre : Prefix D k.1 z.1.1 z.1.2)
    (hL : ¬RawRosterLe D z.1.1 z.1.2 k) (hR : ¬RawRosterLe D z.1.2 z.1.1 k) :
    printedPairSymbol M.schedule z=⟨(k,.incomparable),Or.inl (by change PrintedPairColorType.incomparable≠PrintedPairColorType.bad; decide)⟩ := by
  have hNe : ¬rosterEq D z.1.1 z.1.2 k := fun h=>hL h.1
  refine (printedPairSymbol_fibre M.schedule z _).mpr ⟨⟨hPre,hNe⟩,?_⟩
  unfold RawRosterLe at hL hR
  simp [printedPairOriginalType,hL,hR]

def ArrowPlacedDiagrams (g : Rank (arrowHeight p a) ↪o Rank a)
    (G : X→RawPlacementPresentation (arrowHeight p a)) : Prop :=
  ∃ f : X→ActualDiagram M,Measurable f ∧
    (∀ x y,PlacementEq (G x) (G y)↔ActualPrefix M a (f x) (f y)) ∧
    ∀ x y r,PlacementFirstDifference (G x) (G y) r→
      ActualPrefix M (g r).1 (f x) (f y) ∧
      (RawRosterLe D (f x) (f y) (g r) ↔ PlacementRosterLe (G x) (G y) r) ∧
      (RawRosterLe D (f y) (f x) (g r) ↔ PlacementRosterLe (G y) (G x) r)

theorem arrowPlacement_realizes (hc : Countable (Rank a))
    (g : Rank (arrowHeight p a) ↪o Rank a) (G : X→RawPlacementPresentation (arrowHeight p a))
    (hG : Measurable G)
    (hExceptional : arrowExceptional p A→∃ beta : Rank (arrowHeight p a),beta.1=arrowGamma p A ∧
      ∃ schema : ℕ→ℕ→Option (Before beta),SourceUsesTypedPaths schema (range G))
    (hRank : ∀ r,(g r).1∈range (Order.succ : Ordinal.{u}→Ordinal.{u}) ∨ r.1=0 ∨
      (arrowExceptional p A ∧ r.1=arrowGamma p A ∧ (g r).1=sums A.exponents)) :
    ArrowPlacedDiagrams p M g G := by
  by_cases he : arrowExceptional p A
  · let _ : Countable (Rank (arrowHeight p a)) := g.injective.countable
    obtain ⟨beta,hBeta,schema,hMode⟩ := hExceptional he
    have hSucc (r : Rank (arrowHeight p a)) (hn : r≠beta) (h0 : 0<r.1) :
        (g r).1∈range (Order.succ : Ordinal.{u}→Ordinal.{u}) := by
      rcases hRank r with h|h|h
      · exact h
      · exact False.elim (h0.ne' h)
      · exact False.elim (hn (Subtype.ext (h.2.1.trans hBeta.symm)))
    let Q := arrowLiteralSource beta schema ∘ G
    have hQ : Measurable Q := (arrowLiteralSource_measurable beta schema).comp hG
    have raw (x : X) :
        interpretedPlacement {beta} (literalSourceToAugmented (arrowLiteralSchema beta schema) {beta} (Q x))=G x :=
      arrowLiteralSource_recovers beta schema hMode (mem_range_self x)
    have leo (x y : X) (r : Rank (arrowHeight p a)) :
        LiteralSourceRosterLe (arrowLiteralSchema beta schema) {beta} (Q x) (Q y) r ↔
          PlacementRosterLe (G x) (G y) r := by
      rw [literalSourceRosterLe_interpreted,raw,raw]
    obtain ⟨f,mf,_,heq,hR⟩ := printed_limit_transfer_placement_4_5_9 M.schedule hc g g.strictMono beta
      (arrowLiteralSchema beta schema) hSucc
    refine ⟨f ∘ Q,mf.comp hQ,fun x y=>?_,?_⟩
    · exact (forall_congr' fun r=>and_congr (leo x y r).symm (leo y x r).symm).trans (heq (Q x) (Q y)).symm
    · intro x y r h
      have hSrc : LiteralSourceFirstDifference (arrowLiteralSchema beta schema) {beta} (Q x) (Q y) r := by
        rw [literalSourceFirstDifference_interpreted,raw,raw]
        exact h
      obtain ⟨hPre,_,hX,hY⟩ := hR (Q x) (Q y) r hSrc
      exact ⟨hPre,hX.trans (leo x y r),hY.trans (leo y x r)⟩
  · have hSucc (r : Rank (arrowHeight p a)) (h0 : 0<r.1) :
        (g r).1∈range (Order.succ : Ordinal.{u}→Ordinal.{u}) := by
      rcases hRank r with h|h|h
      · exact h
      · exact False.elim (h0.ne' h)
      · exact False.elim (he h.1)
    obtain ⟨f,mf,_,hFull,hFirst⟩ := printed_placing_levels_4_5_6 M.schedule hc g g.strictMono hSucc
    refine ⟨f ∘ G,mf.comp hG,fun x y=>(hFull (G x) (G y)).symm,?_⟩
    intro x y r h
    obtain ⟨hPre,_,hx,hy⟩ := hFirst (G x) (G y) r h
    exact ⟨hPre,hx,hy⟩

theorem printed_arrows_sufficient_4_5_10 [StandardBorelSpace X] [Nonempty X]
    (hF : Equivalence F) (bF : MeasurableSet {q : X×X | F q.1 q.2})
    (hc : Countable (Rank a)) (ha : 0<a) (hp : 2≤p)
    (h : ArrowRawClassification p A F) :
    ∀ c : Pair→Fin p,PrintedPairColoringValid M c→PrintedPairRestrictionFor M F 1 c := by
  let _ : Nonempty (Fin p) := ⟨⟨0,by omega⟩⟩
  apply (printed_pair_test_4_5_2 M F hF bF hc ha 1 (by decide) (C:=Fin p)).mpr
  intro q
  let col (r : Rank a) : Fin p := q ⟨(r,.incomparable),Or.inl (by change PrintedPairColorType.incomparable≠PrintedPairColorType.bad; decide)⟩
  obtain ⟨s,g,hg⟩ := arrowPlacement_for_any_coloring p hp A col
  obtain ⟨G,mG,hEq,hInc,hEx⟩ := h
  obtain ⟨f,mF,hFull,hPlacement⟩ := arrowPlacement_realizes p A M hc g G mG hEx (fun r=>(hg r).2)
  have red (x y : X) : F x y↔ActualPrefix M a (f x) (f y) := (hEq x y).trans (hFull x y)
  let B := range (printedPairSymbol M.schedule ∘ printedReductionPair M F f red)
  refine ⟨B,⟨f,mF,red,rfl⟩,{s},by simp,?_⟩
  rintro _ ⟨v,⟨t,rfl⟩,rfl⟩
  let x := t.1.1
  let y := t.1.2
  obtain ⟨r,hr⟩ := placementFirstDifference_exists (fun h'=>t.2 ((hEq x y).mpr h'))
  obtain ⟨pre,hX,hY⟩ := hPlacement x y r hr
  obtain ⟨hx,hy⟩ := hInc x y r hr
  have hSym := arrow_symbol_incomparable M (printedReductionPair M F f red t) (g r)
    pre (fun h=>hx (hX.mp h)) (fun h=>hy (hY.mp h))
  change q (printedPairSymbol M.schedule (printedReductionPair M F f red t))∈({s} : Finset (Fin p))
  rw [hSym,Finset.mem_singleton]
  exact (hg r).1

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printed_arrows_sufficient_4_5_10
