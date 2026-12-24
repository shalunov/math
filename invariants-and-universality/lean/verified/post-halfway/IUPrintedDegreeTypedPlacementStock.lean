import IUPrintedDegreePlacementSourceStock
import IUPrintedTheorem453Stock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Set Function Order MeasureTheory
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000

private theorem degreePlacement_roster_iff {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (x y : Diagram (printedDiagramSpec S)) (r : Rank a) :
    rosterEq (printedDiagramSpec S) x y r ↔
    RawRosterLe (printedDiagramSpec S) x y r ∧ RawRosterLe (printedDiagramSpec S) y x r := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun j=>?_⟩
    obtain ⟨i,hi⟩ := k j
    exact ⟨i,printedPairVertex_symm S hc r hi⟩
  · rintro ⟨h,k⟩
    refine ⟨h,fun j=>?_⟩
    obtain ⟨i,hi⟩ := k j
    exact ⟨i,printedPairVertex_symm S hc r hi⟩

/-- Typed placement at countable heights, including a nonzero limit in
the range when its source uses actual scheduled paths. It keeps the
whole immediate-successor trace, not just the first-difference rank. -/
theorem printed_degree_typed_placement {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Rank b)) (ha : Countable (Rank a))
    (put : Rank b→Rank a) (hi : StrictMono put)
    (hPath : ∀ q,0<q.1→IsSuccLimit (put q).1→IsSuccLimit q.1) :
    ∃ (f : ActualDiagram M→ActualDiagram N),Measurable f ∧
      ∃ red : ∀ x y,ActualPrefix M b x y↔ActualPrefix N a (f x) (f y),
        range (printedPairSymbol N.schedule ∘ printedReductionPair N (ActualPrefix M b) f red)
          ⊆ PrintedForcedAlphabet (range put) := by
  let _ : Countable (Rank b) := hc
  let D := printedDiagramSpec M.schedule
  let E := printedDiagramSpec N.schedule
  let U := DegreePlacement.fromDiagram D
  let A := DegreePlacement.pathRanks D
  have cPath (q : Rank b) (hq : 0<q.1) (hLim : IsSuccLimit (put q).1) : q∈A := by
    change DegreePlacement.isPath (scheduleShape M.schedule q)
    rw [scheduleShape_limit M.schedule q (hPath q hq hLim)]
    trivial
  let B := printedPlacementAlphabet (γ:=0) N.schedule ha put hi (fun _=>zero_le) A cPath
  let x₀ := diagramDefault E
  have G : goodAnchoring E 0 x₀ := goodAnchoring_of_distinctRawPrefix N.L ha E x₀
    (fun _ h=>False.elim (not_lt_zero h))
  let f := B.place x₀ G ∘ U
  have mf : Measurable f := (B.place_measurable x₀ G).comp (DegreePlacement.fromDiagram_measurable D)
  have cover (x y : ActualDiagram M) (r : Rank a)
      (h : ∀ s : Rank b,(put s).1≤r.1→RawRosterLe D x y s) : RawRosterLe E (f x) (f y) r := by
    apply B.raw_roster_le_of_symbols x₀ G N.L ha (U x) (U y) r
    intro t ht _
    apply (scheduledAlphabet_oneway_iff put _ _ t).2
    intro s hs
    exact (DegreePlacement.fromDiagram_roster D x y s).2 (h s (hs.trans ht))
  have dif (x y : ActualDiagram M) (q : Rank b)
      (pre : Prefix D q.1 x y) (neq : ¬rosterEq D x y q) :
      Prefix E (put q).1 (f x) (f y) ∧ ¬rosterEq E (f x) (f y) (put q) ∧
      (RawRosterLe E (f x) (f y) (put q) ↔ RawRosterLe D x y q) ∧
      (RawRosterLe E (f y) (f x) (put q) ↔ RawRosterLe D y x q) := by
    have inStep (s : Rank b) (h : s.1<q.1) : RawRosterLe D x y s ∧ RawRosterLe D y x s :=
      (degreePlacement_roster_iff M.schedule hc x y s).1 (pre s h)
    have dif' : PlacementFirstDifference (interpretedPlacement A (U x)) (interpretedPlacement A (U y)) q := by
      constructor
      · intro s h
        exact ⟨(DegreePlacement.fromDiagram_roster D x y s).2 (inStep s h).1,
          (DegreePlacement.fromDiagram_roster D y x s).2 (inStep s h).2⟩
      · intro h
        exact neq ((degreePlacement_roster_iff M.schedule hc x y q).2
          ⟨(DegreePlacement.fromDiagram_roster D x y q).1 h.1,
            (DegreePlacement.fromDiagram_roster D y x q).1 h.2⟩)
    have fBefore (r : Rank a) (hr : r.1<(put q).1) (_ : 0≤r.1) :
        B.symbolsLe (U x) (U y) r ∧ B.symbolsLe (U y) (U x) r :=
      scheduledAlphabet_before_first put hi dif' r hr
    obtain ⟨hPre,hx,hy⟩ := B.first_difference_transport x₀ G N.L ha (U x) (U y) (put q)
      zero_le fBefore
    obtain ⟨hX,hY⟩ := scheduledAlphabet_at_first put hi dif'
    have qx : RawRosterLe E (f x) (f y) (put q) ↔ RawRosterLe D x y q :=
      hx.trans (hX.trans (DegreePlacement.fromDiagram_roster D x y q))
    have qy : RawRosterLe E (f y) (f x) (put q) ↔ RawRosterLe D y x q :=
      hy.trans (hY.trans (DegreePlacement.fromDiagram_roster D y x q))
    refine ⟨hPre,fun h=>neq ((degreePlacement_roster_iff M.schedule hc x y q).2 ?_),qx,qy⟩
    have e := (degreePlacement_roster_iff N.schedule ha (f x) (f y) (put q)).1 h
    exact ⟨qx.1 e.1,qy.1 e.2⟩
  have red (x y : ActualDiagram M) : ActualPrefix M b x y↔ActualPrefix N a (f x) (f y) := by
    constructor
    · intro h r _
      have ord (s : Rank b) := (degreePlacement_roster_iff M.schedule hc x y s).1 (h s s.2)
      exact (degreePlacement_roster_iff N.schedule ha (f x) (f y) r).2
        ⟨cover x y r (fun s _=>(ord s).1),cover y x r (fun s _=>(ord s).2)⟩
    · intro h
      by_contra hF
      obtain ⟨q,_,pre,neq⟩ := printedLeastFailedComparisonRank D b x y hF
      exact (dif x y q pre neq).2.1 (h (put q) (put q).2)
  have next (x y : ActualDiagram M) (k : Rank a)
      (hNo : ¬∃ j : Rank a,j∈range put ∧ j.1=k.1+1)
      (hOn : ∀ s : Rank b, (put s).1≤k.1 → RawRosterLe D x y s) :
      PrintedPairOriginalNextCovers E k (f x) (f y) := by
    intro r hr hl pa e i
    have le (s : Rank b) (hs : (put s).1≤r.1) : (put s).1≤k.1 := by
      rcases hs.lt_or_eq with lt | eq
      · exact Order.lt_succ_iff.mp (by rwa [Order.succ_eq_add_one,hr])
      · exact (hNo ⟨put s,mem_range_self s,eq.trans hr.symm⟩).elim
    obtain ⟨j,hj⟩ := cover x y r (fun s hs=>hOn s (le s hs)) i
    exact ⟨j,printedPairRawTrace_of_vertexEq N.schedule ha (f x) (f y) r k hr hl pa e i j hj⟩
  refine ⟨f,mf,red,?_⟩
  rintro v ⟨p,rfl⟩
  let x := p.1.1
  let y := p.1.2
  obtain ⟨q,_,pre,neq⟩ := printedLeastFailedComparisonRank D b x y p.2
  obtain ⟨pPre,pNeq,dx,dy⟩ := dif x y q pre neq
  let k := put q
  let P := printedReductionPair N (ActualPrefix M b) f red p
  have eqK : printedPairFirstDifference N.schedule P = k :=
    (printedPairFirstDifference_eq_iff N.schedule P k).2 ⟨pPre,pNeq⟩
  change (printedPairSymbol N.schedule P).1.1∈range put ∧ _
  have evenK : (printedPairSymbol N.schedule P).1.1=k := eqK
  refine ⟨evenK.symm ▸ mem_range_self q,?_⟩
  intro hBad
  change ∃ j∈range put,j.1=(printedPairSymbol N.schedule P).1.1.1+1
  rw [evenK]
  by_contra hNo
  have hBad' : printedPairOriginalType E k (f x) (f y)=.bad := by
    have h := (printedPairSymbol_fibre N.schedule P (printedPairSymbol N.schedule P)).mp rfl
    rw [evenK] at h
    exact h.2.trans hBad
  have hD₁ (h : RawRosterLe E (f x) (f y) k)
      (s : Rank b) (hs : (put s).1≤k.1) : RawRosterLe D x y s := by
    rcases (hi.le_iff_le.mp hs).lt_or_eq with hL|hE
    · exact (degreePlacement_roster_iff M.schedule hc x y s).1 (pre s hL) |>.1
    · exact hE.symm ▸ dx.1 h
  have hD₂ (h : RawRosterLe E (f y) (f x) k)
      (s : Rank b) (hs : (put s).1≤k.1) : RawRosterLe D y x s := by
    rcases (hi.le_iff_le.mp hs).lt_or_eq with hL|hE
    · exact (degreePlacement_roster_iff M.schedule hc x y s).1 (pre s hL) |>.2
    · exact hE.symm ▸ dy.1 h
  have ok : (RawRosterLe E (f x) (f y) k → PrintedPairOriginalNextCovers E k (f x) (f y)) ∧
      (RawRosterLe E (f y) (f x) k → PrintedPairOriginalNextCovers E k (f y) (f x)) :=
    ⟨fun h=>next x y k hNo (hD₁ h),fun h=>next y x k hNo (hD₂ h)⟩
  unfold RawRosterLe at ok
  unfold printedPairOriginalType at hBad'
  dsimp only at hBad'
  rw [ite_eq_left ok] at hBad'
  split at hBad' <;> contradiction

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printed_degree_typed_placement
