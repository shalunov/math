import IUPrintedFinitePlacementStock
import IUPrintedTraceClassReadoutStock
import IUPrintedForcedTypesLowerStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Order Ordinal MeasureTheory
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

variable {m n : ℕ}
    (M : InstantiatedPrintedIntervalTheorem (m : Ordinal.{u}))
    (N : InstantiatedPrintedIntervalTheorem (n : Ordinal.{u}))
    (put : Fin m→Fin n) (hi : StrictMono put)
local notation "D" => printedDiagramSpec M.schedule
local notation "E" => printedDiagramSpec N.schedule
local notation "P" => printedFinitePlacement M.schedule N.schedule put

include hi in
theorem printedFinitePlacement_lower_roster
    (x y : ActualDiagram M) (r : Fin n) :
    (∀ i,∃ j,vertexEq E (P x) (P y) (printedFiniteRank n r) i j) ↔
    match printedLastLive put r.1 with
    | none => True
    | some q => ∀ i,∃ j,vertexEq D x y (printedFiniteRank m q) i j := by
  have H := forall_congr' (fun i=>exists_congr (fun j=>
    printedFinitePlacement_vertex M.schedule N.schedule put hi x y r i j))
  rw [H]
  unfold printedFinitePlacementMeaning
  cases printedLastLive put r.1 with
  | none => exact iff_of_true (fun i=>⟨i,rfl⟩) trivial
  | some q => rfl

include hi in
theorem printedFinitePlacement_roster
    (x y : ActualDiagram M) (r : Fin n) :
    rosterEq E (P x) (P y) (printedFiniteRank n r) ↔
    match printedLastLive put r.1 with
    | none => True
    | some q => rosterEq D x y (printedFiniteRank m q) := by
  have h := and_congr
    (forall_congr' (fun i=>exists_congr (fun j=>printedFinitePlacement_vertex M.schedule N.schedule put hi x y r i j)))
    (forall_congr' (fun j=>exists_congr (fun i=>printedFinitePlacement_vertex M.schedule N.schedule put hi x y r i j)))
  refine h.trans ?_
  unfold printedFinitePlacementMeaning
  cases printedLastLive put r.1
  · exact iff_of_true ⟨fun i=>⟨i,rfl⟩,fun j=>⟨j,rfl⟩⟩ trivial
  · rfl

include hi in
theorem printedFinitePlacement_reduces
    (x y : ActualDiagram M) :
    ActualPrefix M (m : Ordinal.{u}) x y ↔ ActualPrefix N (n : Ordinal.{u}) (P x) (P y) := by
  constructor
  · intro h k _
    let r := (printedFiniteRankOrderIso n).symm k
    have rk : printedFiniteRank n r=k := (printedFiniteRankOrderIso n).apply_symm_apply k
    rw [←rk,printedFinitePlacement_roster M N put hi]
    cases printedLastLive put r.1 with
    | none => trivial
    | some q => exact h (printedFiniteRank m q) (printedFiniteRank m q).2
  · intro h k _
    let q := (printedFiniteRankOrderIso m).symm k
    have hq : printedFiniteRank m q=k := (printedFiniteRankOrderIso m).apply_symm_apply k
    rw [←hq]
    have Hsub := (printedFinitePlacement_roster M N put hi x y (put q)).mp
      (h (printedFiniteRank n (put q)) (printedFiniteRank n (put q)).2)
    rw [printedLastLive_at_selected put hi q] at Hsub
    exact Hsub

include hi in
/-- Unselected ranks cannot be first differences, and a gap directly
after the first difference cannot carry the bad trace symbol. -/
theorem printedFinitePlacement_only_forced_alphabet
    (x y : ActualDiagram M) (v : PrintedPairSymbols (n : Ordinal.{u}))
    (hP : ActualPrefix N v.1.1.1 (P x) (P y))
    (hR : ¬rosterEq E (P x) (P y) v.1.1)
    (hType : printedPairOriginalType E v.1.1 (P x) (P y)=v.1.2) :
    v∈PrintedForcedAlphabet (range fun q=>printedFiniteRank n (put q)) := by
  let k := v.1.1
  let r := (printedFiniteRankOrderIso n).symm k
  have rk : printedFiniteRank n r=k := (printedFiniteRankOrderIso n).apply_symm_apply k
  have selected : ∃ q,put q=r := by
    by_contra! not
    have gapAt : printedSelectedAt put r.1=none :=
      (printedSelectedAt_none _ _).mpr (fun q e=>not q (Fin.ext e))
    have H := printedFinitePlacement_roster M N put hi x y r
    apply hR
    change rosterEq E (P x) (P y) k
    rw [←rk]
    apply H.mpr
    by_cases h0 : r.1=0
    · rw [h0] at gapAt ⊢
      rw [printedLastLive_zero_gap put gapAt]
      trivial
    · let t : Fin n := ⟨r.1-1,lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
      have eq : t.1+1=r.1 := by change r.1-1+1=r.1; omega
      have lt : (printedFiniteRank n t).1<k.1 := by
        rw [←rk]
        change (t.1 : Ordinal.{u})<(r.1 : Ordinal.{u})
        exact Nat.cast_lt.mpr (by omega)
      have old := (printedFinitePlacement_roster M N put hi x y t).mp (hP (printedFiniteRank n t) lt)
      have skip := printedLastLive_repeats_at_gap put t.1 (eq.symm ▸ gapAt)
      rwa [←eq,skip]
  refine ⟨(by obtain ⟨q,e⟩ := selected; exact ⟨q,(congrArg (printedFiniteRank n) e).trans rk⟩),?_⟩
  intro isBad
  have nex : v.1.1.1+1<(n : Ordinal.{u}) := v.2.resolve_left (fun h=>h isBad)
  have tBound : ((r.1+1 : ℕ) : Ordinal.{u}) < (n : Ordinal.{u}) := by
    have rv : (r.1 : Ordinal.{u})=k.1 := congrArg Subtype.val rk
    change k.1+1<(n : Ordinal.{u}) at nex
    rw [Nat.cast_add,Nat.cast_one,rv]
    exact nex
  let t : Fin n := ⟨r.1+1,Nat.cast_lt.mp tBound⟩
  have et : k.1+1=(printedFiniteRank n t).1 := by
    rw [←rk]
    change (r.1 : Ordinal.{u})+1=((r.1+1 : ℕ) : Ordinal.{u})
    simp
  by_contra! no
  have gapAt : printedSelectedAt put (r.1+1)=none := by
    apply (printedSelectedAt_none _ _).mpr
    intro q hq
    apply no (printedFiniteRank n t)
    · exact ⟨q,congrArg (printedFiniteRank n) (Fin.ext hq)⟩
    · exact et.symm
  have skip := printedLastLive_repeats_at_gap put r.1 gapAt
  have mv (x y : ActualDiagram M) :
      (∀ i,∃ j,vertexEq E (P x) (P y) k i j) →
      ∀ i,∃ j,vertexEq E (P x) (P y) (printedFiniteRank n t) i j := by
    intro h
    have known := (printedFinitePlacement_lower_roster M N put hi x y r).mp (rk.symm ▸ h)
    apply (printedFinitePlacement_lower_roster M N put hi x y t).mpr
    change (match printedLastLive put (r.1+1) with
      | none => True
      | some q => ∀ i,∃ j,vertexEq D x y (printedFiniteRank m q) i j)
    rw [skip]
    exact known
  let l := printedFiniteRank n t
  let C := PrefixClass E k.1 (P y)
  obtain ⟨pa,hlt,es⟩ := shape_at_successor et ((printedDiagramSpec N.schedule).shape l)
  have epa : pa=Option.none := (congrArg parentSpec es).symm.trans (printed_finite_parent_none N.schedule l)
  subst pa
  have hc : Countable (Rank (n : Ordinal.{u})) :=
    (printedFiniteRankOrderIso n).symm.injective.countable
  obtain ⟨f,g,_,_,_hInc,hRows,hInside,hTrace⟩ := printedTraceClass_readout N
    hc k l et hlt none es (fun _ h=>by cases h) (P y)
  have c (z w : C) (h : ∀ i,∃ j,vertexEq E z.1 w.1 k i j)
      (hUpper : ∀ i,∃ j,vertexEq E z.1 w.1 l i j) :
      PrintedPairOriginalNextCovers E k z.1 w.1 := by
    apply (printedPairOriginalNextCovers_iff_actual E k l et hlt none es z.1 w.1).mpr
    intro i
    obtain ⟨j,hj⟩ := hUpper i
    have row := (hRows z w i j).mpr hj
    have trace : range (g z i)=range (g w j)∩range (f z) := by
      rw [←row,inter_eq_left.mpr (hInside z i)]
    exact ⟨j,(hTrace z w i j h).mp trace⟩
  let z : C := ⟨P x,hP⟩
  let w : C := ⟨P y,(prefixEquivalence N.L hc E k.1).refl _⟩
  have ok : ((∀ i,∃ j,vertexEq E (P x) (P y) k i j)→PrintedPairOriginalNextCovers E k (P x) (P y)) ∧
      ((∀ i,∃ j,vertexEq E (P y) (P x) k i j)→PrintedPairOriginalNextCovers E k (P y) (P x)) :=
    ⟨fun h=>c z w h (mv x y h),fun h=>c w z h (mv y x h)⟩
  have bad : printedPairOriginalType E k (P x) (P y)=.bad := hType.trans isBad
  unfold printedPairOriginalType at bad
  dsimp only at bad
  rw [ite_eq_left ok] at bad
  split at bad <;> contradiction

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedFinitePlacement_reduces
#print axioms InvariantsUniversality.Chapter4.Interval.printedFinitePlacement_only_forced_alphabet
