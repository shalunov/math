import IUPrintedPairAddressMarkerMatchingStock
import IUPrintedPairPopulationSemanticLanesStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Equiv Function Ordinal Order Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

theorem printedPairPopulation_oldTag_successor (x z : Diagram D) (r : Rank a)
    (p : Before r) (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (i : ℕ) :
    (Eq.mp (congrArg Shape.Entry e)
      (printedPairAllRankPopulation S x z r (printedPairAllOldSlot S r i)))
      (printedPairAllControlSlot S p.1 0)=true := by
  rw [printedPairAllRankPopulation_old]
  have H (sh : Shape r) (e' : sh=.successor p hs pa) (v : sh.Entry) :
      (Eq.mp (congrArg Shape.Entry e') (printedPairPopulationOldEntry S sh v))
        (printedPairAllControlSlot S p.1 0)=true := by
    subst sh
    have h : ¬∃ j,printedPairAllOldEmbedding S p.1 j=printedPairAllControlSlot S p.1 0 :=
      fun ⟨j,hj⟩=>printedPairAllOldSlot_ne_control S p.1 j 0 hj
    change Function.extend (printedPairAllOldEmbedding S p.1) v
      (fun j=>decide (j=printedPairAllControlSlot S p.1 0)) (printedPairAllControlSlot S p.1 0)=true
    rw [Function.extend_apply' _ _ _ h,decide_eq_true_eq]
  exact H _ e _

theorem printedPairForkGap_leftOld_rightFork (x y : Diagram D) (r : Rank a)
    (i j : ℕ) (hj : printedPairAfterZeroFork S r j)
    (hCtrl : ∀ (t : Rank a) (k l : ℕ),
      vertexEq D x y t (printedPairAllControlSlot S t k) (printedPairAllControlSlot S t l) ↔ k=l)
    (source : ∃ x₀ z₀, x=printedPairAllRankPopulation S x₀ z₀)
    (target : ∃ y₀ w₀, y=printedPairAllRankPopulation S y₀ (printedPairAddressForkAuxiliary S w₀)) :
    ¬vertexEq D x y r (printedPairAllOldSlot S r i) j := by
  obtain ⟨x₀,z₀,rfl⟩ := source
  obtain ⟨y₀,w₀,rfl⟩ := target
  obtain ⟨q,hq⟩ := printedPairAfterZeroFork_only_address_successor S r j hj
  have hl : q<r.1 := by rw [←hq]; exact lt_add_one _
  let s : Rank a := ⟨q,hl.trans r.2⟩
  have hq' : s.1+1=r.1 := hq
  obtain ⟨pa,hlt,e⟩ := shape_at_successor hq' ((printedDiagramSpec S).shape r)
  let p : Before r := ⟨s,hlt⟩
  let X := printedPairAllRankPopulation S x₀ z₀
  let Y := printedPairAllRankPopulation S y₀ (printedPairAddressForkAuxiliary S w₀)
  have H (c : Shape r) (e' : c=.successor p hq' pa) (f g : c.Entry) :
      shapeEq c (fun u=>vertexEq D X Y u.1) f g (printedPairAllOldSlot S r i) j →
        neighborEq (vertexEq D X Y s) (Eq.mp (congrArg Shape.Entry e') f) (Eq.mp (congrArg Shape.Entry e') g) := by
    subst c
    exact And.left
  intro h
  have hh := H _ e _ _ ((vertexEq_unfold D X Y r _ _).mp h)
  have old := printedPairPopulation_oldTag_successor S x₀ z₀ r p hq' pa e i
  have nxt := printedPairPopulation_forkSuccessor S y₀ w₀ r p hq' pa e j hj
  obtain ⟨k,hk,he⟩ := hh.1 (printedPairAllControlSlot S s 0) old
  change (Eq.mp (congrArg Shape.Entry e) (Y r j)) k=true at hk
  rw [show Y r j=printedPairAllRankPopulation S y₀ (printedPairAddressForkAuxiliary S w₀) r j from rfl,
    nxt,decide_eq_true_eq] at hk
  rw [hk] at he
  exact (by decide : (0 : ℕ)≠1) ((hCtrl _ _ _).mp he)

/-- The three literal limit lanes are the old paths, the original
finite-prefix marker catalogue, and fixed controls. Only the
unreserved non-fork successor auxiliary tape is still free. -/
def printedPairFullyMarked (x z : Diagram D) : Diagram D :=
  printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z)

theorem printedPairFullyMarked_marker_has_mate
    (x y z w : Diagram D) (r : Rank a) (hr : IsSuccLimit r.1)
    (hPrefix : Prefix D r.1 x y) (p : PrintedPairFiniteWord) :
    ∃ q : PrintedPairFiniteWord,q.1=p.1 ∧
      vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w) r
        (printedPairLimitMarkerSlot p) (printedPairLimitMarkerSlot q) := by
  have A (t : Rank a) := printedPairAllRankPopulation_value_lanes S x y
    (printedPairAddressForkAuxiliary S z) (printedPairAddressForkAuxiliary S w) t
  exact printedPairAddressMarker_has_mate_of_prefix S x y z w r hr hPrefix p
    (fun t i j=>(A t).old i j) (fun t=>((A t).control 1 1).mpr rfl)

theorem printedPairFullyMarked_marker_rungs
    (x y z w : Diagram D) (r : Rank a) (hr : IsSuccLimit r.1)
    (p q : PrintedPairFiniteWord) :
    vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w)
      r (printedPairLimitMarkerSlot p) (printedPairLimitMarkerSlot q) ↔
    ∀ n, vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w)
      (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) (printedPairAddressMarkerPath p))
      (prefixRead n (S.words r n) (printedPairAddressMarkerPath q)) := by
  let X := printedPairFullyMarked S x z
  let Y := printedPairFullyMarked S y w
  rw [vertexEq_unfold]
  have e := scheduleShape_limit S r hr
  have cast (c : Shape r) (hc : c=.limit hr (scheduleLadder L r hr) (S.words r)) (f g : c.Entry) :
      shapeEq c (fun t=>vertexEq D X Y t.1) f g (printedPairLimitMarkerSlot p) (printedPairLimitMarkerSlot q) ↔
        ∀ n,vertexEq D X Y (scheduleLadder L r hr n).1
          (prefixRead n (S.words r n) (Eq.mp (congrArg Shape.Entry hc) f))
          (prefixRead n (S.words r n) (Eq.mp (congrArg Shape.Entry hc) g)) := by
    subst c
    rfl
  rw [cast _ e]
  have hp := printedPairAllRankPopulation_marker_limit S x (printedPairAddressForkAuxiliary S z) r hr p
  have hq := printedPairAllRankPopulation_marker_limit S y (printedPairAddressForkAuxiliary S w) r hr q
  change Eq.mp (congrArg Shape.Entry e) (X r (printedPairLimitMarkerSlot p))=_ at hp
  change Eq.mp (congrArg Shape.Entry e) (Y r (printedPairLimitMarkerSlot q))=_ at hq
  rw [hp,hq]

private theorem printedPairVertex_flip (hc : Countable (Rank a))
    (x y : Diagram D) (r : Rank a) (i j : ℕ) :
    vertexEq D x y r i j→vertexEq D y x r j i := fun h=>
  (alphabetNameEq_actual D y x r j i).mp
    (alphabetNameEq_symm D L hc ((alphabetNameEq_actual D x y r i j).mpr h))

theorem printedPairFullyMarked_marker_depth (hc : Countable (Rank a))
    (x y z w : Diagram D) (r : Rank a) (hr : IsSuccLimit r.1)
    (p q : PrintedPairFiniteWord)
    (h : vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w)
      r (printedPairLimitMarkerSlot p) (printedPairLimitMarkerSlot q)) : p.1=q.1 := by
  have hNo (x y z w : Diagram D) (p q : PrintedPairFiniteWord) (hL : p.1<q.1)
      (h : vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w)
        r (printedPairLimitMarkerSlot p) (printedPairLimitMarkerSlot q)) : False := by
    let n := p.1+1
    let t := (scheduleLadder L r hr n).1
    let X := printedPairFullyMarked S x z
    let Y := printedPairFullyMarked S y w
    have hLt : n<q.1+1 := Nat.succ_lt_succ hL
    have hi := printedPairAfterZeroFork_on_marker_rung S r hr n p le_rfl
    have H := (printedPairFullyMarked_marker_rungs S x y z w r hr p q).mp h n
    rw [printedPairAddressMarkerStemRaw_read S r hr q n hLt] at H
    have e := printedPairVertex_flip S hc X Y t _ _ H
    exact printedPairForkGap_leftOld_rightFork S Y X t _ _ hi
      (fun a k l=>(printedPairAllRankPopulation_value_lanes S y x
        (printedPairAddressForkAuxiliary S w) (printedPairAddressForkAuxiliary S z) a).control k l)
      ⟨y,printedPairAddressForkAuxiliary S w,rfl⟩ ⟨x,z,rfl⟩ e
  rcases lt_trichotomy p.1 q.1 with hL|he|hR
  · exact (hNo x y z w p q hL h).elim
  · exact he
  · exact (hNo y x w z q p hR (printedPairVertex_flip S hc _ _ r _ _ h)).elim

/-- Unconditional marker internal comparison in the actual
population. No arbitrary controlling relation or cutoff input. -/
theorem printedPairFullyMarked_marker_eq (hc : Countable (Rank a))
    (x y z w : Diagram D) (r : Rank a) (hr : IsSuccLimit r.1) (p q : PrintedPairFiniteWord) :
    vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w)
      r (printedPairLimitMarkerSlot p) (printedPairLimitMarkerSlot q) ↔
      ∃ hDepth : p.1=q.1,∀ n (hn : n<p.1+1),
        vertexEq D x y (scheduleLadder L r hr n).1
          (printedPairAddressMarkerStemRaw S r p n hn)
          (printedPairAddressMarkerStemRaw S r q n (by simpa only [hDepth] using hn)) := by
  have A (t : Rank a) := printedPairAllRankPopulation_value_lanes S x y
    (printedPairAddressForkAuxiliary S z) (printedPairAddressForkAuxiliary S w) t
  have E (e : p.1=q.1) := printedPairAddressMarker_sameDepth_iff S x y z w r hr p q e
    (fun t i j=>(A t).old i j) (fun t=>((A t).control 1 1).mpr rfl)
  exact ⟨fun h=>let e := printedPairFullyMarked_marker_depth S hc x y z w r hr p q h; ⟨e,(E e).mp h⟩,
    fun ⟨e,h⟩=>(E e).mpr h⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairForkGap_leftOld_rightFork

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFullyMarked_marker_eq
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFullyMarked_marker_has_mate
