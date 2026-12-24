import IUPrintedPairAddressMarkerUnconditionalStock
import IUPrintedPairLimitTraceRowsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Equiv Function Ordinal Order Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

def printedPairMarkerOfPath (p : ℕ→ℕ) (n : ℕ) : PrintedPairFiniteWord :=
  ⟨n,fun i=>p i.1⟩

theorem printedPairLimitTraceRow_support (r : Rank a) (hr : IsSuccLimit r.1)
    (p : ℕ→ℕ) (i : ℕ) :
    printedPairLimitTraceRow S r p i=true ↔
      (∃ j,i=printedPairAllControlSlot S r j ∧ (j=0 ∨ j=1)) ∨
      ∃ n,i=printedPairLimitMarkerSlot (printedPairMarkerOfPath p n) := by
  obtain ⟨⟨b,j⟩,rfl⟩ := pairOrdinarySlot.surjective i
  have H : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
  have ho : ¬Nonempty (Occurrence L r) := printedPairNoOccurrence_of_limit S r hr
  rcases H with rfl|rfl|rfl
  · have no (t : ℕ) : pairOrdinarySlot (0,j)≠printedPairAllControlSlot S r t := by
      rw [printedPairAllControlSlot,dite_eq_right ho]
      intro h
      exact (by decide : (0 : Fin 3)≠2) (congrArg Prod.fst (pairOrdinarySlot.injective h))
    have nm (n : ℕ) : pairOrdinarySlot (0,j)≠printedPairLimitMarkerSlot (printedPairMarkerOfPath p n) :=
      fun h=>(by decide : (0 : Fin 3)≠1)
        (congrArg Prod.fst (pairOrdinarySlot.injective h))
    constructor
    · rw [printedPairLimitTraceRow,ite_eq_right (fun h=>h.elim (no 0) (no 1)),Equiv.symm_apply_apply]
      simp
    · rintro (⟨k,hk,_⟩ | ⟨n,hn⟩)
      · exact (no k hk).elim
      · exact (nm n hn).elim
  · let w := printedPairLimitMarkerWords j
    have e : pairOrdinarySlot (1,j)=printedPairLimitMarkerSlot w := by
      change pairOrdinarySlot (1,j)=pairOrdinarySlot (1,printedPairLimitMarkerWords.symm (printedPairLimitMarkerWords j))
      rw [Equiv.symm_apply_apply]
    rw [e]
    have he := printedPairLimitTraceRow_marker_read S r hr p w
    change printedPairLimitTraceRow S r p (printedPairLimitMarkerSlot w)=true ↔ _ at he
    rw [he]
    constructor
    · intro h
      have hw : w=printedPairMarkerOfPath p w.1 := by
        rcases w with ⟨n,q⟩
        exact congrArg (Sigma.mk n) (funext h)
      exact Or.inr ⟨w.1,congrArg printedPairLimitMarkerSlot hw⟩
    · rintro (⟨k,hk,_⟩ | ⟨n,hn⟩)
      · exact (printedPairPopulationAtLimitMarker_ne_control S r hr _ k hk).elim
      · have eq : w=printedPairMarkerOfPath p n := by
          unfold printedPairLimitMarkerSlot printedPairPopulationAtLimitMarker at hn
          exact printedPairLimitMarkerWords.symm.injective
            (congrArg Prod.snd (pairOrdinarySlot.injective hn))
        rw [eq]
        exact fun _=>rfl
  · have e : pairOrdinarySlot (2,j)=printedPairAllControlSlot S r j := by
      rw [printedPairAllControlSlot,dite_eq_right ho]
    rw [e,printedPairLimitTraceRow_control_read S r hr]
    constructor
    · exact fun h=>Or.inl ⟨j,rfl,h⟩
    · rintro (⟨i,hi,hh⟩ | ⟨n,hn⟩)
      · rw [printedPairAllControlSlot_injective S r hi]
        exact hh
      · exact (printedPairPopulationAtLimitMarker_ne_control S r hr _ j hn.symm).elim

private theorem pairPopVertexEq_flip (hc : Countable (Rank a))
    (x y : Diagram D) (r : Rank a) (i j : ℕ)
    (h : vertexEq D x y r i j) : vertexEq D y x r j i :=
  (alphabetNameEq_actual D y x r j i).mp
    (alphabetNameEq_symm D L hc ((alphabetNameEq_actual D x y r i j).mpr h))

private theorem pairPopVertexEq_trans (hc : Countable (Rank a))
    (x y z : Diagram D) (r : Rank a) (i j k : ℕ)
    (h : vertexEq D x y r i j) (h' : vertexEq D y z r j k) : vertexEq D x z r i k :=
  (alphabetNameEq_actual D x z r i k).mp
    (alphabetNameEq_trans D L hc ((alphabetNameEq_actual D x y r i j).mpr h)
      ((alphabetNameEq_actual D y z r j k).mpr h'))

private theorem pairPopVertexEq_refl (hc : Countable (Rank a))
    (x : Diagram D) (r : Rank a) (i : ℕ) : vertexEq D x x r i i :=
  (alphabetNameEq_actual D x x r i i).mp (alphabetNameEq_refl D L hc x (.actual r i))

theorem printedPairFullyMarked_marker_control_ne
    (x y z w : Diagram D) (r : Rank a) (hr : IsSuccLimit r.1)
    (p : PrintedPairFiniteWord) (i : ℕ) :
    ¬vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w)
      r (printedPairLimitMarkerSlot p) (printedPairAllControlSlot S r i) := by
  let X := printedPairFullyMarked S x z
  let Y := printedPairFullyMarked S y w
  intro h
  have E := (vertexEq_unfold D X Y r _ _).mp h
  have e := scheduleShape_limit S r hr
  have cast (c : Shape r) (hc : c=.limit hr (scheduleLadder L r hr) (S.words r))
      (f g : c.Entry) :
      shapeEq c (fun t=>vertexEq D X Y t.1) f g (printedPairLimitMarkerSlot p)
        (printedPairAllControlSlot S r i) →
      ∀ n,vertexEq D X Y (scheduleLadder L r hr n).1
        (prefixRead n (S.words r n) (Eq.mp (congrArg Shape.Entry hc) f))
        (prefixRead n (S.words r n) (Eq.mp (congrArg Shape.Entry hc) g)) := by
    subst c
    exact id
  have hh := cast _ e _ _ E 0
  have hP := printedPairAllRankPopulation_marker_limit S x (printedPairAddressForkAuxiliary S z) r hr p
  have hQ := printedPairAllRankPopulation_control_limit S y (printedPairAddressForkAuxiliary S w) r hr i
  change Eq.mp (congrArg Shape.Entry e) (X r (printedPairLimitMarkerSlot p))=_ at hP
  change Eq.mp (congrArg Shape.Entry e) (Y r (printedPairAllControlSlot S r i))=_ at hQ
  rw [hP,hQ,printedPairAddressMarkerStemRaw_read S r hr p 0 (Nat.zero_lt_succ _),
    printedPairAllControlSlot_path S r hr] at hh
  exact (printedPairAllRankPopulation_value_lanes S x y
    (printedPairAddressForkAuxiliary S z) (printedPairAddressForkAuxiliary S w)
    (scheduleLadder L r hr 0).1).oldControl _ _ hh

/-- At a limit, two literal separator bit streams select the same
semantic neighborhood exactly when their old paths compare rung
by rung. This adds no coding or countability guard beyond the
actual ordinal schedule and its countable ranks. -/
theorem printedPairLimitTraceRow_neighborEq
    (hc : Countable (Rank a)) (x y z w : Diagram D) (r : Rank a)
    (hr : IsSuccLimit r.1) (p q : ℕ→ℕ) :
    neighborEq (vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w) r)
      (printedPairLimitTraceRow S r p) (printedPairLimitTraceRow S r q) ↔
    ∀ n,vertexEq D x y (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) p) (prefixRead n (S.words r n) q) := by
  let X := printedPairFullyMarked S x z
  let Y := printedPairFullyMarked S y w
  let C := printedPairAllControlSlot S r
  let m (p : ℕ→ℕ) (n : ℕ) := printedPairLimitMarkerSlot (printedPairMarkerOfPath p n)
  have ctr (i j) : vertexEq D X Y r (C i) (C j) ↔ i=j :=
    (printedPairAllRankPopulation_value_lanes S x y
      (printedPairAddressForkAuxiliary S z) (printedPairAddressForkAuxiliary S w) r).control i j
  have sup (p i) := printedPairLimitTraceRow_support S r hr p i
  have M (n m : ℕ) (e : n=m) :
      vertexEq D X Y r (printedPairLimitMarkerSlot (printedPairMarkerOfPath p n))
        (printedPairLimitMarkerSlot (printedPairMarkerOfPath q m)) ↔
      ∀ j≤n,vertexEq D x y (scheduleLadder L r hr j).1
        (prefixRead j (S.words r j) p) (prefixRead j (S.words r j) q) := by
    subst m
    have A (t : Rank a) := printedPairAllRankPopulation_value_lanes S x y
      (printedPairAddressForkAuxiliary S z) (printedPairAddressForkAuxiliary S w) t
    have h := printedPairAddressMarker_sameDepth_iff S x y z w r hr (printedPairMarkerOfPath p n)
      (printedPairMarkerOfPath q n) rfl (fun t i j=>(A t).old i j)
      (fun t=>((A t).control 1 1).mpr rfl)
    exact h.trans ⟨fun h j hj=>h j (Nat.lt_succ_of_le hj),fun h j hj=>h j (Nat.le_of_lt_succ hj)⟩
  constructor
  · intro h n
    obtain ⟨u,hu,hR⟩ := h.1 (m p n) ((sup p _).mpr (Or.inr ⟨n,rfl⟩))
    rcases (sup q u).mp hu with ⟨j,rfl,_⟩|⟨k,rfl⟩
    · exact (printedPairFullyMarked_marker_control_ne S x y z w r hr _ _ hR).elim
    · have eq := printedPairFullyMarked_marker_depth S hc x y z w r hr _ _ hR
      exact ((M n k eq).mp hR) n le_rfl
  · intro h
    constructor
    · intro u hu
      rcases (sup p u).mp hu with ⟨j,rfl,hj⟩|⟨n,rfl⟩
      · exact ⟨C j,(sup q _).mpr (Or.inl ⟨j,rfl,hj⟩),(ctr j j).mpr rfl⟩
      · exact ⟨m q n,(sup q _).mpr (Or.inr ⟨n,rfl⟩),(M n n rfl).mpr (fun k _=>h k)⟩
    · intro u hu
      rcases (sup q u).mp hu with ⟨j,rfl,hj⟩|⟨n,rfl⟩
      · exact ⟨C j,(sup p _).mpr (Or.inl ⟨j,rfl,hj⟩),(ctr j j).mpr rfl⟩
      · exact ⟨m p n,(sup p _).mpr (Or.inr ⟨n,rfl⟩),(M n n rfl).mpr (fun k _=>h k)⟩

/-- With the original lower prefix common, every selected marker or
control has a counterpart in the other actual roster. Thus the
ordinary shared-column trace of two next-rank separator rows is
exactly their old limit-path equality; the comparison does not inspect
unmatched columns. -/
theorem printedPairLimitTraceRow_sharedTrace
    (hc : Countable (Rank a)) (x y z w : Diagram D) (r : Rank a)
    (hr : IsSuccLimit r.1) (hPre : Prefix D r.1 x y) (p q : ℕ→ℕ) :
    PairOrdinaryTrace
      (vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S x z) r)
      (vertexEq D (printedPairFullyMarked S y w) (printedPairFullyMarked S y w) r)
      (vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w) r)
      (printedPairLimitTraceRow S r p) (printedPairLimitTraceRow S r q) ↔
    ∀ n,vertexEq D x y (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) p) (prefixRead n (S.words r n) q) := by
  let X := printedPairFullyMarked S x z
  let Y := printedPairFullyMarked S y w
  let C := printedPairAllControlSlot S r
  let P := printedPairLimitTraceRow S r p
  let Q := printedPairLimitTraceRow S r q
  have hi : Prefix D r.1 y x := (prefixEquivalence L hc D r.1).symm hPre
  have mate (x y z w : Diagram D) (hPre : Prefix D r.1 x y) (p : ℕ→ℕ) (i : ℕ)
      (h : printedPairLimitTraceRow S r p i=true) :
      ∃ j,vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w) r i j := by
    rcases (printedPairLimitTraceRow_support S r hr p i).mp h with ⟨k,rfl,_⟩|⟨n,rfl⟩
    · exact ⟨C k,((printedPairAllRankPopulation_value_lanes S x y
        (printedPairAddressForkAuxiliary S z) (printedPairAddressForkAuxiliary S w) r).control k k).mpr rfl⟩
    · obtain ⟨m,_,hm⟩ := printedPairFullyMarked_marker_has_mate S x y z w r hr hPre (printedPairMarkerOfPath p n)
      exact ⟨printedPairLimitMarkerSlot m,hm⟩
  rw [←printedPairLimitTraceRow_neighborEq S hc x y z w r hr p q]
  change PairOrdinaryTrace (vertexEq D X X r) (vertexEq D Y Y r) (vertexEq D X Y r) P Q ↔
    neighborEq (vertexEq D X Y r) P Q
  constructor
  · intro h
    constructor
    · intro i hp
      obtain ⟨j,m⟩ := mate x y z w hPre p i hp
      obtain ⟨k,hq,he⟩ := (h i j m).mp ⟨i,hp,pairPopVertexEq_refl S hc X r i⟩
      exact ⟨k,hq,pairPopVertexEq_trans S hc _ _ _ _ _ _ _ m
        (pairPopVertexEq_flip S hc _ _ _ _ _ he)⟩
    · intro j hq
      obtain ⟨i,m⟩ := mate y x w z hi q j hq
      have mm := pairPopVertexEq_flip S hc _ _ _ _ _ m
      obtain ⟨k,hp,he⟩ := (h i j mm).mpr ⟨j,hq,pairPopVertexEq_refl S hc Y r j⟩
      exact ⟨k,hp,pairPopVertexEq_trans S hc _ _ _ _ _ _ _ he mm⟩
  · intro h i j m
    constructor
    · rintro ⟨u,hu,hu'⟩
      obtain ⟨v,hv,hv'⟩ := h.1 u hu
      have H := pairPopVertexEq_trans S hc _ _ _ _ _ _ _ hu' m
      exact ⟨v,hv,pairPopVertexEq_trans S hc _ _ _ _ _ _ _
        (pairPopVertexEq_flip S hc _ _ _ _ _ hv') H⟩
    · rintro ⟨v,hv,hv'⟩
      obtain ⟨u,hu,hu'⟩ := h.2 v hv
      have H := pairPopVertexEq_trans S hc _ _ _ _ _ _ _ hu' hv'
      exact ⟨u,hu,pairPopVertexEq_trans S hc _ _ _ _ _ _ _ H
        (pairPopVertexEq_flip S hc _ _ _ _ _ m)⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairLimitTraceRow_neighborEq

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairLimitTraceRow_sharedTrace
