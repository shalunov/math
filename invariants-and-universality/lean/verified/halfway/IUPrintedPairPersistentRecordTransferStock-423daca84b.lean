import IUPrintedPairPersistentConeStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

/-- The comparison dependency of an addressed separator's parent
bit is the true fork child, not an arbitrary off-cone address slot. -/
theorem printedPairAddressParentRecordSlot_actual_marker (r : Rank a) (k : ParentSpec r)
    (hk : (scheduleNode S r).parent=some k) (i : ℕ) :
    printedPairActualMarkerSlot S r (printedPairAddressParentRecordSlot S r i) := by
  by_cases hx : Nonempty (Occurrence L r)
  · obtain ⟨⟨t,ht,n,hn⟩⟩ := hx
    have e : (scheduleLadder L t ht n).1=r := Subtype.ext hn
    subst r
    cases n with
    | zero =>
      rw [scheduleNode_limitZero] at hk
      contradiction
    | succ n =>
      let o : Occurrence L (scheduleLadder L t ht (n+1)).1 := ⟨t,ht,n+1,rfl⟩
      rw [printedPairAddressParentRecordSlot_at S _ o]
      let it := S.words t n (Fin.init ((S.words t (n+1)).symm i))
      have hi : printedPairAddressForkSlot S t (n+1) (Fin.init ((S.words t (n+1)).symm i))=
          printedPairAddressChild S t n (printedPairAddressOldSlot S t n it) (boolProdNatEquivNat (true,0)) := by
        unfold printedPairAddressForkSlot printedPairAddressChild printedPairAddressOldSlot it
        rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      change printedPairActualMarkerSlot S (scheduleLadder L t ht (n+1)).1
        (printedPairAddressForkSlot S t (n+1) (Fin.init ((S.words t (n+1)).symm i)))
      rw [hi]
      exact (printedPairAddressChild_is_marker S t ht n _ _).mpr (Or.inl ⟨⟨it,rfl⟩,rfl⟩)
  · simp only [scheduleNode,dite_eq_right hx,NodeChart.parent] at hk
    contradiction

theorem printedPairFilled_parentRecord_eq (x y z w : Diagram D)
    (r : Rank a) (p : Before r) (hs : p.1.1+1=r.1) (k : ParentSpec r)
    (e : (printedDiagramSpec S).shape r=.successor p hs (some k)) (i j : ℕ) :
    vertexEq D (printedPairFilled S x z) (printedPairFilled S y w)
      r (printedPairAddressParentRecordSlot S r i) (printedPairAddressParentRecordSlot S r j) ↔
      vertexEq D x y k.rank.1 (k.parent i) (k.parent j) := by
  have h' := (printedDiagramAddressData S).nodeParent r
  change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at h'
  rw [e] at h'
  have hk : (scheduleNode S r).parent=some k := h'.symm
  have H (i : ℕ) : PrintedPairPersistentCone S r (printedPairAddressParentRecordSlot S r i) :=
    Or.inr (Or.inr (Or.inr (Or.inr (printedPairAddressParentRecordSlot_actual_marker S r k hk i))))
  exact (printedPairFilled_persistent_vertexEq S x y z w z w r _ _ (H i) (H j)).trans
    (printedPairFullyMarked_parentRecord_eq S x y z w r p hs k e i j)

theorem printedPairFilled_limit_roster_coverage (x y z w : Diagram D) (r : Rank a)
    (hr : IsSuccLimit r.1) (hPre : Prefix D r.1 x y) :
    (∀ i,∃ j,vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r i j) ↔
      (∀ i,∃ j,vertexEq D x y r i j) :=
  (forall_congr' (fun i=>exists_congr fun j=>
      printedPairFilled_persistent_vertexEq S x y z w z w r i j (Or.inr (Or.inl hr)) (Or.inr (Or.inl hr)))).trans
    (printedPairFullyMarked_limit_roster_coverage S x y z w r hr hPre)

/-- At every nonzero limit, comparisons of all actual address-path
records are unchanged by the off-cone filler completion. -/
theorem printedPairFilled_limit_trace_neighborEq (hc : Countable (Rank a))
    (x y z w : Diagram D) (r : Rank a) (hr : IsSuccLimit r.1) (d e : ℕ→ℕ) :
    neighborEq (vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r)
      (printedPairLimitTraceRow S r d) (printedPairLimitTraceRow S r e) ↔
    ∀ n,vertexEq D x y (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) d) (prefixRead n (S.words r n) e) := by
  have H (i j : ℕ) := printedPairFilled_persistent_vertexEq S x y z w z w r i j
    (Or.inr (Or.inl hr)) (Or.inr (Or.inl hr))
  have E : vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r =
      vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w) r := by
    funext i j
    exact propext (H i j)
  rw [E]
  exact printedPairLimitTraceRow_neighborEq S hc x y z w r hr d e

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_parentRecord_eq
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_limit_roster_coverage
