import IUPrintedPairAddressMarkerUnconditionalStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

/-- Take the literal zero-fork child of the old-lane copy of a raw
address parent. This slot records the semantic parent of the old
vertex even when its successor neighborhood is empty. -/
def printedPairAddressParentRecordSlot (r : Rank a) (i : ℕ) : ℕ :=
  if h : Nonempty (Occurrence L r) then
    let o := Classical.choice h
    printedPairAddressForkSlot S o.limit o.index (Fin.init ((S.words o.limit o.index).symm i))
  else 0

theorem printedPairAddressParentRecordSlot_at (r : Rank a) (o : Occurrence L r) (i : ℕ) :
    printedPairAddressParentRecordSlot S r i=
      printedPairAddressForkSlot S o.limit o.index (Fin.init ((S.words o.limit o.index).symm i)) := by
  have h : Nonempty (Occurrence L r) := ⟨o⟩
  rw [printedPairAddressParentRecordSlot,dite_eq_left h]
  rw [(S.occurrenceSubsingleton r).elim (Classical.choice h) o]

theorem printedPairAddressParentRecordSlot_fork (r : Rank a) (k : ParentSpec r)
    (h : (scheduleNode S r).parent=some k) (i : ℕ) :
    printedPairAfterZeroFork S r (printedPairAddressParentRecordSlot S r i) := by
  by_cases hx : Nonempty (Occurrence L r)
  · obtain ⟨⟨t,ht,n,hn⟩⟩ := hx
    have e : (scheduleLadder L t ht n).1=r := Subtype.ext hn
    subst r
    cases n with
    | zero =>
      rw [scheduleNode_limitZero] at h
      contradiction
    | succ n =>
      let o : Occurrence L (scheduleLadder L t ht (n+1)).1 := ⟨t,ht,n+1,rfl⟩
      rw [printedPairAddressParentRecordSlot_at S _ o]
      refine ⟨o,Fin.last (n+1),Nat.succ_pos _,?_,?_⟩
      · change ((S.words t (n+1)).symm (S.words t (n+1) (Fin.snoc
          (printedPairAddressOldWord (Fin.init ((S.words t (n+1)).symm i)))
          (boolProdNatEquivNat (true,0))))) (Fin.last (n+1))=_
        rw [Equiv.symm_apply_apply,Fin.snoc_last]
      · intro j hj
        let m : Fin (n+1) := ⟨j.1,hj⟩
        have he : j=Fin.castSucc m := Fin.ext rfl
        change (boolProdNatEquivNat.symm
          (((S.words t (n+1)).symm (S.words t (n+1) (Fin.snoc
            (printedPairAddressOldWord (Fin.init ((S.words t (n+1)).symm i)))
            (boolProdNatEquivNat (true,0))))) j)).1=false
        rw [he,Equiv.symm_apply_apply,Fin.snoc_castSucc]
        exact congrArg Prod.fst (Equiv.symm_apply_apply _ _)
  · simp only [scheduleNode,dite_eq_right hx,NodeChart.parent] at h
    contradiction

theorem printedPairAddressParentRecordSlot_parent (r : Rank a) (k : ParentSpec r)
    (h : (scheduleNode S r).parent=some k) (i : ℕ) :
    k.parent (printedPairAddressParentRecordSlot S r i)=
      printedPairAllOldSlot S k.rank.1 (k.parent i) := by
  by_cases hx : Nonempty (Occurrence L r)
  · obtain ⟨⟨t,ht,n,hn⟩⟩ := hx
    have e : (scheduleLadder L t ht n).1=r := Subtype.ext hn
    subst r
    cases n with
    | zero =>
      rw [scheduleNode_limitZero] at h
      contradiction
    | succ n =>
      obtain ⟨H,e⟩ := scheduleNode_limitLater S t ht n
      let p : ParentSpec (scheduleLadder L t ht (n+1)).1 :=
        ⟨⟨(scheduleLadder L t ht n).1,H⟩,fun j=>S.words t n (Fin.init ((S.words t (n+1)).symm j))⟩
      have hp : p=k := by
        rw [e] at h
        exact Option.some.inj h
      subst k
      rw [printedPairAddressParentRecordSlot_at S _ ⟨t,ht,n+1,rfl⟩,printedPairAllOldSlot_at_rung]
      change S.words t n (Fin.init ((S.words t (n+1)).symm (S.words t (n+1) (Fin.snoc
        (printedPairAddressOldWord (Fin.init ((S.words t (n+1)).symm i))) (boolProdNatEquivNat (true,0))))))=_
      rw [Equiv.symm_apply_apply,Fin.init_snoc,printedPairAddressOldSlot,Equiv.symm_apply_apply]
  · simp only [scheduleNode,dite_eq_right hx,NodeChart.parent] at h
    contradiction

/-- At a parent-bearing successor, the actual parent-record fork
compares exactly by the original parent component. No local copy of
the parent's data is postulated, and raw node indices may differ. -/
theorem printedPairFullyMarked_parentRecord_eq (x y z w : Diagram D)
    (r : Rank a) (s : Before r) (hs : s.1.1+1=r.1) (k : ParentSpec r)
    (e : (printedDiagramSpec S).shape r=.successor s hs (some k)) (i j : ℕ) :
    vertexEq D (printedPairFullyMarked S x z) (printedPairFullyMarked S y w)
      r (printedPairAddressParentRecordSlot S r i) (printedPairAddressParentRecordSlot S r j) ↔
        vertexEq D x y k.rank.1 (k.parent i) (k.parent j) := by
  have hk : (scheduleNode S r).parent=some k := by
    have H := (printedDiagramAddressData S).nodeParent r
    change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at H
    rw [e] at H
    exact H.symm
  have A (t : Rank a) := printedPairAllRankPopulation_value_lanes S x y
    (printedPairAddressForkAuxiliary S z) (printedPairAddressForkAuxiliary S w) t
  have H := printedPairForkValue_eq_iff_parent S x y z w r s hs (some k) e _ _
    (printedPairAddressParentRecordSlot_fork S r k hk i)
    (printedPairAddressParentRecordSlot_fork S r k hk j)
    (((A s.1).control 1 1).mpr rfl)
  dsimp only [parentEq] at H
  rw [printedPairAddressParentRecordSlot_parent S r k hk,printedPairAddressParentRecordSlot_parent S r k hk] at H
  exact H.trans ((A k.rank.1).old _ _)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFullyMarked_parentRecord_eq
