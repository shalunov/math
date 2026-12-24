import IUPrintedPairFreeSlotGeometryStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)

theorem PrintedPairParentRoleAgreement.refl (r : Rank a) (i : ℕ) :
    PrintedPairParentRoleAgreement S r i i :=
  ⟨Iff.rfl,fun _=>Iff.rfl,Iff.rfl⟩

/-- A child under an actually assigned physical parent can be moved
to a different parent with the same reserved-role facts, without
changing the last digit, child role, or separator/free status. -/
theorem printedPair_child_role_transfer (r : Rank a) (k : ParentSpec r)
    (hk : (scheduleNode S r).parent=some k) (i p' : ℕ)
    (h : PrintedPairParentRoleAgreement S k.rank.1 (k.parent i) p') :
    ∃ j,k.parent j=p' ∧ printedPairFreeSlotDigit S r i=printedPairFreeSlotDigit S r j ∧
      PrintedPairParentRoleAgreement S r i j ∧
      (∀ m,i=printedPairUpperSeparatorSlot S r m ↔ j=printedPairUpperSeparatorSlot S r m) ∧
      (printedPairFreeSlot S r i↔printedPairFreeSlot S r j) := by
  by_cases hR : Nonempty (Occurrence L r)
  · obtain ⟨⟨t,ht,n,hn⟩⟩ := hR
    have hr : (scheduleLadder L t ht n).1=r := Subtype.ext hn
    subst r
    cases n with
    | zero =>
      rw [scheduleNode_limitZero] at hk
      contradiction
    | succ n =>
      obtain ⟨p,d,rfl⟩ := printedPairAddressChild_surj S t n i
      obtain ⟨rk,hp⟩ := printedPairAddressChild_parent S t ht n k hk p d
      have hP : PrintedPairParentRoleAgreement S (scheduleLadder L t ht n).1 p p' := by
        rwa [rk,hp] at h
      let j := printedPairAddressChild S t n p' d
      have ep := (printedPairAddressChild_parent S t ht n k hk p' d).2
      refine ⟨j,ep,?_,printedPairParentRoleAgreement_child_and_free S t ht n p p' d hP⟩
      change printedPairFreeSlotDigit S (scheduleLadder L t ht (n+1)).1
            (printedPairAddressChild S t n p d) =
          printedPairFreeSlotDigit S (scheduleLadder L t ht (n+1)).1
            (printedPairAddressChild S t n p' d)
      rw [printedPairFreeSlotDigit_read S t ht,printedPairFreeSlotDigit_read S t ht]
  · simp only [scheduleNode,dite_eq_right hR,NodeChart.parent] at hk
    contradiction

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPair_child_role_transfer
