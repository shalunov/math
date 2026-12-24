import IUPrintedPairChildRoleTransferStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)

/-- One genuine marker per actual parent, and one free cell per
digit per actual parent; the root word of length one needs no
parent comparison. -/
theorem printedPair_address_fiber_unique (r : Rank a) (i j : ℕ)
    (hPar : ∀ k : ParentSpec r,(scheduleNode S r).parent=some k→k.parent i=k.parent j)
    (h : (printedPairActualMarkerSlot S r i ∧ printedPairActualMarkerSlot S r j) ∨
      (printedPairFreeSlot S r i ∧ printedPairFreeSlot S r j ∧
        printedPairFreeSlotDigit S r i=printedPairFreeSlotDigit S r j)) : i=j := by
  have hR : Nonempty (Occurrence L r) := by
    rcases h with ⟨⟨o,_⟩,_⟩|⟨hf,_,_⟩
    · exact ⟨o⟩
    · exact printedPairFreeSlot_occurs S _ _ hf
  obtain ⟨⟨t,ht,n,hn⟩⟩ := hR
  have hr : (scheduleLadder L t ht n).1=r := Subtype.ext hn
  subst r
  cases n with
  | zero =>
    let o : Occurrence L (scheduleLadder L t ht 0).1 := ⟨t,ht,0,rfl⟩
    rcases h with ⟨hi,_⟩|⟨_,_,hi⟩
    · obtain ⟨k,hk,_,_,_⟩ := (printedPairActualMarkerSlot_at S _ o i).mp hi
      exact (not_lt_of_ge (Nat.lt_succ_iff.mp k.2) hk).elim
    · rw [printedPairFreeSlotDigit_at S _ o i,printedPairFreeSlotDigit_at S _ o j] at hi
      apply (S.words t 0).symm.injective
      funext p
      have hp : p=Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp p.2)
      subst p
      exact hi
  | succ n =>
    obtain ⟨hRank,hs⟩ := scheduleNode_limitLater S t ht n
    let k : ParentSpec (scheduleLadder L t ht (n+1)).1 :=
      ⟨⟨(scheduleLadder L t ht n).1,hRank⟩,fun j=>S.words t n (Fin.init ((S.words t (n+1)).symm j))⟩
    have hk : (scheduleNode S (scheduleLadder L t ht (n+1)).1).parent=some k :=
      congrArg NodeChart.parent hs
    have hP := hPar k hk
    rcases h with ⟨hi,hj⟩|⟨_,_,hd⟩
    · obtain ⟨p,d,rfl⟩ := printedPairAddressChild_surj S t n i
      obtain ⟨q,e,rfl⟩ := printedPairAddressChild_surj S t n j
      rw [(printedPairAddressChild_parent S t ht n k hk p d).2,
        (printedPairAddressChild_parent S t ht n k hk q e).2] at hP
      subst q
      exact (printedPairAddressChild_inj S t n p p d e).mpr
        ⟨rfl,printedPairAddressChild_marker_unique S t ht n p d e hi hj⟩
    · exact printedPairFreeSibling_inj S t ht n k hk i j hP hd

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPair_address_fiber_unique
