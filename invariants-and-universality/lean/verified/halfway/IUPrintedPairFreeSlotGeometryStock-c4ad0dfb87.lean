import IUPrintedPairAddressChildRolesStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)

/-- Local free cells are the actual complement of the four assigned
address roles. The sole raw digit is read at the current physical
child, not in the raw diagram payload. -/
def printedPairFreeSlot (r : Rank a) (i : ℕ) : Prop :=
  (¬∃ j,i=printedPairAllOldSlot S r j) ∧
  (¬∃ j,i=printedPairAllControlSlot S r j) ∧
  (¬∃ j,i=printedPairUpperSeparatorSlot S r j) ∧
  ¬printedPairActualMarkerSlot S r i

def printedPairFreeSlotDigit (r : Rank a) (i : ℕ) : ℕ :=
  if h : Nonempty (Occurrence L r) then
    let o := Classical.choice h
    (S.words o.limit o.index).symm i (Fin.last o.index)
  else 0

theorem printedPairFreeSlotDigit_at (r : Rank a) (o : Occurrence L r) (i : ℕ) :
    printedPairFreeSlotDigit S r i=(S.words o.limit o.index).symm i (Fin.last o.index) := by
  have h : Nonempty (Occurrence L r) := ⟨o⟩
  rw [printedPairFreeSlotDigit,dite_eq_left h,(S.occurrenceSubsingleton r).elim (Classical.choice h) o]

theorem printedPairFreeSlotDigit_read (t : Rank a) (ht : IsSuccLimit t.1) (n p d : ℕ) :
    printedPairFreeSlotDigit S (scheduleLadder L t ht (n+1)).1
      (printedPairAddressChild S t n p d)=d := by
  rw [printedPairFreeSlotDigit_at S _ (⟨t,ht,n+1,rfl⟩ : Occurrence L (scheduleLadder L t ht (n+1)).1)]
  change (S.words t (n+1)).symm (printedPairAddressChild S t n p d) (Fin.last (n+1))=d
  rw [printedPairAddressChild,Equiv.symm_apply_apply,Fin.snoc_last]

theorem printedPairFreeSlot_occurs (r : Rank a) (i : ℕ)
    (h : printedPairFreeSlot S r i) : Nonempty (Occurrence L r) := by
  by_contra ho
  obtain ⟨⟨b,j⟩,rfl⟩ := pairOrdinarySlot.surjective i
  have hb : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
  rcases hb with rfl|rfl|rfl
  · exact h.1 ⟨j,by rw [printedPairAllOldSlot,dite_eq_right ho]⟩
  · exact h.2.2.1 ⟨j,by rw [printedPairUpperSeparatorSlot,dite_eq_right ho]⟩
  · exact h.2.1 ⟨j,by rw [printedPairAllControlSlot,dite_eq_right ho]⟩

/-- These are exactly the geometric data a prior address parent
passes to its list of child roles. In particular no representative
number for an old parent belongs in this profile. -/
structure PrintedPairParentRoleAgreement (r : Rank a) (i j : ℕ) : Prop where
  old :
    (∃ n,i=printedPairAllOldSlot S r n) ↔ (∃ n,j=printedPairAllOldSlot S r n)
  control : ∀ n,i=printedPairAllControlSlot S r n ↔ j=printedPairAllControlSlot S r n
  marker : printedPairActualMarkerSlot S r i ↔ printedPairActualMarkerSlot S r j

theorem printedPairParentRoleAgreement_child_and_free
    (t : Rank a) (ht : IsSuccLimit t.1) (n p q d : ℕ)
    (h : PrintedPairParentRoleAgreement S (scheduleLadder L t ht n).1 p q) :
    let r := (scheduleLadder L t ht (n+1)).1
    let i := printedPairAddressChild S t n p d
    let j := printedPairAddressChild S t n q d
    PrintedPairParentRoleAgreement S r i j ∧
    (∀ m,i=printedPairUpperSeparatorSlot S r m ↔ j=printedPairUpperSeparatorSlot S r m) ∧
      (printedPairFreeSlot S r i ↔ printedPairFreeSlot S r j) := by
  let r := (scheduleLadder L t ht (n+1)).1
  let r' := (scheduleLadder L t ht n).1
  let i := printedPairAddressChild S t n p d
  let j := printedPairAddressChild S t n q d
  let o : Occurrence L r := ⟨t,ht,n+1,rfl⟩
  let o' : Occurrence L r' := ⟨t,ht,n,rfl⟩
  have old' (m : ℕ) : printedPairAllOldSlot S r' m=printedPairAddressOldSlot S t n m :=
    printedPairAllOldSlot_at S r' o' m
  have con' (m : ℕ) : printedPairAllControlSlot S r' m=printedPairAddressFixedControlSlot S t n m :=
    printedPairAllControlSlot_at S r' o' m
  have old (m : ℕ) : printedPairAllOldSlot S r m=printedPairAddressOldSlot S t (n+1) m :=
    printedPairAllOldSlot_at S r o m
  have con (m : ℕ) : printedPairAllControlSlot S r m=printedPairAddressFixedControlSlot S t (n+1) m :=
    printedPairAllControlSlot_at S r o m
  have sep (m : ℕ) : printedPairUpperSeparatorSlot S r m=printedPairUpperSeparatorAddressSlot S t (n+1) m :=
    printedPairUpperSeparatorSlot_at S r o m
  have ho : (∃ m,p=printedPairAddressOldSlot S t n m) ↔
      (∃ m,q=printedPairAddressOldSlot S t n m) := by
    have h' := h.old
    change (∃ m,p=printedPairAllOldSlot S r' m) ↔ (∃ m,q=printedPairAllOldSlot S r' m) at h'
    simpa only [old'] using h'
  have hC (m : ℕ) : p=printedPairAddressFixedControlSlot S t n m ↔
      q=printedPairAddressFixedControlSlot S t n m := by
    have h' := h.control m
    change p=printedPairAllControlSlot S r' m ↔ q=printedPairAllControlSlot S r' m at h'
    simpa only [con'] using h'
  have A : PrintedPairParentRoleAgreement S r i j := by
    constructor
    · simp only [i,j,old,printedPairAddressChild_is_old]
      exact and_congr_left' ho
    · intro m
      simp only [i,j,con,printedPairAddressChild_is_control]
      exact and_congr_left' (hC m)
    · change printedPairActualMarkerSlot S (scheduleLadder L t ht (n+1)).1
          (printedPairAddressChild S t n p d) ↔ printedPairActualMarkerSlot S (scheduleLadder L t ht (n+1)).1
            (printedPairAddressChild S t n q d)
      simp only [printedPairAddressChild_is_marker S t ht]
      exact or_congr (and_congr_left' ho) (and_congr_left' h.marker)
  have B (m : ℕ) : i=printedPairUpperSeparatorSlot S r m ↔ j=printedPairUpperSeparatorSlot S r m := by
    simp only [i,j,sep,printedPairAddressChild_is_separator]
    exact and_congr_left' (hC 0)
  refine ⟨A,B,?_⟩
  exact and_congr (not_congr A.old) (and_congr (not_congr (exists_congr A.control))
    (and_congr (not_congr (exists_congr B)) (not_congr A.marker)))

theorem printedPairFreeSibling_inj (t : Rank a) (ht : IsSuccLimit t.1) (n : ℕ)
    (k : ParentSpec (scheduleLadder L t ht (n+1)).1)
    (hk : (scheduleNode S (scheduleLadder L t ht (n+1)).1).parent=some k)
    (i j : ℕ) (hp : k.parent i=k.parent j) (hd :
      printedPairFreeSlotDigit S (scheduleLadder L t ht (n+1)).1 i=
        printedPairFreeSlotDigit S (scheduleLadder L t ht (n+1)).1 j) : i=j := by
  obtain ⟨p,d,rfl⟩ := printedPairAddressChild_surj S t n i
  obtain ⟨q,e,rfl⟩ := printedPairAddressChild_surj S t n j
  rw [(printedPairAddressChild_parent S t ht n k hk p d).2,
    (printedPairAddressChild_parent S t ht n k hk q e).2] at hp
  rw [printedPairFreeSlotDigit_read S t ht,printedPairFreeSlotDigit_read S t ht] at hd
  exact (printedPairAddressChild_inj S t n p q d e).mpr ⟨hp,hd⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairParentRoleAgreement_child_and_free
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFreeSibling_inj
