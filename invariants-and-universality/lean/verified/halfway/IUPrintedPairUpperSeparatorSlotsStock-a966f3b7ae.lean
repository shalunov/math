import IUPrintedPairAddressForkPopulationStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)

/-- A single injective separator lane. If the upper rank happens to
be addressed, put it below the fixed control parent (or the root).
It is disjoint from all old, control, and zero-fork continuation
slots; the old parent owned by an original value is encoded in its
signature, not inferred from this reserved placement. -/
def printedPairUpperSeparatorAddressSlot (r : Rank a) (n i : ℕ) : ℕ :=
  S.words r n
    (Fin.snoc (pathPrefix n (printedPairAddressFixedControlPath 0)) (printedPairAddressSeparatorDigit i))

def printedPairUpperSeparatorSlot (r : Rank a) (i : ℕ) : ℕ :=
  if h : Nonempty (Occurrence L r) then
    let o := Classical.choice h
    printedPairUpperSeparatorAddressSlot S o.limit o.index i
  else pairOrdinarySlot (1,i)

theorem printedPairUpperSeparatorSlot_at (r : Rank a) (o : Occurrence L r) (i : ℕ) :
    printedPairUpperSeparatorSlot S r i=printedPairUpperSeparatorAddressSlot S o.limit o.index i := by
  have h : Nonempty (Occurrence L r) := ⟨o⟩
  rw [printedPairUpperSeparatorSlot,dite_eq_left h]
  rw [(S.occurrenceSubsingleton r).elim (Classical.choice h) o]

theorem printedPairUpperSeparatorSlot_injective (r : Rank a) :
    Injective (printedPairUpperSeparatorSlot S r) := by
  by_cases h : Nonempty (Occurrence L r)
  · let o := Classical.choice h
    intro i j e
    rw [printedPairUpperSeparatorSlot_at S r o,printedPairUpperSeparatorSlot_at S r o] at e
    have H := congrFun ((S.words o.limit o.index).injective e) (Fin.last o.index)
    simp only [Fin.snoc_last,printedPairAddressSeparatorDigit] at H
    have hu := congrArg Prod.snd (boolProdNatEquivNat.injective H)
    change 2*i+2=2*j+2 at hu
    omega
  · intro i j e
    simp only [printedPairUpperSeparatorSlot,dite_eq_right h] at e
    exact congrArg Prod.snd (pairOrdinarySlot.injective e)

theorem printedPairUpperSeparatorSlot_ne_old (r : Rank a) (i j : ℕ) :
    printedPairUpperSeparatorSlot S r i≠printedPairAllOldSlot S r j := by
  by_cases h : Nonempty (Occurrence L r)
  · let o := Classical.choice h
    rw [printedPairUpperSeparatorSlot_at S r o,printedPairAllOldSlot_at S r o]
    intro e
    have H := congrFun ((S.words o.limit o.index).injective e) (Fin.last o.index)
    simp only [Fin.snoc_last,printedPairAddressOldWord,printedPairAddressSeparatorDigit] at H
    exact Bool.false_ne_true (congrArg Prod.fst (boolProdNatEquivNat.injective H.symm))
  · simp only [printedPairUpperSeparatorSlot,printedPairAllOldSlot,dite_eq_right h]
    intro e
    exact (by decide : (1 : Fin 3)≠0) (congrArg Prod.fst (pairOrdinarySlot.injective e))

theorem printedPairUpperSeparatorAddressSlot_ne_control (r : Rank a) (n i j : ℕ) :
    printedPairUpperSeparatorAddressSlot S r n i≠printedPairAddressFixedControlSlot S r n j := by
  intro e
  have H := congrFun ((S.words r n).injective e) (Fin.last n)
  change (@Fin.snoc n (fun _=>ℕ) (pathPrefix n (printedPairAddressFixedControlPath 0))
    (printedPairAddressSeparatorDigit i)) (Fin.last n)=
    printedPairAddressFixedControlPath j n at H
  rw [Fin.snoc_last] at H
  cases n with
  | zero =>
    have He := congrArg Prod.snd (boolProdNatEquivNat.injective H)
    change 2*i+2=2*j+1 at He
    omega
  | succ n =>
    exact Bool.false_ne_true (congrArg Prod.fst (boolProdNatEquivNat.injective H.symm))

theorem printedPairUpperSeparatorSlot_ne_control (r : Rank a) (i j : ℕ) :
    printedPairUpperSeparatorSlot S r i≠printedPairAllControlSlot S r j := by
  by_cases h : Nonempty (Occurrence L r)
  · let o := Classical.choice h
    rw [printedPairUpperSeparatorSlot_at S r o,printedPairAllControlSlot_at S r o]
    exact printedPairUpperSeparatorAddressSlot_ne_control S _ _ i j
  · simp only [printedPairUpperSeparatorSlot,printedPairAllControlSlot,dite_eq_right h]
    intro e
    exact (by decide : (1 : Fin 3)≠2) (congrArg Prod.fst (pairOrdinarySlot.injective e))

theorem printedPairFixedControl_digit_ne_fork (i j : ℕ) :
    printedPairAddressFixedControlPath i j≠boolProdNatEquivNat (true,0) := by
  intro h
  cases j with
  | zero =>
    have H := congrArg Prod.snd (boolProdNatEquivNat.injective h)
    change 2*i+1=0 at H
    omega
  | succ j => exact Bool.false_ne_true (congrArg Prod.fst (boolProdNatEquivNat.injective h))

theorem printedPairUpperSeparatorSlot_ne_fork (r : Rank a) (i : ℕ) :
    ¬printedPairAfterZeroFork S r (printedPairUpperSeparatorSlot S r i) := by
  rintro ⟨o,j,_,h,_⟩
  rw [printedPairUpperSeparatorSlot_at S r o,printedPairUpperSeparatorAddressSlot,
    Equiv.symm_apply_apply] at h
  revert h
  refine Fin.lastCases ?_ ?_ j
  · rw [Fin.snoc_last]
    intro e
    have H := congrArg Prod.snd (boolProdNatEquivNat.injective e)
    change 2*i+2=0 at H
    omega
  · intro k
    rw [Fin.snoc_castSucc]
    exact printedPairFixedControl_digit_ne_fork 0 k.1

theorem printedPairUpperSeparatorSlot_parent (r : Rank a) (k : ParentSpec r)
    (h : (scheduleNode S r).parent=some k) (i : ℕ) :
    k.parent (printedPairUpperSeparatorSlot S r i)=printedPairAllControlSlot S k.rank.1 0 := by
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
      rw [printedPairUpperSeparatorSlot_at S _ ⟨t,ht,n+1,rfl⟩,printedPairAllControlSlot_at_rung]
      change S.words t n (Fin.init ((S.words t (n+1)).symm
        (S.words t (n+1) (Fin.snoc (pathPrefix (n+1) (printedPairAddressFixedControlPath 0))
          (printedPairAddressSeparatorDigit i)))))=_
      rw [Equiv.symm_apply_apply,Fin.init_snoc]
      rfl
  · simp only [scheduleNode,dite_eq_right hx,NodeChart.parent] at h
    contradiction

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairUpperSeparatorSlot_parent
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairUpperSeparatorSlot_ne_fork
