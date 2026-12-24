import IUPrintedPairAddressLaneRostersStock
import IUPrintedPairOrdinaryLanesStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Equiv Function Ordinal Order Set
open scoped Classical
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)

def printedPairAllOldSlot (r : Rank a) (i : ℕ) : ℕ :=
  if h : Nonempty (Occurrence L r) then
    let o := Classical.choice h
    printedPairAddressOldSlot S o.limit o.index i
  else pairOrdinarySlot (0,i)

def printedPairAllControlSlot (r : Rank a) (i : ℕ) : ℕ :=
  if h : Nonempty (Occurrence L r) then
    let o := Classical.choice h
    printedPairAddressFixedControlSlot S o.limit o.index i
  else pairOrdinarySlot (2,i)

theorem printedPairAllOldSlot_at (r : Rank a) (o : Occurrence L r) (i : ℕ) :
    printedPairAllOldSlot S r i=printedPairAddressOldSlot S o.limit o.index i := by
  have h : Nonempty (Occurrence L r) := ⟨o⟩
  rw [printedPairAllOldSlot,dite_eq_left h]
  rw [(S.occurrenceSubsingleton r).elim (Classical.choice h) o]

theorem printedPairAllControlSlot_at (r : Rank a) (o : Occurrence L r) (i : ℕ) :
    printedPairAllControlSlot S r i=printedPairAddressFixedControlSlot S o.limit o.index i := by
  have h : Nonempty (Occurrence L r) := ⟨o⟩
  rw [printedPairAllControlSlot,dite_eq_left h]
  rw [(S.occurrenceSubsingleton r).elim (Classical.choice h) o]

theorem printedPairAllOldSlot_injective (r : Rank a) :
    Injective (printedPairAllOldSlot S r) := by
  by_cases h : Nonempty (Occurrence L r)
  · let o := Classical.choice h
    intro i j e
    rw [printedPairAllOldSlot_at S r o,printedPairAllOldSlot_at S r o] at e
    exact printedPairAddressOldSlot_injective _ _ _ e
  · intro i j e
    simp only [printedPairAllOldSlot,dite_eq_right h] at e
    exact congrArg Prod.snd (pairOrdinarySlot.injective e)

theorem printedPairAllControlSlot_injective (r : Rank a) :
    Injective (printedPairAllControlSlot S r) := by
  by_cases h : Nonempty (Occurrence L r)
  · let o := Classical.choice h
    intro i j e
    rw [printedPairAllControlSlot_at S r o,printedPairAllControlSlot_at S r o] at e
    exact printedPairAddressFixedControlSlot_injective _ _ _ e
  · intro i j e
    simp only [printedPairAllControlSlot,dite_eq_right h] at e
    exact congrArg Prod.snd (pairOrdinarySlot.injective e)

theorem printedPairAllOldSlot_ne_control (r : Rank a) (i j : ℕ) :
    printedPairAllOldSlot S r i≠printedPairAllControlSlot S r j := by
  by_cases h : Nonempty (Occurrence L r)
  · let o := Classical.choice h
    rw [printedPairAllOldSlot_at S r o,printedPairAllControlSlot_at S r o]
    exact (printedPairAddress_fixedControl_ne_actual S _ _ j i).symm
  · simp only [printedPairAllOldSlot,printedPairAllControlSlot,dite_eq_right h]
    intro e
    have hEq : (0 : Fin 3)=2 := congrArg Prod.fst (pairOrdinarySlot.injective e)
    exact (by decide : (0 : Fin 3)≠2) hEq

def printedPairAllOldEmbedding (r : Rank a) : ℕ↪ℕ :=
  ⟨printedPairAllOldSlot S r,printedPairAllOldSlot_injective S r⟩

def printedPairAllControlEmbedding (r : Rank a) : ℕ↪ℕ :=
  ⟨printedPairAllControlSlot S r,printedPairAllControlSlot_injective S r⟩

theorem printedPairAllOldSlot_at_rung (r : Rank a) (h : IsSuccLimit r.1) (n i : ℕ) :
    printedPairAllOldSlot S (scheduleLadder L r h n).1 i=printedPairAddressOldSlot S r n i :=
  printedPairAllOldSlot_at S _ ⟨r,h,n,rfl⟩ i

theorem printedPairAllControlSlot_at_rung (r : Rank a) (h : IsSuccLimit r.1) (n i : ℕ) :
    printedPairAllControlSlot S (scheduleLadder L r h n).1 i=printedPairAddressFixedControlSlot S r n i :=
  printedPairAllControlSlot_at S _ ⟨r,h,n,rfl⟩ i

theorem printedPairAllOldSlot_parent (r : Rank a) (k : ParentSpec r)
    (h : (scheduleNode S r).parent=some k) (i : ℕ) :
    k.parent (printedPairAllOldSlot S r i)=printedPairAllOldSlot S k.rank.1 (k.parent i) := by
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
      rw [printedPairAllOldSlot_at_rung,printedPairAllOldSlot_at_rung]
      change S.words t n (Fin.init ((S.words t (n+1)).symm
        (printedPairAddressOldSlot S t (n+1) i)))=printedPairAddressOldSlot S t n
          (S.words t n (Fin.init ((S.words t (n+1)).symm i)))
      rw [printedPairAddressOldSlot,Equiv.symm_apply_apply,printedPairAddressOldSlot,Equiv.symm_apply_apply]
      rfl
  · simp only [scheduleNode,dite_eq_right hx,NodeChart.parent] at h
    contradiction

theorem printedPairAllControlSlot_parent (r : Rank a) (k : ParentSpec r)
    (h : (scheduleNode S r).parent=some k) (i : ℕ) :
    k.parent (printedPairAllControlSlot S r i)=printedPairAllControlSlot S k.rank.1 i := by
  by_cases hx : Nonempty (Occurrence L r)
  · obtain ⟨⟨t,ht,n,hn⟩⟩ := hx
    have e : (scheduleLadder L t ht n).1=r := Subtype.ext hn
    subst r
    cases n with
    | zero =>
      rw [scheduleNode_limitZero] at h
      contradiction
    | succ n =>
      obtain ⟨p,hRank,hk,_,_,_,hControl⟩ := printedPairAddress_lanes_native_parent S t ht n
      have hp : p=k := Option.some.inj (hk.symm.trans h)
      subst k
      rw [printedPairAllControlSlot_at_rung,hRank,printedPairAllControlSlot_at_rung]
      exact hControl i
  · simp only [scheduleNode,dite_eq_right hx,NodeChart.parent] at h
    contradiction

theorem printedPairAllOldSlot_path (r : Rank a) (h : IsSuccLimit r.1) (n : ℕ) (q : ℕ→ℕ) :
    prefixRead n (S.words r n) (printedPairAddressActualPath q)=
      printedPairAllOldSlot S (scheduleLadder L r h n).1 (prefixRead n (S.words r n) q) := by
  rw [printedPairAllOldSlot_at_rung,printedPairAddressOldSlot,prefixRead,prefixRead,Equiv.symm_apply_apply]
  rfl

theorem printedPairAllControlSlot_path (r : Rank a) (h : IsSuccLimit r.1) (n i : ℕ) :
    prefixRead n (S.words r n) (printedPairAddressFixedControlPath i)=
      printedPairAllControlSlot S (scheduleLadder L r h n).1 i :=
  (printedPairAllControlSlot_at_rung S r h n i).symm

include S in
theorem printedPairNoOccurrence_of_limit (r : Rank a) (h : IsSuccLimit r.1) :
    ¬ Nonempty (Occurrence L r) := by
  rintro ⟨o⟩
  obtain ⟨p,hp⟩ := S.successors o.limit o.isLimit o.index
  have e := hp.trans o.atRank
  exact (not_isSuccLimit_succ p) (by rwa [←e,←Order.succ_eq_add_one] at h)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAllOldSlot_parent
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAllControlSlot_parent
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAllOldSlot_path
