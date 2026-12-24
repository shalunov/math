import IUPrintedPairAllRankPopulationStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Equiv Ordinal Order Function
open scoped Classical
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)

/-- A separator directly after a limit writes its old path on the
literal countable marker roster. Each bit reads only the finite
word attached to that column. The two control tags distinguish
it from all singleton-tag rows. -/
def printedPairLimitTraceRow (r : Rank a) (p : ℕ→ℕ) (j : ℕ) : Bool :=
  if j=printedPairAllControlSlot S r 0 ∨ j=printedPairAllControlSlot S r 1 then true
  else if (pairOrdinarySlot.symm j).1=1 then
    let w := printedPairLimitMarkerWords (pairOrdinarySlot.symm j).2
    decide (∀ i : Fin (w.1+1),w.2 i=p i.1)
  else false

theorem printedPairLimitTraceRow_marker_read (r : Rank a) (hr : IsSuccLimit r.1)
    (p : ℕ→ℕ) (w : PrintedPairFiniteWord) :
    printedPairLimitTraceRow S r p
      (printedPairPopulationAtLimitMarker (printedPairLimitMarkerWords.symm w))=true ↔
      ∀ i : Fin (w.1+1),w.2 i=p i.1 := by
  have e : ¬(printedPairPopulationAtLimitMarker (printedPairLimitMarkerWords.symm w)=
      printedPairAllControlSlot S r 0 ∨
      printedPairPopulationAtLimitMarker (printedPairLimitMarkerWords.symm w)=
        printedPairAllControlSlot S r 1) :=
    fun h=>h.elim (printedPairPopulationAtLimitMarker_ne_control S r hr _ 0)
      (printedPairPopulationAtLimitMarker_ne_control S r hr _ 1)
  rw [printedPairLimitTraceRow,ite_eq_right e]
  have hj : pairOrdinarySlot.symm
      (printedPairPopulationAtLimitMarker (printedPairLimitMarkerWords.symm w))=
        (1,printedPairLimitMarkerWords.symm w) := pairOrdinarySlot.symm_apply_apply _
  have h1 := congrArg Prod.fst hj
  rw [ite_eq_left h1]
  have h2 : printedPairLimitMarkerWords (pairOrdinarySlot.symm
      (printedPairPopulationAtLimitMarker (printedPairLimitMarkerWords.symm w))).2=w := by
    rw [hj,Equiv.apply_symm_apply]
  rw [h2]
  exact Iff.of_eq decide_eq_true_eq

theorem printedPairLimitTraceRow_control_read (r : Rank a) (hr : IsSuccLimit r.1) (p : ℕ→ℕ) (j : ℕ) :
    printedPairLimitTraceRow S r p (printedPairAllControlSlot S r j)=true ↔ j=0 ∨ j=1 := by
  by_cases e : j=0 ∨ j=1
  · rcases e with rfl|rfl
    · rw [printedPairLimitTraceRow,ite_eq_left (Or.inl rfl)]
      exact iff_of_true rfl (Or.inl rfl)
    · rw [printedPairLimitTraceRow,ite_eq_left (Or.inr rfl)]
      exact iff_of_true rfl (Or.inr rfl)
  · have hn : ¬(printedPairAllControlSlot S r j=printedPairAllControlSlot S r 0 ∨
          printedPairAllControlSlot S r j=printedPairAllControlSlot S r 1) := by
      rintro (h|h)
      · exact e (Or.inl (printedPairAllControlSlot_injective S r h))
      · exact e (Or.inr (printedPairAllControlSlot_injective S r h))
    rw [printedPairLimitTraceRow,ite_eq_right hn,printedPairAllControlSlot,
      dite_eq_right (printedPairNoOccurrence_of_limit S r hr),Equiv.symm_apply_apply]
    simp [e]

theorem printedPairLimitTraceRow_continuous (r : Rank a) :
    Continuous (printedPairLimitTraceRow S r) := by
  apply continuous_pi
  intro j
  unfold printedPairLimitTraceRow
  split
  · exact continuous_const
  · split
    · let w := printedPairLimitMarkerWords (pairOrdinarySlot.symm j).2
      have hF : IsClopen {p : ℕ→ℕ | ∀ i : Fin (w.1+1),w.2 i=p i.1} := by
        have E (i : Fin (w.1+1)) :
            IsClopen {p : ℕ→ℕ | w.2 i=p i.1} := by
          have ht : IsClopen ({w.2 i} : Set ℕ) := ⟨isClosed_discrete _,isOpen_discrete _⟩
          have eq : {p : ℕ→ℕ | w.2 i=p i.1} = (fun p : ℕ→ℕ=>p i.1) ⁻¹' {w.2 i} := by
            ext p
            exact eq_comm
          rw [eq]
          exact ht.preimage (continuous_apply i.1)
        have hf : {p : ℕ→ℕ | ∀ i : Fin (w.1+1),w.2 i=p i.1} =
            ⋂ i : Fin (w.1+1), {p : ℕ→ℕ | w.2 i=p i.1} := by ext p; simp
        rw [hf]
        exact ⟨isClosed_iInter (fun i=>(E i).isClosed),isOpen_iInter_of_finite (fun i=>(E i).isOpen)⟩
      apply continuous_discrete_rng.mpr
      intro b
      cases b
      · have e : (fun p : ℕ→ℕ=>decide (∀ i : Fin (w.1+1),w.2 i=p i.1)) ⁻¹' {false} =
            {p : ℕ→ℕ | ∀ i : Fin (w.1+1),w.2 i=p i.1}ᶜ := by
          ext p
          simp
        exact e ▸ hF.compl.isOpen
      · have e : (fun p : ℕ→ℕ=>decide (∀ i : Fin (w.1+1),w.2 i=p i.1)) ⁻¹' {true} =
            {p : ℕ→ℕ | ∀ i : Fin (w.1+1),w.2 i=p i.1} := by
          ext p
          simp
        exact e ▸ hF.isOpen
    · exact continuous_const

theorem printedPairLimitTraceRow_injective (r : Rank a) (hr : IsSuccLimit r.1) :
    Injective (printedPairLimitTraceRow S r) := by
  intro p q e
  funext n
  let w : PrintedPairFiniteWord := ⟨n,fun i=>p i.1⟩
  let j := printedPairPopulationAtLimitMarker (printedPairLimitMarkerWords.symm w)
  have h : printedPairLimitTraceRow S r p j=true :=
    (printedPairLimitTraceRow_marker_read S r hr p w).mpr (fun _=>rfl)
  have h' : printedPairLimitTraceRow S r q j=true := (congrFun e j).symm.trans h
  exact (printedPairLimitTraceRow_marker_read S r hr q w).mp h' (Fin.last n)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairLimitTraceRow_continuous
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairLimitTraceRow_injective
