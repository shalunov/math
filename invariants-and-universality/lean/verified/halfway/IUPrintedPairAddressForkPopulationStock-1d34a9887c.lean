import IUPrintedPairAllRankPopulationStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Equiv Function Ordinal Order Set
open scoped Classical
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

/-- A finite actual scheduled word is strictly on the marker lane
exactly after first choosing the zero fork below a nonempty old
prefix. A true-positive fork is reserved for a different lane. -/
def printedPairAfterZeroFork (r : Rank a) (i : ℕ) : Prop :=
  ∃ o : Occurrence L r,∃ j : Fin (o.index+1),0<j.1 ∧
    (S.words o.limit o.index).symm i j=boolProdNatEquivNat (true,0) ∧
    ∀ k : Fin (o.index+1),k.1<j.1 →
      (boolProdNatEquivNat.symm ((S.words o.limit o.index).symm i k)).1=false

theorem printedPairAfterZeroFork_only_address_successor (r : Rank a) (i : ℕ)
    (h : printedPairAfterZeroFork S r i) : ∃ p,p+1=r.1 := by
  obtain ⟨o,-⟩ := h
  obtain ⟨p,hp⟩ := S.successors o.limit o.isLimit o.index
  exact ⟨p,hp.trans o.atRank⟩

theorem printedPairAfterZeroFork_ne_old (r : Rank a) (i : ℕ) :
    ¬printedPairAfterZeroFork S r (printedPairAllOldSlot S r i) := by
  rintro ⟨o,j,_,hj,_⟩
  rw [printedPairAllOldSlot_at S r o,printedPairAddressOldSlot,Equiv.symm_apply_apply,
    printedPairAddressOldWord] at hj
  exact Bool.false_ne_true (congrArg Prod.fst (boolProdNatEquivNat.injective hj))

theorem printedPairAfterZeroFork_ne_control (r : Rank a) (i : ℕ) :
    ¬printedPairAfterZeroFork S r (printedPairAllControlSlot S r i) := by
  rintro ⟨o,j,hj,_,he⟩
  have hh := he (0 : Fin (o.index+1)) hj
  rw [printedPairAllControlSlot_at S r o,printedPairAddressFixedControlSlot,prefixRead,
    Equiv.symm_apply_apply] at hh
  change (boolProdNatEquivNat.symm (boolProdNatEquivNat (true,2*i+1))).1=false at hh
  rw [Equiv.symm_apply_apply] at hh
  exact Bool.false_ne_true hh.symm

theorem printedPairAfterZeroFork_on_marker_rung (r : Rank a) (hr : IsSuccLimit r.1)
    (n : ℕ) (p : PrintedPairFiniteWord) (hn : p.1+1≤n) :
    printedPairAfterZeroFork S (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) (printedPairAddressMarkerPath p)) := by
  let o : Occurrence L (scheduleLadder L r hr n).1 := ⟨r,hr,n,rfl⟩
  let j : Fin (o.index+1) := ⟨p.1+1,Nat.lt_succ_of_le hn⟩
  refine ⟨o,j,Nat.zero_lt_succ _,?_,?_⟩
  · change (S.words r n).symm (S.words r n (fun k=>printedPairAddressMarkerPath p k.1))
      ⟨p.1+1,Nat.lt_succ_of_le hn⟩=_
    rw [Equiv.symm_apply_apply]
    simp [printedPairAddressMarkerPath]
  · intro k hk
    change (boolProdNatEquivNat.symm ((S.words r n).symm
      (S.words r n (fun m=>printedPairAddressMarkerPath p m.1)) k)).1=false
    rw [Equiv.symm_apply_apply]
    have hlt : k.1<p.1+1 := hk
    simp only [printedPairAddressMarkerPath,dite_eq_left hlt,Equiv.symm_apply_apply]

theorem printedPairAddressMarkerSlot_before_fork (r : Rank a) (hr : IsSuccLimit r.1)
    (n : ℕ) (p : PrintedPairFiniteWord) (hn : n<p.1+1) :
    prefixRead n (S.words r n) (printedPairAddressMarkerPath p) =
      printedPairAllOldSlot S (scheduleLadder L r hr n).1
        (S.words r n (fun i=>p.2 ⟨i.1,(Nat.lt_succ_iff.mp i.2).trans_lt hn⟩)) := by
  rw [printedPairAllOldSlot_at_rung,printedPairAddressOldSlot,prefixRead,Equiv.symm_apply_apply]
  apply congrArg (S.words r n)
  funext i
  exact printedPairAddressMarkerPath_on_prefix p ⟨i.1,(Nat.lt_succ_iff.mp i.2).trans_lt hn⟩

/-- On the addressed zero-fork lane, build the actual marker
continuation payload on one fixed predecessor control. Else preserve
the supplied unreserved payload. No claim of raw injectivity
between different addressed parents is made for these bit streams. -/
def printedPairAddressForkPayload {r : Rank a} (cs : Shape r) : cs.Entry→cs.Entry :=
  match cs with
  | .base _ => id
  | .successor p _ _ => fun _ j=>decide (j=printedPairAllControlSlot S p.1 1)
  | .limit _ _ _ => id

def printedPairAddressForkAuxiliary (z : Diagram D) : Diagram D :=
  fun r i=> if printedPairAfterZeroFork S r i then
    printedPairAddressForkPayload S ((printedDiagramSpec S).shape r) (z r i)
  else z r i

theorem printedPairAddressForkAuxiliary_continuous :
    Continuous (printedPairAddressForkAuxiliary S) := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro i
  by_cases h : printedPairAfterZeroFork S r i
  · have H (cs : Shape r) : Continuous (printedPairAddressForkPayload S cs) := by
      cases cs
      · exact continuous_id
      · exact continuous_const
      · exact continuous_id
    simpa only [printedPairAddressForkAuxiliary,ite_eq_left h,Function.comp_def] using
      (H _).comp ((continuous_apply i).comp (continuous_apply r))
  · simpa only [printedPairAddressForkAuxiliary,ite_eq_right h,Function.comp_def] using
      (continuous_apply i : Continuous (fun x : ℕ→((printedDiagramSpec S).shape r).Entry=>x i)).comp
        (continuous_apply r : Continuous (fun x : Diagram D=>x r))

theorem printedPairPopulation_forkSuccessor (x z : Diagram D) (r : Rank a)
    (p : Before r) (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (i : ℕ)
    (h : printedPairAfterZeroFork S r i) :
    Eq.mp (congrArg Shape.Entry e)
      (printedPairAllRankPopulation S x (printedPairAddressForkAuxiliary S z) r i)=
      fun j=>decide (j=printedPairAllControlSlot S p.1 1) := by
  have ho : ¬∃ j,printedPairAllOldSlot S r j=i := by
    rintro ⟨j,rfl⟩
    exact printedPairAfterZeroFork_ne_old S r j h
  have hc : ¬∃ j,printedPairAllControlSlot S r j=i := by
    rintro ⟨j,rfl⟩
    exact printedPairAfterZeroFork_ne_control S r j h
  rw [printedPairAllRankPopulation_other _ _ _ _ _ ho hc,printedPairAddressForkAuxiliary,ite_eq_left h]
  have E (c : Shape r) (e' : c=.successor p hs pa) (v : c.Entry) :
      Eq.mp (congrArg Shape.Entry e')
        (printedPairPopulationOtherEntry c i (printedPairAddressForkPayload S c v))=
        fun j=>decide (j=printedPairAllControlSlot S p.1 1) := by
    subst c
    rfl
  exact E _ e _

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAfterZeroFork_on_marker_rung
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairPopulation_forkSuccessor
