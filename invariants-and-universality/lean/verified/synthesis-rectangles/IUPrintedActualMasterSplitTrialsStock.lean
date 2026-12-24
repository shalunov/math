import IUPrintedActualMasterBankStock
import IUPrintedActualMixedSplitWithOwnersStock
universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option linter.style.haveILetI false
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def ActualMasterSite.splitLabel (gap : PrintedWidthTwo (L:=L) a) :
    ActualMasterSite U S k→Option PrintedMixedSplitCoordinate := by
  intro x
  cases x with
  | bit q r h x =>
    by_cases e : r=k
    · subst r
      exact some (.inl (U.incomingPhysicalNameOnQuotient S gap k q h x))
    · by_cases f : q=k
      · subst q
        exact some (.inl (.window (U.firstPhysicalNameOnQuotient S gap k r h.symm x)))
      · exact none
  | payload r h x =>
    by_cases e : r=k
    · subst r
      exact some (.inr (.inl (U.splitPhysicalNameOnVertexQuotient S gap k x)))
    · exact none
  | path r h x =>
    by_cases e : r=k
    · subst r
      exact some (.inr (.inr (U.splitPhysicalNameOnVertexQuotient S gap k x)))
    · exact none

def ActualSplitTrialReservoir.incomingSite {l b : Bool} (R : ActualSplitTrialReservoir U l b)
    (p : (scheduleNode S k).physicalParent) (n : ℕ) (q : Rank a) (h : q.1+1=k.1) (i : ℕ) :
    ActualMasterSite U S k :=
  .bit q k h (Quot.mk _ (l,b,R.raw U S k p n,i))

theorem ActualSplitTrialReservoir.incomingSite_label (gap : PrintedWidthTwo (L:=L) a)
    {l b : Bool} (R : ActualSplitTrialReservoir U l b) (p : (scheduleNode S k).physicalParent)
    (n : ℕ) (q : Rank a) (h : q.1+1=k.1) (i : ℕ) :
    (R.incomingSite p n q h i).splitLabel gap=
      some ((PrintedMixedSplitPort.incoming i).coordinate R.role ((scheduleNode S k).physicalParentCode p) n) := by
  simp only [ActualSplitTrialReservoir.incomingSite,ActualMasterSite.splitLabel,dite_eq_left rfl]
  change some (Sum.inl (.incoming (U.splitPhysicalName S k (l,b,R.raw U S k p n)) i) : PrintedMixedSplitCoordinate)=_
  rw [R.raw_identity p n]
  rfl

def ActualSplitTrialReservoir.outgoingSite {l b : Bool} (R : ActualSplitTrialReservoir U l b)
    (p : (scheduleNode S k).physicalParent) (n : ℕ) (r : Rank a) (h : r.1=k.1+1) (i : ℕ) :
    ActualMasterSite U S k :=
  .bit k r h.symm (Quot.mk _ (l,b,i,R.raw U S k p n))

theorem ActualSplitTrialReservoir.outgoingSite_label (gap : PrintedWidthTwo (L:=L) a)
    {l b : Bool} (R : ActualSplitTrialReservoir U l b) (p : (scheduleNode S k).physicalParent)
    (n : ℕ) (r : Rank a) (h : r.1=k.1+1) (i : ℕ) :
    (R.outgoingSite p n r h i).splitLabel gap=
      some ((PrintedMixedSplitPort.outgoing (R.upperPort S k r h i)).coordinate R.role
        ((scheduleNode S k).physicalParentCode p) n) := by
  have he : r≠k := fun e=>(lt_add_one k.1).ne ((congrArg Subtype.val e).symm.trans h)
  simp only [ActualSplitTrialReservoir.outgoingSite,ActualMasterSite.splitLabel,dite_eq_right he]
  change some (Sum.inl (.window (U.firstPhysicalBitName S k r h (l,b,i,R.raw U S k p n))) : PrintedMixedSplitCoordinate)=_
  rw [R.upperPort_identity r h p i n]
  rfl

def ActualSplitTrialReservoir.payloadSite {l b : Bool} (R : ActualSplitTrialReservoir U l b)
    (p : (scheduleNode S k).physicalParent) (n : ℕ) (h : k.1=0) : ActualMasterSite U S k :=
  .payload k h (Quot.mk _ (l,b,R.raw U S k p n))

theorem ActualSplitTrialReservoir.payloadSite_label (gap : PrintedWidthTwo (L:=L) a)
    {l b : Bool} (R : ActualSplitTrialReservoir U l b) (p : (scheduleNode S k).physicalParent)
    (n : ℕ) (h : k.1=0) :
    (R.payloadSite p n h).splitLabel gap=
      some (PrintedMixedSplitPort.payload.coordinate R.role ((scheduleNode S k).physicalParentCode p) n) := by
  simp only [ActualSplitTrialReservoir.payloadSite,ActualMasterSite.splitLabel,dite_eq_left rfl]
  change some (Sum.inr (.inl (U.splitPhysicalName S k (l,b,R.raw U S k p n))) : PrintedMixedSplitCoordinate)=_
  rw [R.raw_identity p n]
  rfl

def ActualSplitTrialReservoir.pathSite {l b : Bool} (R : ActualSplitTrialReservoir U l b)
    (p : (scheduleNode S k).physicalParent) (n : ℕ) (h : IsSuccLimit k.1) : ActualMasterSite U S k :=
  .path k h (Quot.mk _ (l,b,R.raw U S k p n))

theorem ActualSplitTrialReservoir.pathSite_label (gap : PrintedWidthTwo (L:=L) a)
    {l b : Bool} (R : ActualSplitTrialReservoir U l b) (p : (scheduleNode S k).physicalParent)
    (n : ℕ) (h : IsSuccLimit k.1) :
    (R.pathSite p n h).splitLabel gap=
      some (PrintedMixedSplitPort.path.coordinate R.role ((scheduleNode S k).physicalParentCode p) n) := by
  simp only [ActualSplitTrialReservoir.pathSite,ActualMasterSite.splitLabel,dite_eq_left rfl]
  change some (Sum.inr (.inr (U.splitPhysicalName S k (l,b,R.raw U S k p n))) : PrintedMixedSplitCoordinate)=_
  rw [R.raw_identity p n]
  rfl

theorem ActualSplitTrialReservoir.actualMaster_path_reads {l b : Bool}
    (R : ActualSplitTrialReservoir U l b) (A : ActualMasterBank U S k)
    (p : (scheduleNode S k).physicalParent) (n : ℕ) (h : IsSuccLimit k.1) :
    A.readFields.rawPath k h l b (R.raw U S k p n)=A (R.pathSite p n h) := by
  simp [GlobalDiagramFields.rawPath,ActualMasterBank.readFields,ActualSplitTrialReservoir.pathSite,
    U.switchWholeTower_path_fixed S k k h le_rfl]

/-- Source tests live on the same actual free product as the
nonbit KU tests. Each supplied port is a real incoming, outgoing,
bottom or path coordinate as witnessed by the four readouts above. -/
theorem residual_actualMaster_splitTrials (gap : PrintedWidthTwo (L:=L) a)
    {F : Type v} [Finite F] (role : PrintedSplitRole) (p : ℕ)
    (port : F↪PrintedMixedSplitPort) (s : ℕ→F→ActualMasterSite U S k)
    (hS : ∀ n i,(s n i).splitLabel gap=some ((port i).coordinate role p n))
    (V : ∀ n i,Set ((s n i).Fibre))
    (hV : ∀ n i,IsOpen (V n i)) (hNE : ∀ n i,(V n i).Nonempty) :
    {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ i,A (s n i)∈V n i}∈residual _ := by
  apply eventually_countable_forall.mpr
  intro N
  apply printedMixedFreshTrial_residual ActualMasterSite.Fibre s V hV hNE
    (fun n i j e=>port.injective ((PrintedMixedSplitPort.coordinate_injective role p n)
      (Option.some.inj ((hS n i).symm.trans ((congrArg (ActualMasterSite.splitLabel gap) e).trans (hS n j))))))
    (fun j=>((j.splitLabel gap).map PrintedMixedSplitCoordinate.index).getD 0) _ N
  intro n i
  rw [hS n i]
  exact (port i).coordinate_index role p n

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.ActualSplitTrialReservoir.outgoingSite_label
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.residual_actualMaster_splitTrials