import IUPrintedPairAllRankLaneSlotsStock
import Mathlib.Basic.Denumerable

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Equiv Function Ordinal Order Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 4700000

abbrev PrintedPairFiniteWord := Σ n : ℕ,Word (n+1)

def printedPairLimitMarkerWords : ℕ ≃ PrintedPairFiniteWord := by
  let η : ℕ→PrintedPairFiniteWord := fun i=>⟨i,fun _=>0⟩
  have h : Injective η := fun _ _ e=>congrArg Sigma.fst e
  let _ : Infinite PrintedPairFiniteWord := Infinite.of_injective η h
  exact Classical.choice inferInstance

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

def printedPairPopulationAtLimitMarker (i : ℕ) : ℕ := pairOrdinarySlot (1,i)

theorem printedPairPopulationAtLimitMarker_ne_old (r : Rank a) (h : IsSuccLimit r.1)
    (i j : ℕ) : printedPairPopulationAtLimitMarker i≠printedPairAllOldSlot S r j := by
  rw [printedPairAllOldSlot,dite_eq_right (printedPairNoOccurrence_of_limit S r h)]
  intro e
  have z : (1 : Fin 3)=0 := congrArg Prod.fst (pairOrdinarySlot.injective e)
  exact (by decide : (1 : Fin 3)≠0) z

theorem printedPairPopulationAtLimitMarker_ne_control (r : Rank a) (h : IsSuccLimit r.1)
    (i j : ℕ) : printedPairPopulationAtLimitMarker i≠printedPairAllControlSlot S r j := by
  rw [printedPairAllControlSlot,dite_eq_right (printedPairNoOccurrence_of_limit S r h)]
  intro e
  have z : (1 : Fin 3)=2 := congrArg Prod.fst (pairOrdinarySlot.injective e)
  exact (by decide : (1 : Fin 3)≠2) z

def printedPairPopulationOldBase (q : ℕ→Bool) : ℕ→Bool
  | 0 => false
  | n+1 => q n

def printedPairPopulationControlBase (i : ℕ) : ℕ→Bool
  | 0 => true
  | 1 => false
  | n+2 => decide (n=i)

def printedPairPopulationOtherBase (i : ℕ) : ℕ→Bool
  | 0 => true
  | 1 => true
  | n+2 => decide (n=i)

def printedPairPopulationOldEntry {r : Rank a} (cs : Shape r) : cs.Entry→cs.Entry :=
  match cs with
  | .base _ => printedPairPopulationOldBase
  | .successor p _ _ => fun f =>
      Function.extend (printedPairAllOldEmbedding S p.1) f
        (fun j=>decide (j=printedPairAllControlSlot S p.1 0))
  | .limit _ _ _ => printedPairAddressActualPath

def printedPairPopulationControlEntry {r : Rank a} (cs : Shape r) (i : ℕ) : cs.Entry :=
  match cs with
  | .base _ => printedPairPopulationControlBase i
  | .successor p _ _ => fun j=>decide (j=printedPairAllControlSlot S p.1 (i+2))
  | .limit _ _ _ => printedPairAddressFixedControlPath i

def printedPairPopulationOtherEntry {r : Rank a} (cs : Shape r) (i : ℕ) : cs.Entry→cs.Entry :=
  match cs with
  | .base _ => fun _=>printedPairPopulationOtherBase i
  | .successor _ _ _ => id
  | .limit _ _ _ => fun _=>printedPairAddressMarkerPath (printedPairLimitMarkerWords (pairOrdinarySlot.symm i).2)

theorem printedPairPopulationOldEntry_inj {r : Rank a} (cs : Shape r) :
    Injective (printedPairPopulationOldEntry S cs) := by
  cases cs with
  | base h =>
    intro f g e
    exact funext (fun n=>congrFun e (n+1))
  | successor p h par =>
    intro f g e
    funext j
    have q := congrFun e (printedPairAllOldEmbedding S p.1 j)
    simpa only [printedPairPopulationOldEntry,Embedding.injective,Function.Injective.extend_apply] using q
  | limit => exact printedPairAddressActualPath_injective

private theorem continuous_extend_nat {Z : Type v} [TopologicalSpace Z] {B : Type*} [TopologicalSpace B]
    (e : ℕ↪ℕ) {f g : Z→ℕ→B} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x=>Function.extend e (f x) (g x)) := by
  apply continuous_pi
  intro j
  by_cases h : ∃ i,e i=j
  · obtain ⟨i,rfl⟩ := h
    simpa only [e.injective.extend_apply,Function.comp_def] using (continuous_apply (A:=fun _ : ℕ=>B) i).comp hf
  · simpa only [Function.extend_apply' _ _ _ h,Function.comp_def] using
      (continuous_apply (A:=fun _ : ℕ=>B) j).comp hg

theorem printedPairPopulationOldEntry_continuous {r : Rank a} (cs : Shape r) :
    Continuous (printedPairPopulationOldEntry S cs) := by
  cases cs with
  | base h =>
    apply continuous_pi
    intro n
    cases n
    · exact continuous_const
    · exact continuous_apply _
  | successor p h par =>
    exact continuous_extend_nat _ continuous_id continuous_const
  | limit =>
    refine continuous_pi fun i=>?_ 
    exact (continuous_of_discreteTopology : Continuous (fun n : ℕ=>boolProdNatEquivNat (false,n))).comp
      (continuous_apply i)

theorem printedPairPopulationOtherEntry_continuous {r : Rank a} (cs : Shape r) (i : ℕ) :
    Continuous (printedPairPopulationOtherEntry cs i) := by
  cases cs
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const

/-- One actual raw diagram at all ranks. The two complete injected
lanes are generated here, as are all finite-prefix limit markers.
Only unreserved successor payloads are passed in from the caller.
Both input and auxiliary are raw diagrams in the published carrier. -/
def printedPairAllRankPopulation (x auxiliary : Diagram D) : Diagram D :=
  fun r => Function.extend (printedPairAllOldEmbedding S r)
    (fun i=>printedPairPopulationOldEntry S ((printedDiagramSpec S).shape r) (x r i))
    (Function.extend (printedPairAllControlEmbedding S r) (printedPairPopulationControlEntry S ((printedDiagramSpec S).shape r))
      (fun i=>printedPairPopulationOtherEntry ((printedDiagramSpec S).shape r) i (auxiliary r i)))

theorem printedPairAllRankPopulation_old (x z : Diagram D) (r : Rank a) (i : ℕ) :
    printedPairAllRankPopulation S x z r (printedPairAllOldSlot S r i)=
      printedPairPopulationOldEntry S ((printedDiagramSpec S).shape r) (x r i) :=
  (printedPairAllOldEmbedding S r).injective.extend_apply _ _ i

theorem printedPairAllRankPopulation_control (x z : Diagram D) (r : Rank a) (i : ℕ) :
    printedPairAllRankPopulation S x z r (printedPairAllControlSlot S r i)=
      printedPairPopulationControlEntry S ((printedDiagramSpec S).shape r) i := by
  have h : ¬∃ j,printedPairAllOldEmbedding S r j=printedPairAllControlSlot S r i :=
    fun ⟨j,hj⟩=>printedPairAllOldSlot_ne_control S r j i hj
  unfold printedPairAllRankPopulation
  rw [Function.extend_apply' _ _ _ h]
  exact (printedPairAllControlEmbedding S r).injective.extend_apply _ _ i

theorem printedPairAllRankPopulation_other (x z : Diagram D) (r : Rank a) (i : ℕ)
    (hOld : ¬∃ j,printedPairAllOldSlot S r j=i)
    (hCtrl : ¬∃ j,printedPairAllControlSlot S r j=i) :
    printedPairAllRankPopulation S x z r i =
      printedPairPopulationOtherEntry ((printedDiagramSpec S).shape r) i (z r i) := by
  have hOld' : ¬∃ j, printedPairAllOldEmbedding S r j=i := hOld
  have hCtrl' : ¬∃ j, printedPairAllControlEmbedding S r j=i := hCtrl
  unfold printedPairAllRankPopulation
  rw [Function.extend_apply' _ _ _ hOld']
  exact Function.extend_apply' _ _ _ hCtrl'

theorem printedPairAllRankPopulation_continuous :
    Continuous (fun p : Diagram D×Diagram D=>printedPairAllRankPopulation S p.1 p.2) := by
  apply continuous_pi
  intro r
  unfold printedPairAllRankPopulation
  apply continuous_extend_nat
  · exact continuous_pi fun i=>(printedPairPopulationOldEntry_continuous S _).comp
      ((continuous_apply i).comp ((continuous_apply r).comp continuous_fst))
  · apply continuous_extend_nat
    · exact continuous_const
    · exact continuous_pi fun i=>(printedPairPopulationOtherEntry_continuous _ i).comp
        ((continuous_apply i).comp ((continuous_apply r).comp continuous_snd))

/-- Original inputs are recovered from all routed old entries, even
when raw diagrams have repeated rows and auxiliaries differ. -/
theorem printedPairAllRankPopulation_reflects_raw (x y z w : Diagram D)
    (h : printedPairAllRankPopulation S x z=printedPairAllRankPopulation S y w) : x=y := by
  funext r i
  have e := congrFun (congrFun h r) (printedPairAllOldSlot S r i)
  rw [printedPairAllRankPopulation_old,printedPairAllRankPopulation_old] at e
  exact printedPairPopulationOldEntry_inj S _ e

theorem printedPairAllRankPopulation_old_successor (x z : Diagram D) (r : Rank a)
    (p : Before r) (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (i j : ℕ) :
    (Eq.mp (congrArg Shape.Entry e)
      (printedPairAllRankPopulation S x z r (printedPairAllOldSlot S r i)))
      (printedPairAllOldSlot S p.1 j)=
      (Eq.mp (congrArg Shape.Entry e) (x r i)) j := by
  rw [printedPairAllRankPopulation_old]
  have H (sh : Shape r) (e' : sh=.successor p hs pa) (v : sh.Entry) :
      (Eq.mp (congrArg Shape.Entry e') (printedPairPopulationOldEntry S sh v))
        (printedPairAllOldSlot S p.1 j)=(Eq.mp (congrArg Shape.Entry e') v) j := by
    subst sh
    change Function.extend (printedPairAllOldEmbedding S p.1) v
      (fun k=>decide (k=printedPairAllControlSlot S p.1 0)) (printedPairAllOldEmbedding S p.1 j)=v j
    exact (printedPairAllOldEmbedding S p.1).injective.extend_apply _ _ j
  exact H _ e _

theorem printedPairAllRankPopulation_control_successor (x z : Diagram D) (r : Rank a)
    (p : Before r) (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry e)
      (printedPairAllRankPopulation S x z r (printedPairAllControlSlot S r i))=
      fun j=>decide (j=printedPairAllControlSlot S p.1 (i+2)) := by
  rw [printedPairAllRankPopulation_control]
  have H (sh : Shape r) (e' : sh=.successor p hs pa) :
      Eq.mp (congrArg Shape.Entry e') (printedPairPopulationControlEntry S sh i)=
        fun j=>decide (j=printedPairAllControlSlot S p.1 (i+2)) := by
    subst sh
    rfl
  exact H _ e

theorem printedPairAllRankPopulation_old_limit (x z : Diagram D) (r : Rank a)
    (hr : IsSuccLimit r.1) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr))
      (printedPairAllRankPopulation S x z r (printedPairAllOldSlot S r i))=
      printedPairAddressActualPath
        (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (x r i)) := by
  rw [printedPairAllRankPopulation_old]
  have H (sh : Shape r) (e : sh=.limit hr (scheduleLadder L r hr) (S.words r)) (v : sh.Entry) :
      Eq.mp (congrArg Shape.Entry e) (printedPairPopulationOldEntry S sh v)=
        printedPairAddressActualPath (Eq.mp (congrArg Shape.Entry e) v) := by
    subst sh
    rfl
  exact H _ (scheduleShape_limit S r hr) _

theorem printedPairAllRankPopulation_marker_limit (x z : Diagram D) (r : Rank a)
    (hr : IsSuccLimit r.1) (p : PrintedPairFiniteWord) :
    Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr))
      (printedPairAllRankPopulation S x z r
        (printedPairPopulationAtLimitMarker (printedPairLimitMarkerWords.symm p)))=
      printedPairAddressMarkerPath p := by
  rw [printedPairAllRankPopulation_other]
  · have H (sh : Shape r) (e : sh=.limit hr (scheduleLadder L r hr) (S.words r))
        (i : ℕ) (v : sh.Entry) :
        Eq.mp (congrArg Shape.Entry e) (printedPairPopulationOtherEntry sh i v)=
          printedPairAddressMarkerPath (printedPairLimitMarkerWords (pairOrdinarySlot.symm i).2) := by
      subst sh
      rfl
    rw [H _ (scheduleShape_limit S r hr)]
    simp only [printedPairPopulationAtLimitMarker,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  · rintro ⟨j,hj⟩
    exact printedPairPopulationAtLimitMarker_ne_old S r hr _ j hj.symm
  · rintro ⟨j,hj⟩
    exact printedPairPopulationAtLimitMarker_ne_control S r hr _ j hj.symm

theorem printedPairAllRankPopulation_control_limit (x z : Diagram D) (r : Rank a)
    (hr : IsSuccLimit r.1) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr))
      (printedPairAllRankPopulation S x z r (printedPairAllControlSlot S r i))=
      printedPairAddressFixedControlPath i := by
  rw [printedPairAllRankPopulation_control]
  have H (sh : Shape r) (e : sh=.limit hr (scheduleLadder L r hr) (S.words r)) :
      Eq.mp (congrArg Shape.Entry e) (printedPairPopulationControlEntry S sh i)=
        printedPairAddressFixedControlPath i := by
    subst sh
    rfl
  exact H _ (scheduleShape_limit S r hr)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAllRankPopulation_continuous
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAllRankPopulation_reflects_raw
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAllRankPopulation_marker_limit
