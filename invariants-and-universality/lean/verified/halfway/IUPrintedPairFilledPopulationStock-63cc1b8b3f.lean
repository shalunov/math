import IUPrintedPairFreeSlotGeometryStock
import IUPrintedPairAllSuccessorSepStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

/-- The two off-roster addressed types have different positive tags.
All free cells keep their actual local digit; true finite-prefix
markers use the sole marker tag instead. -/
def printedPairMarkerPayload (p : Rank a) : ℕ→Bool :=
  fun j=>decide (j=printedPairAllControlSlot S p 1)

def printedPairFreePayload (p : Rank a) (n : ℕ) : ℕ→Bool :=
  fun j=>decide (j=printedPairAllControlSlot S p 1 ∨ j=printedPairAllControlSlot S p (n+2))

def printedPairFinishedAuxAt (x : Diagram D) {r : Rank a} (c : Shape r) :
    (ℕ→c.Entry)→ℕ→c.Entry :=
  match c with
  | .base _ => id
  | .limit _ _ _ => id
  | .successor p h pa => fun z i=>
      if printedPairActualMarkerSlot S r i then printedPairMarkerPayload S p.1
      else if printedPairFreeSlot S r i then printedPairFreePayload S p.1 (printedPairFreeSlotDigit S r i)
      else printedPairAllSepPayload S x (.successor p h pa) z i

def printedPairFinishedAux (x z : Diagram D) : Diagram D :=
  fun r=>printedPairFinishedAuxAt S x ((printedDiagramSpec S).shape r) (z r)

def printedPairFilled (x z : Diagram D) : Diagram D :=
  printedPairAllRankPopulation S x (printedPairFinishedAux S x z)

theorem printedPairFinishedAux_continuous :
    Continuous (fun q : Diagram D×Diagram D=>printedPairFinishedAux S q.1 q.2) := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro i
  have h (c : Shape r) :
      Continuous (fun q : Diagram D×(ℕ→c.Entry)=>printedPairFinishedAuxAt S q.1 c q.2 i) := by
    cases c with
    | base => exact (continuous_apply i).comp continuous_snd
    | limit => exact (continuous_apply i).comp continuous_snd
    | successor p he pa =>
      by_cases hM : printedPairActualMarkerSlot S r i
      · simpa only [printedPairFinishedAuxAt,ite_eq_left hM] using
          (continuous_const : Continuous (fun _ : Diagram D×(ℕ→ℕ→Bool)=>printedPairMarkerPayload S p.1))
      by_cases hF : printedPairFreeSlot S r i
      · simpa only [printedPairFinishedAuxAt,ite_eq_right hM,ite_eq_left hF] using
          (continuous_const : Continuous (fun _ : Diagram D×(ℕ→ℕ→Bool)=>
            printedPairFreePayload S p.1 (printedPairFreeSlotDigit S r i)))
      simp only [printedPairFinishedAuxAt,ite_eq_right hM,ite_eq_right hF,printedPairAllSepPayload]
      by_cases hA : ∃ j,printedPairUpperSeparatorEmbedding S r j=i
      · obtain ⟨j,e⟩ := hA
        have H (q : Diagram D×(ℕ→ℕ→Bool)) :
            (extend (printedPairUpperSeparatorEmbedding S r)
              (fun k=>printedPairAllSeparatorSignature S p.1 k ((printedDiagramSpec S).shape p.1)
                (q.1 p.1 k)) q.2) i=
              printedPairAllSeparatorSignature S p.1 j ((printedDiagramSpec S).shape p.1) (q.1 p.1 j) := by
          rw [←e,(printedPairUpperSeparatorEmbedding S r).injective.extend_apply]
        simp only [H]
        exact (printedPairAllSeparatorSignature_continuous S p.1 j _).comp
          ((continuous_apply j).comp ((continuous_apply p.1).comp continuous_fst))
      · simp only [Function.extend_apply' _ _ _ hA]
        exact (continuous_apply i).comp continuous_snd
  exact (h _).comp (continuous_fst.prodMk ((continuous_apply r).comp continuous_snd))

theorem printedPairFilled_continuous :
    Continuous (fun q : Diagram D×Diagram D=>printedPairFilled S q.1 q.2) :=
  (printedPairAllRankPopulation_continuous S).comp
    (continuous_fst.prodMk (printedPairFinishedAux_continuous S))

theorem printedPairFilled_reflects_raw (x y z w : Diagram D)
    (h : printedPairFilled S x z=printedPairFilled S y w) : x=y :=
  printedPairAllRankPopulation_reflects_raw S x y _ _ h

private theorem filledMarker_read (x z : Diagram D) (r : Rank a) (p : Before r)
    (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (i : ℕ)
    (hM : printedPairActualMarkerSlot S r i) :
    Eq.mp (congrArg Shape.Entry e) (printedPairFilled S x z r i)=printedPairMarkerPayload S p.1 := by
  have hb := printedPairActualMarkerSlot_broad S r i hM
  have hO : ¬∃ j,printedPairAllOldSlot S r j=i := by
    rintro ⟨j,rfl⟩
    exact printedPairAfterZeroFork_ne_old S r j hb
  have hC : ¬∃ j,printedPairAllControlSlot S r j=i := by
    rintro ⟨j,rfl⟩
    exact printedPairAfterZeroFork_ne_control S r j hb
  unfold printedPairFilled
  rw [printedPairAllRankPopulation_other _ _ _ _ _ hO hC]
  have H (c : Shape r) (e' : c=.successor p hs pa) (v : ℕ→c.Entry) :
      Eq.mp (congrArg Shape.Entry e') (printedPairPopulationOtherEntry c i (printedPairFinishedAuxAt S x c v i))=
        printedPairMarkerPayload S p.1 := by
    subst c
    simp [printedPairPopulationOtherEntry,printedPairFinishedAuxAt,hM]
  exact H _ e (z r)

theorem printedPairFilled_free_read (x z : Diagram D) (r : Rank a) (p : Before r)
    (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (i : ℕ)
    (hF : printedPairFreeSlot S r i) :
    Eq.mp (congrArg Shape.Entry e) (printedPairFilled S x z r i)=
      printedPairFreePayload S p.1 (printedPairFreeSlotDigit S r i) := by
  have hO : ¬∃ j,printedPairAllOldSlot S r j=i := fun ⟨j,h⟩=>hF.1 ⟨j,h.symm⟩
  have hC : ¬∃ j,printedPairAllControlSlot S r j=i := fun ⟨j,h⟩=>hF.2.1 ⟨j,h.symm⟩
  unfold printedPairFilled
  rw [printedPairAllRankPopulation_other _ _ _ _ _ hO hC]
  have H (c : Shape r) (e' : c=.successor p hs pa) (v : ℕ→c.Entry) :
      Eq.mp (congrArg Shape.Entry e') (printedPairPopulationOtherEntry c i (printedPairFinishedAuxAt S x c v i))=
        printedPairFreePayload S p.1 (printedPairFreeSlotDigit S r i) := by
    subst c
    simp [printedPairPopulationOtherEntry,printedPairFinishedAuxAt,hF,hF.2.2.2]
  exact H _ e (z r)

theorem printedPairFilled_separator_read (x z : Diagram D) (r : Rank a) (p : Before r)
    (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry e) (printedPairFilled S x z r (printedPairUpperSeparatorSlot S r i))=
      printedPairAllSeparatorSignature S p.1 i ((printedDiagramSpec S).shape p.1) (x p.1 i) := by
  let j := printedPairUpperSeparatorSlot S r i
  have hO : ¬∃ k,printedPairAllOldSlot S r k=j := by
    rintro ⟨k,hk⟩
    exact printedPairUpperSeparatorSlot_ne_old S r i k hk.symm
  have hC : ¬∃ k,printedPairAllControlSlot S r k=j := by
    rintro ⟨k,hk⟩
    exact printedPairUpperSeparatorSlot_ne_control S r i k hk.symm
  have hN : ¬printedPairActualMarkerSlot S r j := fun h=>
    printedPairUpperSeparatorSlot_ne_fork S r i (printedPairActualMarkerSlot_broad S r j h)
  have hF : ¬printedPairFreeSlot S r j := fun h=>h.2.2.1 ⟨i,rfl⟩
  unfold printedPairFilled
  rw [printedPairAllRankPopulation_other _ _ _ _ _ hO hC]
  have H (c : Shape r) (e' : c=.successor p hs pa) (v : ℕ→c.Entry) :
      Eq.mp (congrArg Shape.Entry e') (printedPairPopulationOtherEntry c j (printedPairFinishedAuxAt S x c v j))=
        printedPairAllSeparatorSignature S p.1 i ((printedDiagramSpec S).shape p.1) (x p.1 i) := by
    subst c
    simp only [printedPairFinishedAuxAt,ite_eq_right hN,ite_eq_right hF,printedPairPopulationOtherEntry,
      id_eq,printedPairAllSepPayload]
    rw [show j=(printedPairUpperSeparatorEmbedding S r) i from rfl,
      (printedPairUpperSeparatorEmbedding S r).injective.extend_apply]
    rfl
  exact H _ e (z r)

theorem printedPairFilled_marker_read (x z : Diagram D) (r : Rank a) (p : Before r)
    (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (i : ℕ)
    (hM : printedPairActualMarkerSlot S r i) :
    Eq.mp (congrArg Shape.Entry e) (printedPairFilled S x z r i)=printedPairMarkerPayload S p.1 :=
  filledMarker_read S x z r p hs pa e i hM

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_continuous
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_free_read
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_separator_read
