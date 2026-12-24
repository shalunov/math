import IUPrintedActualMasterBankStock
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def ActualMasterBank.adjacentDiagram (A : ActualMasterBank U S k) (l b : Bool) :
    Diagram (printedDiagramSpec S) :=
  (U.endpointPair l).exactChartDiagram S k b (actualAmalgamAdjacent A.readFields.actualAmalgam l)

theorem ActualMasterBank.adjacentDiagram_eq (A : ActualMasterBank U S k) (l b : Bool) :
    A.adjacentDiagram l b=A.readFields.rawDiagram l b :=
  A.readFields.actualAmalgam_readField l b

theorem ActualMasterBank.adjacent_rawBit (A : ActualMasterBank U S k)
    (q r : Rank a) (h : q.1+1=r.1) (l b : Bool) (i j : ℕ) :
    occurrenceReadRaw (U.endpointPair l) S k (A.adjacentDiagram l) (.bit b q r h i j)=
      A (.bit q r h (Quot.mk _ (l,b,i,j))) := by
  obtain ⟨p,hq,e⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
  rw [occurrenceReadRaw_bit _ _ _ _ _ _ ⟨q,hq⟩ _ _ _ p e,A.adjacentDiagram_eq,
    A.readFields.cast_rawDiagram l b r i _ e]
  rfl

theorem ActualMasterBank.adjacent_rawPayload (A : ActualMasterBank U S k)
    (r : Rank a) (h : r.1=0) (l b : Bool) (i : ℕ) :
    occurrenceReadRaw (U.endpointPair l) S k (A.adjacentDiagram l) (.base b r h i)=
      A (.payload r h (Quot.mk _ (l,b,i))) := by
  let e := shape_at_base ((printedDiagramSpec S).shape r) h
  rw [occurrenceReadRaw_base _ _ _ _ _ _ _ _ e,A.adjacentDiagram_eq,
    A.readFields.cast_rawDiagram l b r i _ e]
  rfl

theorem ActualMasterBank.adjacent_rawPath (A : ActualMasterBank U S k)
    (r : Rank a) (h : IsSuccLimit r.1) (l b : Bool) (i : ℕ) :
    occurrenceReadRaw (U.endpointPair l) S k (A.adjacentDiagram l) (.path b r h i)=
      U.actualSitePathWarp S k r h (l,b,i) (A (.path r h (Quot.mk _ (l,b,i)))) := by
  let e := scheduleShape_limit S r h
  rw [occurrenceReadRaw_path _ _ _ _ _ _ _ _ _ _ e,A.adjacentDiagram_eq,
    A.readFields.cast_rawDiagram l b r i _ e]
  simp only [GlobalDiagramFields.rawEntry,GlobalDiagramFields.rawPath,actualSitePathWarp,
    ActualMasterBank.readFields]
  by_cases h' : (l && !b)=true <;> simp [h'] <;> rfl

theorem ActualMasterBank.independent_read_side (A : ActualMasterBank U S k) (l : Bool) :
    (if l then (independentEndpointView A.readFields.actualAmalgam).right
      else (independentEndpointView A.readFields.actualAmalgam).left) = A.adjacentDiagram l l := by
  cases l
  · exact (independentEndpointView_reads _).1
  · exact (independentEndpointView_reads _).2

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.ActualMasterBank.adjacent_rawBit
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.ActualMasterBank.independent_read_side