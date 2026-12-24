import IUPrintedPairedOldReconstructionStock
import IUPrintedMasterChartReadbackStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {k : Rank a} {U : CommonMiddleWindow} {gap : PrintedWidthTwo (L:=L) a}
    {T : U.ThreeViewBottomTests S k}

theorem masterAdjacent_pointOwnersDistinct
    (A : ActualMasterBank U S k) (B : U.ActualNonbitBank S k gap T)
    (hAB : A.readFields.actualAmalgam=B.amalgam U S k gap A.readFields.bits) (l : Bool) :
    (U.endpointPair l).PointOwnersDistinct S k (A.adjacentDiagram l) := by
  intro r h b c _ i j v
  rcases h with h|h
  · have hr : r=actualBottomRank k := Subtype.ext h
    subst r
    let r := actualBottomRank k
    let e := shape_at_base ((printedDiagramSpec S).shape r) rfl
    have E := congrArg (Eq.mp (congrArg Shape.Entry e)) v
    change Eq.mp (congrArg Shape.Entry e) ((U.endpointPair l).exactChartDiagram S k b
      (actualAmalgamAdjacent A.readFields.actualAmalgam l) r i)=
        Eq.mp (congrArg Shape.Entry e) ((U.endpointPair l).exactChartDiagram S k c
          (actualAmalgamAdjacent A.readFields.actualAmalgam l) r j) at E
    rw [hAB] at E
    unfold ActualNonbitBank.amalgam at E
    rw [GlobalDiagramFields.actualAmalgam_readField,GlobalDiagramFields.actualAmalgam_readField,
      GlobalDiagramFields.cast_rawDiagram _ l b r i _ e,
      GlobalDiagramFields.cast_rawDiagram _ l c r j _ e] at E
    have E' : B.bottom (U.actualVertexOwnerAt S k r (l,b,i))=
        B.bottom (U.actualVertexOwnerAt S k r (l,c,j)) := E
    exact U.vertexQuotient_reflectsLocalOwners S k r l b c i j (B.bottomDistinct E')
  · have E : actualAmalgamLimitRead A.readFields.actualAmalgam r h l b i=
        actualAmalgamLimitRead A.readFields.actualAmalgam r h l c j :=
      congrArg (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r h))) v
    rw [hAB] at E
    by_contra ne
    exact B.actual_path_at_sitesDistinct A.readFields.bits r h l b l c i j
      (fun eq=>ne (U.vertexQuotient_reflectsLocalOwners S k r l b c i j eq)) E

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.masterAdjacent_pointOwnersDistinct
