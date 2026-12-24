import IUPrintedActualMasterLiteralSpecialStock
import IUPrintedFreeMasterLiteralOrdinaryTrialsFused
import IUPrintedActualAdjacentBottomSectionStock
import IUPrintedPairedMatchingTopologyStock
import IUPrintedIndependentEndpointDispatch
import IUPrintedActualIndependentNonbitBridgeStock
import IUPrintedMasterMeetingOuterStock

universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
open IndependentMatching
variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

theorem actualMaster_endpointMeeting [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a) (T : U.ThreeViewBottomTests S k)
    (A : ActualMasterBank U S k) (B : U.ActualNonbitBank S k gap T)
    (hAB : A.readFields.actualAmalgam=B.amalgam U S k gap A.readFields.bits)
    (hT : T.admitsReshuffles U S k B.bottom)
    (hGeom : OrdinaryTrials S k (actualIndependent A)) :
    EndpointMeeting A.readFields.actualAmalgam T := by
  obtain ⟨d,hd,e,_hE,hL,hR⟩ := independent_reindexes_fixed_residual (actualIndependent A) gap
    (masterIndependent_WholeTreePathsDistinct A B hAB) hGeom T.endpoint T.endpointOpen
    (masterIndependent_FiniteBottomSectionsFor A B hAB hT.2)
    (⋂ n,T.endpoint n) (fun _ hd=>hd)
  exact ⟨d,e,mem_iInter.mp hd,hL,hR⟩

theorem reindexesAllResidualTests_from_actualAdjacent_master [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a)
    (G : Set (ActualMasterBank U S k)) (hG : G∈residual _)
    (matchAdjacent : ∀ (T : U.ThreeViewBottomTests S k) (A : ActualMasterBank U S k)
      (B : U.ActualNonbitBank S k gap T),
        A∈G→T.admitsReshuffles U S k B.bottom→
        A.readFields.actualAmalgam=B.amalgam U S k gap A.readFields.bits→
        ∀ l,AdjacentMeeting A.readFields.actualAmalgam T l) :
    U.ReindexesAllResidualTests S k := by
  let R := {A : ActualMasterBank U S k | OrdinaryTrials S k (actualIndependent A)}
  exact reindexesAllResidualTests_from_master_matching gap (G∩R)
    (inter_mem hG (actualIndependent_ordinaryTrials_residual gap))
    (fun T A B hA hT hAB=>matchAdjacent T A B hA.1 hT hAB)
    (fun T A B hA hT hAB=>actualMaster_endpointMeeting gap T A B hAB hT hA.2)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actualMaster_endpointMeeting
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.reindexesAllResidualTests_from_actualAdjacent_master


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
local instance : TopologicalSpace (Equiv.Perm ℕ) := InvariantsUniversality.PolishPermutation.permTopology
namespace CommonMiddleWindow

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

theorem ActualMasterTrialBanks.literalTrials (A : ActualMasterBank U S k)
    (banks : ActualMasterTrialBanks A) (gap : PrintedWidthTwo (L:=L) a) (l : Bool)
    {P₀ : TypedPairFinitePackets a} {V : Set ((U.endpointPair l).ExactPairChart S k)}
    (T : PrintedPairedChronologicalBlueprint S (U.endpointPair l) k (A.adjacentDiagram l) P₀ V) :
    T.LiteralTrials :=
  ⟨ActualMasterTrialBanks.literalOrdinaryTrials A banks gap l T,
    ActualMasterTrialBanks.literalFreshClassTrials A banks l T,
    ActualMasterTrialBanks.literalExistingClassTrials A banks l T⟩

/-- On the very common master chosen for the three requested
residual tests, each adjacent literal chart is movable to its own
test. The frozen payload section is valid even after arbitrary legal
finite reshuffling. This never asserts an open pair projection. -/
theorem actualMaster_adjacentMeeting [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a) (T : U.ThreeViewBottomTests S k)
    (A : ActualMasterBank U S k) (B : U.ActualNonbitBank S k gap T)
    (hAB : A.readFields.actualAmalgam=B.amalgam U S k gap A.readFields.bits)
    (hResh : T.admitsReshuffles U S k B.bottom)
    (banks : ActualMasterTrialBanks A) (l : Bool) : AdjacentMeeting A.readFields.actualAmalgam T l := by
  let P := U.endpointPair l
  let x := A.adjacentDiagram l
  have hz : P.PhysicalPairCompatible S k x :=
    P.rawPairCompatible_of_chart S k (actualAmalgamAdjacent A.readFields.actualAmalgam l)
  have h : PrintedPairedMatchingHypotheses (S:=S) (P:=P) (k:=k) x (T.adjacent l) :=
    ⟨hz,masterAdjacent_pointOwnersDistinct A B hAB l,
      fun n D=>masterAdjacent_finiteBottomSection A B hAB l (hResh.1 l) n D.1,
      fun _ _ => ActualMasterTrialBanks.literalTrials A banks gap l⟩
  obtain ⟨G,hD,_,hMeet⟩ := h.denseGdelta inferInstance gap (T.adjacentOpen l)
    (⋂ n,T.adjacent l n) Subset.rfl
  let e : FiniteIndexMatching := ⟨∅,by simp,by simp⟩
  let empty : TypedPairFinitePackets a :=
    ⟨fun _ _=>e,fun _=>e,fun _ _=>e,fun _ _=>e,fun _ _ _ _=>e,
      fun _ _=>e,fun _ _ _=>e,fun _ _ _=>e⟩
  let _ : Nonempty (P.PolishMatchingCarrier S k) := ⟨(empty.installedMotion P S gap k).toPolish⟩
  obtain ⟨f,hf⟩ := hD.nonempty
  obtain ⟨d,hRead,hd⟩ := hMeet f hf
  exact ⟨d,f.toMotion.side,mem_iInter.mp hd,fun b=>(hRead b).symm⟩

/-- All three views of the one physical master meet an arbitrary
triple of residual tests. This is the unconditional premise needed
for the printed exact-chart disagreement dichotomy. -/
theorem reindexesAllResidualTests_actualMaster [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a) : U.ReindexesAllResidualTests S k := by
  let G := {A : ActualMasterBank U S k | ActualMasterTrialBanks A}
  exact reindexesAllResidualTests_from_actualAdjacent_master gap G (actualMasterTrialBanks_residual gap)
    (fun T A B hA hR hAB l=>actualMaster_adjacentMeeting gap T A B hAB hR hA l)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actualMaster_adjacentMeeting
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.reindexesAllResidualTests_actualMaster
