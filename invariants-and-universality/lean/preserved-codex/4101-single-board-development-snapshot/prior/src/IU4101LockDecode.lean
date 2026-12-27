import IU4101LockFrame
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
open IU4101LimitFreshSlot IU4101CanonicalLimitPacket IU4101PathPrefixTransport IU4101CanonicalPaths
open IU4101CanonicalLimitRoster
open IU4101AlignedBottomFresh IU4101BottomWords IU4101CanonicalBottomBank IU4101CanonicalBottomMatches
open IU4101RecordKeyFilter IU4101ActualMixedChild IU4101MixedWarmChild IU4101FreshScalar
open IU4101ActualSuccessorNOR IU4101PhysicalPacketRoster IU4101UpperSemanticPlacement
open IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords IU4101PhysicalCandidate
open IU4101PhysicalLabelWord IU4101PhysicalInteger IU4101MixedPhysicalPlacement IU4101MixedTemplate
open IU4101FreshCanonicalChild IU4101RankLabelledDemands IU4101PhysicalLookupJoin
open IU4101CanonicalObservations IU4101CanonicalDemandTransfer IU4101FirstSuccessorRestriction
open IU4101LowerFamilyPlacement IU4101OrdinalRecordRoster
open IU4101MarkerSpine IU4101BottomOrdinalWire IU4101RawNameCircuit IU4101ZeroPrefix
open IU4101BottomPhysicalPlacement IU4101RestrictionSemanticCongruence IU4101UpperFieldRoster
open IU4101UpperOnlyPlacement IU4101LimitRungClasses
open IU4101LimitBranchInjective IU4101LimitFreeBranch IU4101OrdinalWords IU4101LimitEndpointPlacement
open IU4101PhysicalWordSemantics
open IU4101MarkerOwnership IU4101ParentWordLift IU4101SuccessorRecords
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4101CoreRequestSequence IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101FreezeRoster IU4101ClosedPathFreeze IU4101FiniteTreeExtension IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4101Lock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 17500

variable {P : RawPlan M} {L W U x y : M.obj} {w p q : N M}

variable {B C E d : M.obj} {r t a b c e i j n : N M}

def Agrees (P : RawPlan M) (B C E d : M.obj) (r a b : N M) :=
  physicalLabel a = physicalLabel b ∧ SemanticWord P B C E d r (physicalWord P a) (physicalWord P b)

theorem parse_record (sa : active P (sRank a)) (ra : active P (rRank a))
    (pre : IU4102.succ (rank P.I (sRank a)) (rank P.I (rRank a)))
    (sr : sRank a = sRank b) (rr : rRank a = rRank b)
    (h : Agrees P B C E d (rRank a) a b) : SemanticRecord P B C E d a b := by
  have g := frame h.1
  have base := front g h.2 (zle _)
  rw [word_prefix_zero,word_prefix_zero] at base
  have par (hz : lo (parentPart a) ≠ 0) :
      SemanticWord P B C E d (rRank a) (liftedParent P a) (liftedParent P b) ∧
      SemanticWord P B C E d (rRank a) (main a) (main b) := by
    have z := base
    rw [initialWord,initialWord,ite_eq_right hz,ite_eq_right (mt g.parent.mpr hz)] at z
    exact unpack (by rw [liftedParent,liftedParent,lo_tab,lo_tab,(g.optional hz).2]) g.mainLen z
  refine ⟨g.scalar,g.parent,fun z => ⟨(g.optional z).1,(par z).1⟩,?_,g.count,?_⟩
  · by_cases hz : lo (parentPart a) = 0
    · rwa [initialWord,initialWord,ite_eq_left hz,ite_eq_left (g.parent.mp hz)] at base
    exact (par hz).2
  · intro j jh
    have z := front g h.2 (Sle.mpr jh)
    rw [word_prefix_succ,word_prefix_succ] at z
    have len := frame_len P g (.inr jh)
    obtain ⟨u,v⟩ := unpack (by rw [snoc_len,snoc_len,len]) (g.lengths j jh).2 z
    have m := (unsnoc len u).2
    unfold entryMarker at m
    rw [← sr,← rr] at m
    have key := (mark_owner sa sa ra (.inl pre) (.inl pre) _ _ m).2
    exact ⟨by unfold keyAt; rw [← sr]; exact key,(g.lengths j jh).1,v⟩

theorem parse_packet (sa : active P (sRank a)) (ra : active P (rRank a))
    (pre : IU4102.succ (rank P.I (sRank a)) (rank P.I (rRank a)))
    (sr : sRank a = sRank b) (rr : rRank a = rRank b)
    (h : Agrees P B C E d (rRank a) a b) :
    realize P B C E d a = realize P B C E d b :=
  same_record rr (parse_record sa ra pre sr rr h)

theorem unlift (ha : IU4102.ord P.a) (ta : active P t) (ra : active P r)
    (le : IU4102.le (rank P.I t) (rank P.I r))
    (h : SemanticWord P B C E d r
      (tab (lo a) (fun i => liftName P t r (look a i)))
      (tab (lo b) (fun i => liftName P t r (look b i)))) :
    SemanticWord P B C E d t a b := by
  have len := h.1
  rw [lo_tab,lo_tab] at len
  refine ⟨len,?_⟩
  intro i ih
  have f (v : N M) : Inside (fun j => liftName P t r (look v j)) :=
    graph_exists (lift_name_code P (Num.const _) (Num.const _) ((Num.const v).look (Num.norm (V.root M))))
  have e := h.2 i (by rw [lo_tab]; exact ih)
  rw [look_tab (f a) ih,look_tab (f b) (len ▸ ih)] at e
  exact (lift_value_eq ha ta ra le _ _).mp e

end IU4101Lock
