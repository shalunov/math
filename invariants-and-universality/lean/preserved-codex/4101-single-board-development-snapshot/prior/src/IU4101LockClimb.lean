import IU4101LockDecode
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
variable (s : Setting M) {f g : M.obj}
def rowPkt (d f : M.obj) (r j : N M) := along s.P s.L s.B s.C s.E d f r (S j)

def PairRecord (d f g : M.obj) (r j : N M) :=
  SemanticRecord s.P s.B s.C s.E d (rowPkt s d f r j) (rowPkt s d g r j)

theorem rung_info (ar : active s.P r) (li : IU4102.lim (rank s.P.I r)) (j : N M) :
    let v := rungIndex s.P s.L r j
    active s.P v ∧ IU4102.rel s.L (rank s.P.I r) j.v (rank s.P.I v) := by
  obtain ⟨z,rel⟩ := (s.trees.spaced.omegaSlots _ (active_mem ar) li j.v).mpr j.ok
  have za := s.trees.height.1 _ (active_mem ar) _ (ladderRankBelow s.trees.ladders rel)
  have ez := exact_rung_index s.trees (active_mem ar) rel
  rw [rank_index_read ar] at ez
  dsimp only
  rw [ez,(rank_index_actual za).1]
  exact ⟨(rank_index_actual za).2,rel⟩

theorem read_packet (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (eq : Agrees s.P s.B s.C s.E d (rungIndex s.P s.L r j)
      (rowPkt s d f r j) (rowPkt s d g r j)) : PairRecord s d f g r j := by
  have data := fun p => along_exact s.P s.L s.B s.C s.E d p r j
  have a := data f
  have b := data g
  obtain ⟨pr,succ⟩ := rung_predecessor s.trees s.zero s.allocation ar li j
  have h := (rung_info s ar li j).1
  unfold PairRecord rowPkt
  exact parse_record (by rw [a.1]; exact pr) (by rw [a.2.1]; exact h)
    (by rw [a.1,a.2.1]; exact succ) (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm)
    (by rw [a.2.1]; exact eq)

theorem packet_digit (eq : PairRecord s d f g r j) :
    asN M (read M f j.v) = asN M (read M g j.v) := by
  have data := fun p => along_exact s.P s.L s.B s.C s.E d p r j
  have u := same_record ((data f).2.1.trans (data g).2.1.symm) eq
  rw [(data f).2.2.1,(data g).2.2.1] at u
  exact ranked_record_inj u

theorem previous (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (eq : PairRecord s d f g r (S j)) :
    Agrees s.P s.B s.C s.E d (rungIndex s.P s.L r j)
      (rowPkt s d f r j) (rowPkt s d g r j) := by
  let a := rowPkt s d f r (S j)
  have parent : lo (parentPart a) ≠ 0 := by
    simp only [a,rowPkt,along_succ,alongStep,packetAt,parentPart,
      IU4101RenderedRestrictionWords.datum,IU4101PhysicalPacketRoster.packet,
      lo_cp,hi_cp,sn,ite_false,parentFrom]
    exact IU823FO.nz
  have data := fun p => along_exact s.P s.L s.B s.C s.E d p r (S j)
  obtain ⟨u,word⟩ := eq.parentFields parent
  obtain ⟨e,b,c⟩ := (data f).2.2.2.2.2 j rfl
  obtain ⟨e',b',c'⟩ := (data g).2.2.2.2.2 j rfl
  unfold rowPkt at u word ⊢
  rw [e,e'] at u
  rw [liftedParent,liftedParent,b,c,b',c',(data f).2.1,(data g).2.1] at word
  obtain ⟨ta,rj⟩ := rung_info s ar li j
  obtain ⟨sa,rs⟩ := rung_info s ar li (S j)
  have lt := ladderStrict s.trees.ladders rs rj (show M.mem j.v (S j).v from next j)
  exact ⟨u,unlift s.trees.height ta sa (.inl lt) word⟩

end IU4101Lock
