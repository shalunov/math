import IU4101LockAlias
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

variable {n r k l : N M} (s : Setting M) (h : Batch M) {D₀ d i b u old : M.obj}

theorem limit (a : Actual s h D₀) (hd : M.mem d s.P.X) (hy : M.mem y s.P.X)
    (sh : ClosedShape s.P s.L s.W w) (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (ba : M.mem b s.P.a) (post : IU4102.succ (rank s.P.I r) b) (high : ¬ HighTwin s d b w)
    (rs : Rungs s.P s.L s.W y n w r l) :
    ∃ k, FitsAt s.P s.L s.W (read M h.F d) y n w r k l := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  obtain ⟨pref,_,lift⟩ := inverse_prefix s hy sh ar li rs
  let packets := oldPackets s.P s.L s.B s.C s.E d r pref
  let free := completeTestWord s.P s.T s.B s.C s.E d r (rankIndex s.P b) (highs s d b w)
  let X := endpointWord s.P s.L r packets free
  let cap := limitCap s.P s.L s.W s.B s.C s.E d r w
  have pb := actual_plane s ba post
  obtain ⟨m,_,big,obs⟩ := actual_upper_only diagram s.tower s.trees.ladders s.trees.height hd
    ar (rank_index_actual ba).2 (by rwa [(rank_index_actual ba).1]) (by rwa [(rank_index_actual ba).1])
    a.lookup (endpointLabelBody packets free) X (highs s d b w) (ubits s y b w l) 0 cap
    (fun j jh => (high_fields s ar ba post j jh).1) (fun j jh => (high_fields s ar ba post j jh).2)
    (fun _ => complete_free_word_kept s.P s.L r packets free) (high_separate s high)
  obtain ⟨k,eq,fresh⟩ := fresh_limit_slot s.trees s.zero s.allocation ar li
    (pref:=pref) (free:=free) big
  have path := (canonical_limit_paths (T:=s.T) (B:=s.B) (C:=s.C) (E:=s.E) (D:=d)
    a.raw h.table s.trees s.zero s.allocation (active_mem ar) li).1 k
  rw [rank_index_read ar,eq] at path
  have branchOK := actual_canonical_branch (B:=s.B) (C:=s.C) (E:=s.E) (D:=d)
    s.trees s.zero s.allocation ar li pref m free
  have ready : Vertex s.P s.L s.W (read M h.F d) y n w r k l := by
    refine ⟨fresh,fun g => (li.1 g).elim,?_⟩
    rw [source_read s h a hd,path]
    exact fun _ => lift _ branchOK.1 branchOK.2.1
  have readEq := path_alias s hd ar li eq
  have label := readEq.1
  rw [IU4101CanonicalLimitPacket.view,lo_cp] at label
  have fromView : term (bookOf s h) d (rank s.P.I r) k =
      limitViewAt s.P s.L s.W s.B s.C s.E d r k := by
    dsimp only [term,bookOf,IU4101CanonicalRawPoint.lowerView]
    rw [ite_eq_right li.1,ite_eq_left li,rank_index_read ar]
  refine ⟨k,endpoint s h a hd sh ar li.2 ba post ready obs ?_ ?_⟩
  · rw [fromView]
    exact readEq.1.trans (lo_cp _ _)
  · rw [fromView]
    have sem := readEq.2
    rw [show hi (IU4101CanonicalLimitPacket.view s.P s.L s.B s.C s.E d r pref m free) = X
      from hi_cp _ _] at sem
    exact sem

end IU4101Lock
