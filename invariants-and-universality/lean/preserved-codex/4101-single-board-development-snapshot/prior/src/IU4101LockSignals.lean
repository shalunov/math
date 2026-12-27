import IU4101LockDispute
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

variable {r k l n j : N M} (s : Setting M) (h : Batch M) {D₀ d t i v : M.obj}

/-- The three concrete data sources, before applying any tree action.
The successor expression runs the actual restriction, including
the original membership and parent tests. -/
def signal (s : Setting M) (h : Batch M) (d : M.obj) (r k n m : N M) :=
  let i := rank s.P.I r
  if IU4102.void i then
    m.v = (bit (view M (IU4101CanonicalBottomBank.valueAt (Aligned h.p) i d k)) n).v
  else if IU4102.lim i then
    read M (rankedBranch s.P s.L s.W s.B s.C s.E d r k) n.v = m.v
  else
    let lower := term (bookOf s h) d (rank s.P.I (beforeRank s.P r)) n
    let upper := allPacket s.P s.L s.W s.B s.C s.E d i k
    bit h.table (edgeWord r (lo lower)
      (IU4101PhysicalRecordRestriction.restriction s.P s.T s.B s.C s.E d (withTests upper (hi lower)))) = 1

theorem signal_exact (act : Actual s h D₀) (hd : M.mem d s.P.X)
    (ar : active s.P r) (k n m : N M) :
    RawTest (read M h.F d) (rank s.P.I r) k.v n.v m.v ↔ signal s h d r k n m := by
  have hx := (IU4103.typed act.graph (legal_read_old act.graph hd)).2
  dsimp only [signal]
  by_cases zero : IU4102.void (rank s.P.I r)
  · rw [ite_eq_left zero,digit_read hx (active_mem ar) zero,source_read s h act hd,
      bottom_read act.raw h.table s.trees zero (by
        rw [IU4103.emptyEq s.P.H zero s.zero]; exact s.allocation) (active_mem ar),
      bottom_datum_read,(canonical_board_exact act.raw).2]
  rw [ite_eq_right zero]
  by_cases li : IU4102.lim (rank s.P.I r)
  · rw [ite_eq_left li,limit_bit s hx ar li,source_read s h act hd,
      (canonical_limit_paths act.raw h.table s.trees s.zero s.allocation (active_mem ar) li).1 k,
      rank_index_read ar]
  obtain ⟨i,pre⟩ : ∃ i, IU4102.succ i (rank s.P.I r) :=
    Classical.byContradiction fun bad => li ⟨zero,bad⟩
  have ia := s.trees.height.1 _ (active_mem ar) _ (IU4103.succMem pre)
  rw [ite_eq_right li,source_read s h act hd,(before_rank_actual ar s.trees.height pre).1]
  have readEq := canonical_edge (T:=s.T) (D:=d) (B:=s.B) (C:=s.C) (E:=s.E) (b:=m.v)
    act.raw h.table s.trees s.zero s.allocation ia (active_mem ar) pre n k
  rw [rank_index_read ar] at readEq
  exact readEq

/-- A particular bit at a particular active original rank changes
somewhere within every finite observation of the original diagram. -/
def Oscillation (s : Setting M) (h : Batch M) :=
  ∃ d, M.mem d s.P.X ∧ ∃ r k n m : N M, active s.P r ∧
    ∀ w, Seen s.P s.R s.B s.E d w → ∃ t, M.mem t s.P.X ∧ Seen s.P s.R s.B s.E t w ∧
      ¬ (signal s h d r k n m ↔ signal s h t r k n m)

theorem local_exact (act : Actual s h D₀) :
    Local (contextOf s h) ↔ ¬ Oscillation s h := by
  constructor
  · rintro localStep ⟨d,hd,r,k,n,m,ar,bad⟩
    obtain ⟨w,seen,ctrl⟩ := control_read s h act localStep hd ar k n m
    obtain ⟨t,ht,st,no⟩ := bad _ seen
    exact no ((signal_exact s h act hd ar k n m).symm.trans
      ((ctrl t ht st).trans (signal_exact s h act ht ar k n m)))
  intro quiet
  apply (local_iff s h act).mpr
  rintro ⟨d,hd,j,ar,bad⟩
  apply quiet
  refine ⟨d,hd,lo j,lo (hi j),lo (hi (hi j)),hi (hi (hi j)),ar,?_⟩
  intro w seen
  apply Classical.byContradiction
  intro ok
  apply bad
  have eq (z : M.obj) (hz : M.mem z s.P.X) :
      IU4102.row s.P.O (readLeaf s.P j).v (read M h.F z) ↔
      signal s h z (lo j) (lo (hi j)) (lo (hi (hi j))) (hi (hi (hi j))) := by
    have src := (IU4103.typed act.graph (legal_read_old act.graph hz)).2
    exact ((s.basis.single _ _).1.symm.trans
      (physical_leaf s.P s.basis (q:=j) (r:=rank s.P.I (lo j)) ar src)).trans
        (signal_exact s h act hz ar _ _ _)
  refine ⟨w,seen,fun t ht st => (eq d hd).trans (Iff.trans ?_ (eq t ht).symm)⟩
  exact Classical.byContradiction fun f => ok ⟨t,ht,st,f⟩

end IU4101Lock
