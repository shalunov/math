import IU4101LockTwins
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

def downTest (y i : M.obj) (l t : N M) := RawTest y i l.v t.v (0 : N M).v
def upTest (y b : M.obj) (l t : N M) := RawTest y b t.v l.v (0 : N M).v

theorem down_code (y i : M.obj) (l : N M) : TestCode (downTest y i l) :=
  fun dt => raw_test_code (V.const _) (V.const _) (V.const _) dt.v (V.const _)

theorem up_code (y b : M.obj) (l : N M) : TestCode (upTest y b l) :=
  fun dt => raw_test_code (V.const _) (V.const _) dt.v (V.const _) (V.const _)

/-- Simultaneous signs at the actual parent. Both test banks are
formed from the present matching, using the exact original target.
The only separation checks are on two different occupied slots. -/
theorem mixed_child (a : Actual s h D₀) (hd : M.mem d s.P.X)
    (sh : ClosedShape s.P s.L s.W w) (ar : active s.P r)
    (pre : IU4102.succ i (rank s.P.I r)) (ba : M.mem b s.P.a)
    (post : IU4102.succ (rank s.P.I r) b)
    {j : N M} (ua : M.mem u s.P.a) (rel : IU4102.rel s.L u j.v (rank s.P.I r))
    (mp : IU4103.maps old j.v M.omega)
    (low : ¬ LowTwin s h d i w) (high : ¬ HighTwin s d b w) :
    ∃ z, FitsAt s.P s.L s.W (read M h.F d) y n w r (slotNumber s.W (rank s.P.I r) old j z) l := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  have ia := s.trees.height.1 _ (active_mem ar) _ (IU4103.succMem pre)
  let down := slots w (rankIndex s.P i)
  let up := slots w (rankIndex s.P b)
  let db := signs w (rankIndex s.P i) (downTest y (rank s.P.I r) l)
  let ub := signs w (rankIndex s.P b) (upTest y b l)
  let cap := scalarBound s.P s.L s.W s.B s.C s.E d (rank s.P.I r) w
  obtain ⟨m,z,k,_,big,slot,_,eq,dn,up'⟩ :=
    actual_mixed_placement (value:=(0 : N M).v) diagram s.tower s.trees.height hd a.raw a.lookup
      s.trees s.zero s.allocation ua ia (active_mem ar) ba pre post rel mp (actual_plane s ba post)
      down up db ub 0 cap (low_separate s h low) (high_separate s high)
  have new : ¬ SourceUsed w (cp r k) := by
    rintro ⟨v,mv⟩
    exact fresh_above_bound (eq.symm ▸ big) mv
  refine ⟨z,?_⟩
  rw [← slot,source_read s h a hd]
  refine ⟨new,?_,?_,fun zero => (zero _ (IU4103.succMem pre)).elim,fun li => (li.2 ⟨i,pre⟩).elim⟩
  · intro v t hit succ
    have act := sh.2.2 _ _ hit
    have er : lo v = rankIndex s.P i := by rw [← IU4101.succUniq s.P.H succ pre,rank_index_read act]
    obtain ⟨o,oh,e,ok⟩ := signs_read sh (down_code y (rank s.P.I r) l) hit er
    have f := dn o oh
    dsimp only [down] at f
    rw [e] at f
    exact f.trans ok
  · intro v t hit succ
    have act := sh.2.2 _ _ hit
    have eb := same_successor succ post
    have er : lo v = rankIndex s.P b := by rw [← eb,rank_index_read act]
    obtain ⟨o,oh,e,ok⟩ := signs_read sh (up_code y b l) hit er
    have f := up' o oh
    dsimp only [up] at f
    rw [e] at f
    rw [eb]
    exact f.trans ok

end IU4101Lock
