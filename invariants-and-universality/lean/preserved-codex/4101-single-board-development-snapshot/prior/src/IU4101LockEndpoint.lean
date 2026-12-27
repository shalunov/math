import IU4101LockWire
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

def Answers (d y b : M.obj) (w l label tests : N M) :=
  ∀ j : N M, j < lo (highs s d b w) →
    bit h.table (edgeWord (rankIndex s.P b) label (restriction s.P s.T s.B s.C s.E d
      (withTests (look (highs s d b w) j) tests))) = IU823FO.bool (look (ubits s y b w l) j)

theorem endpoint (a : Actual s h D₀) (hd : M.mem d s.P.X)
    (sh : ClosedShape s.P s.L s.W w) (ar : active s.P r)
    (first : ¬ ∃ i, IU4102.succ i (rank s.P.I r))
    (ba : M.mem b s.P.a) (post : IU4102.succ (rank s.P.I r) b)
    (ready : Vertex s.P s.L s.W (read M h.F d) y n w r k l)
    {lab' tests' : N M} (hit : Answers s h d y b w l lab' tests')
    (label : lo (term (bookOf s h) d (rank s.P.I r) k) = lab')
    (word : SemanticWord s.P s.B s.C s.E d r (hi (term (bookOf s h) d (rank s.P.I r) k)) tests') :
    FitsAt s.P s.L s.W (read M h.F d) y n w r k l := by
  refine ⟨ready.1,fun _ _ _ u => (first ⟨_,u⟩).elim,?_,ready.2.1,ready.2.2⟩
  intro v j m succ
  have eq := same_successor succ post
  have ev : lo v = rankIndex s.P b := by
    rw [← eq,rank_index_read (sh.2.2 _ _ m)]
  obtain ⟨t,th,e,ok⟩ := signs_read sh (up_code y b l) m ev
  have len : lo (highs s d b w) = lo (slots w (rankIndex s.P b)) := lo_tab _ _
  have oh : t < lo (highs s d b w) := len.symm ▸ th
  have obs := hit t oh
  obtain ⟨u,z⟩ := high_fields s ar ba post t oh
  let q := look (highs s d b w) t
  let U := hi (term (bookOf s h) d (rank s.P.I r) k)
  have qeq : q = allPacket s.P s.L s.W s.B s.C s.E d b (hi v) := by
    rw [show q = _ from upper_packets_read s.P s.L s.W s.B s.C s.E d b _ th,e]
  have rel := semantic_new_tests (U:=U) (V:=tests') (semantic_refl s.P s.B s.C s.E d q)
  have same := restriction_congr (T:=s.T) ((s_test q U).trans (s_test q tests').symm)
    ((r_test q U).trans (r_test q tests').symm)
    (by rw [s_test]; exact u.symm ▸ ar)
    (by rw [r_test]; exact z.symm ▸ (rank_index_actual ba).2)
    (by rw [s_test,r_test]; change IU4102.succ (rank s.P.I (sRank (look (highs s d b w) t)))
          (rank s.P.I (rRank (look (highs s d b w) t))); rwa [u,z,(rank_index_actual ba).1])
    rel (by rw [s_test,read_test,read_test]; exact u.symm ▸ word)
  rw [eq,source_read s h a hd]
  apply (canonical_edge a.raw h.table s.trees s.zero s.allocation (active_mem ar) ba post k (hi v)).trans
  change bit h.table (edgeWord _ (lo (term (bookOf s h) d (rank s.P.I r) k))
    (restriction s.P s.T s.B s.C s.E d (withTests _ U))) = 1 ↔ _
  rw [← qeq,label,same,obs]
  exact ok

end IU4101Lock
