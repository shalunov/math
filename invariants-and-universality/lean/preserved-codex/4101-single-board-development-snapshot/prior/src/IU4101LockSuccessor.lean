import IU4101LockRealize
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

theorem high_fields (ar : active s.P r) (ba : M.mem b s.P.a)
    (post : IU4102.succ (rank s.P.I r) b) (j : N M) (jh : j < lo (highs s d b w)) :
    sRank (look (highs s d b w) j) = r ∧
      rRank (look (highs s d b w) j) = rankIndex s.P b := by
  have pr := before_eq_index s.trees.height ba post
  rw [rank_index_read ar] at pr
  have len : lo (highs s d b w) = lo (slots w (rankIndex s.P b)) := lo_tab _ _
  rw [highs,upper_packets_read _ _ _ _ _ _ _ _ _ (len ▸ jh)]
  have info := (packet_roster_actual (B:=s.B) (C:=s.C) (E:=s.E) (D:=d) s.trees).2 b ba
    (look (slots w (rankIndex s.P b)) j)
  exact ⟨info.2.1.trans pr,info.2.2.1⟩

theorem free_middle (a : Actual s h D₀) (hd : M.mem d s.P.X)
    (sh : ClosedShape s.P s.L s.W w) (ar : active s.P r)
    (pre : IU4102.succ i (rank s.P.I r)) (ba : M.mem b s.P.a)
    (post : IU4102.succ (rank s.P.I r) b) (free : unaddressed s.P.a s.L (rank s.P.I r))
    (low : ¬ LowTwin s h d i w) (high : ¬ HighTwin s d b w) :
    ∃ k, FitsAt s.P s.L s.W (read M h.F d) y n w r k l := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  have ia := s.trees.height.1 _ (active_mem ar) _ (IU4103.succMem pre)
  have pr := before_eq_index s.trees.height (active_mem ar) pre
  rw [rank_index_read ar] at pr
  have sr : IU4102.succ (rank s.P.I (rankIndex s.P i)) (rank s.P.I r) := by
    rwa [(rank_index_actual ia).1]
  have rt : IU4102.succ (rank s.P.I r) (rank s.P.I (rankIndex s.P b)) := by
    rwa [(rank_index_actual ba).1]
  have pb := actual_plane s ba post
  let q := IU4101PhysicalPacketRoster.packet (rankIndex s.P i) r (noParent M) (blankCode 0)
  have qr : rRank q = r := by simp only [q,IU4101PhysicalPacketRoster.packet,rRank,hi_cp,lo_cp]
  have qp : parentPart q = noParent M := by
    simp only [q,IU4101PhysicalPacketRoster.packet,parentPart,IU4101RenderedRestrictionWords.datum,hi_cp,lo_cp]
  obtain ⟨x,fx,sep⟩ := mixed_template diagram s.tower s.trees.ladders s.trees.height hd
    (rank_index_actual ia).2 ar (rank_index_actual ba).2 sr rt (by rwa [(rank_index_actual ba).1])
    q (lows s h d i w) (highs s d b w) (dbits s y i w r l) (ubits s y b w l) (lo_cp _ _) qr
    (low_separate s h low) (fun j jh => (high_fields s ar ba post j jh).1)
    (fun j jh => (high_fields s ar ba post j jh).2) (high_separate s high)
  have diff : r ≠ rankIndex s.P b := fun eq => no_loop _ (eq.symm ▸ rt)
  have eq := sep
  rw [qp,← pr] at eq
  rw [← pr] at fx
  exact use_template s h a hd sh ar pre (assign_unaddressed s free ar) diff
    (fun c _ hc => by rw [same_successor hc post]; exact ⟨rfl,rfl,rfl⟩) fx eq

theorem top (a : Actual s h D₀) (hd : M.mem d s.P.X)
    (sh : ClosedShape s.P s.L s.W w) (ar : active s.P r)
    (pre : IU4102.succ i (rank s.P.I r)) (last : ¬ ∃ b, M.mem b s.P.a ∧ IU4102.succ (rank s.P.I r) b)
    {par : N M} {f : Fn M} (assign : Assigned s d r par f) (low : ¬ LowTwin s h d i w) :
    ∃ k, FitsAt s.P s.L s.W (read M h.F d) y n w r (f k) l := by
  obtain ⟨x,fx,sep⟩ := ceiling_template s h ar pre low par (dbits s y i w r l)
  exact use_template s h a hd sh ar pre assign (ne_of_lt (next r))
    (fun b ba u => (last ⟨b,ba,u⟩).elim) fx sep

def Collision (d : M.obj) (w r : N M) :=
  (∃ i, IU4102.succ i (rank s.P.I r) ∧ LowTwin s h d i w) ∨
    (∃ b, M.mem b s.P.a ∧ IU4102.succ (rank s.P.I r) b ∧ HighTwin s d b w)

theorem successor_collision (a : Actual s h D₀) (hd : M.mem d s.P.X)
    (sh : ClosedShape s.P s.L s.W w) (ar : active s.P r)
    (pre : IU4102.succ i (rank s.P.I r))
    (bad : Scarce s.P s.L s.W (read M h.F d) y n w r l) : Collision s h d w r := by
  apply Classical.byContradiction
  intro no
  have low : ¬ LowTwin s h d i w := fun t => no (.inl ⟨i,pre,t⟩)
  by_cases e : ∃ b, M.mem b s.P.a ∧ IU4102.succ (rank s.P.I r) b
  · obtain ⟨b,ba,post⟩ := e
    have high : ¬ HighTwin s d b w := fun t => no (.inr ⟨b,ba,post,t⟩)
    rcases bad with ⟨free,empty⟩|⟨u,j,p,ua,rel,mp,_,empty⟩
    · exact empty (free_middle s h a hd sh ar pre ba post free low high)
    · exact empty (mixed_child s h a hd sh ar pre ba post ua rel mp low high)
  rcases bad with ⟨free,empty⟩|⟨u,j,p,ua,rel,mp,_,empty⟩
  · exact empty (top s h a hd sh ar pre e (assign_unaddressed s free ar) low)
  · obtain ⟨par,assign⟩ := assign_addressed (d:=d) s ar ua rel mp
    exact empty (top s h a hd sh ar pre e assign low)

end IU4101Lock
