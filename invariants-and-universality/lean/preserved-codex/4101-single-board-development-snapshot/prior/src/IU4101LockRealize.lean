import IU4101LockCeiling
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

def dbits (s : Setting M) (y i : M.obj) (w r l : N M) :=
  signs w (rankIndex s.P i) (downTest y (rank s.P.I r) l)

def ubits (s : Setting M) (y b : M.obj) (w l : N M) :=
  signs w (rankIndex s.P b) (upTest y b l)

def Assigned (s : Setting M) (d : M.obj) (r par : N M) (f : Fn M) :=
  ∀ x, IU4101OrdinalRecordRoster.First s.P s.B s.C s.E d (beforeRank s.P r) r x →
    ∀ m, ∃ j, allPacket s.P s.L s.W s.B s.C s.E d (rank s.P.I r) (f j) =
      vary (IU4101PhysicalPacketRoster.packet (beforeRank s.P r) r par x) m

theorem assign_unaddressed (free : unaddressed s.P.a s.L (rank s.P.I r)) (ar : active s.P r) :
    Assigned s d r (noParent M) id := by
  intro x fx m
  obtain ⟨j,ej⟩ := canonical_template_has_slot (replace_scalar_first fx m)
  refine ⟨j,?_⟩
  rw [all_packet_free free,rank_index_read ar,packetAt,id,ej]
  simp only [replaceScalar,IU4101PhysicalPacketRoster.packet,vary,lo_cp,hi_cp,sRank,rRank,tests,
    IU4101RenderedRestrictionWords.datum,parentPart,recordPart]

theorem assign_addressed (ar : active s.P r) {j : N M} (ua : M.mem u s.P.a)
    (rel : IU4102.rel s.L u j.v (rank s.P.I r)) (mp : IU4103.maps old j.v M.omega) :
    ∃ par, Assigned s d r par (slotNumber s.W (rank s.P.I r) old j) := by
  let par := if j = 0 then noParent M else parentFrom s.P (along s.P s.L s.B s.C s.E d old (rankIndex s.P u) j)
  refine ⟨par,?_⟩
  intro x fx m
  have a := @actual_vary_child _ s.P s.L s.W s.B s.C s.E d u (rank s.P.I r) old
    s.trees ua j rel mp x
  rw [rank_index_read ar] at a
  obtain ⟨t,k,kt,_,eq⟩ := a fx m
  exact ⟨t,kt ▸ eq⟩

theorem use_template (a : Actual s h D₀) (hd : M.mem d s.P.X)
    (sh : ClosedShape s.P s.L s.W w) (ar : active s.P r)
    (pre : IU4102.succ i (rank s.P.I r)) {par x t hRow ub : N M} {f : Fn M}
    (assign : Assigned s d r par f) (diff : r ≠ t)
    (targets : ∀ b, M.mem b s.P.a → IU4102.succ (rank s.P.I r) b →
      t = rankIndex s.P b ∧ hRow = highs s d b w ∧ ub = ubits s y b w l)
    (fx : IU4101OrdinalRecordRoster.First s.P s.B s.C s.E d (beforeRank s.P r) r x)
    (sep : Separated (physicalDemands s.P s.T s.B s.C s.E d
      (IU4101PhysicalPacketRoster.packet (beforeRank s.P r) r par x)
      (requests (lows s h d i w) hRow (dbits s y i w r l) ub))) :
    ∃ z, FitsAt s.P s.L s.W (read M h.F d) y n w r (f z) l := by
  let q := IU4101PhysicalPacketRoster.packet (beforeRank s.P r) r par x
  let dl := lows s h d i w
  let db := dbits s y i w r l
  let cap := scalarBound s.P s.L s.W s.B s.C s.E d (rank s.P.I r) w
  obtain ⟨m,_,big,run⟩ := fixed_physical_lookup a.lookup s.T s.B s.C s.E d q _ 0 cap r t diff sep
  obtain ⟨z,eq⟩ := assign x fx m
  have fresh : ¬ SourceUsed w (cp r (f z)) := by
    rintro ⟨v,mv⟩
    apply fresh_above_bound (P:=s.P) (i:=rank s.P.I r) (D:=d) (L:=s.L) (W:=s.W)
      (B:=s.B) (C:=s.C) (E:=s.E) _ mv
    rw [eq,integer_vary]
    exact big
  have ia := s.trees.height.1 _ (active_mem ar) _ (IU4103.succMem pre)
  have nz : ¬ IU4102.void (rank s.P.I r) := fun g => g _ (IU4103.succMem pre)
  have nl : ¬ IU4102.lim (rank s.P.I r) := fun g => g.2 ⟨i,pre⟩
  refine ⟨z,fresh,?_,?_,fun g => (nz g).elim,fun g => (nl g).elim⟩
  · intro v j hit succ
    have er : lo v = rankIndex s.P i := by
      rw [← IU4101.succUniq s.P.H succ pre,rank_index_read (sh.2.2 _ _ hit)]
    obtain ⟨o,oh,e,ok⟩ := signs_read sh (down_code y (rank s.P.I r) l) hit er
    have ol : o < lo dl := by simpa only [dl,lows,lowerViews,lo_tab] using oh
    have obs := run o ((request_len dl hRow db ub).symm ▸ tll ol (leP _ _))
    rw [reads_left dl hRow db ub ol] at obs
    rw [source_read s h a hd]
    apply (canonical_edge a.raw h.table s.trees s.zero s.allocation ia (active_mem ar) pre (hi v) (f z)).trans
    rw [eq,rank_index_read ar]
    have obs' : bit h.table (edgeWord r (lo (term (bookOf s h) d i (hi v)))
        (restriction s.P s.T s.B s.C s.E d (withTests (vary q m) (hi (term (bookOf s h) d i (hi v))))))
        = IU823FO.bool (look db o) := by
      simpa [actualPhysicalEdge,lowerRow,side,observed,expected,dl,lows,term,bookOf,
        lower_views_read _ _ _ _ _ _ _ _ _ _ oh,e] using obs
    exact (show _ ↔ IU823FO.bool (look db o) = 1 from
      ⟨fun z => obs'.symm.trans z,fun z => obs'.trans z⟩).trans ok
  · intro v j hit succ
    have av := sh.2.2 _ _ hit
    let b := rank s.P.I (lo v)
    obtain ⟨et,eh,eu⟩ := targets b (active_mem av) succ
    obtain ⟨o,oh,e,ok⟩ := signs_read sh (up_code y b l) hit (rank_index_read av).symm
    change look (slots w (rankIndex s.P b)) o = hi v at e
    have ol : o < lo hRow := by rw [eh]; simpa only [highs,upperPackets,lo_tab] using oh
    have obs := run (plus (lo dl) o) ((request_len dl hRow db ub).symm ▸ strictR _ ol)
    rw [reads_right dl hRow db ub ol,et,eh,eu] at obs
    rw [source_read s h a hd]
    apply (canonical_edge a.raw h.table s.trees s.zero s.allocation (active_mem ar) (active_mem av)
      succ (f z) (hi v)).trans
    rw [IU4101CanonicalRawPoint.lowerView,ite_eq_right nz,ite_eq_right nl,eq,lo_cp,hi_cp]
    have obs' : bit h.table (edgeWord (rankIndex s.P b) (physicalLabel (vary q m))
        (restriction s.P s.T s.B s.C s.E d (withTests
          (allPacket s.P s.L s.W s.B s.C s.E d b (hi v)) (physicalWord s.P (vary q m)))))
        = IU823FO.bool (look (ubits s y b w l) o) := by
      simpa [actualPhysicalEdge,upperRow,side,observed,expected,highs,
        upper_packets_read s.P s.L s.W s.B s.C s.E d b (slots w (rankIndex s.P b)) oh,e,IU823FO.nz] using obs
    exact (show _ ↔ IU823FO.bool (look (ubits s y b w l) o) = 1 from
      ⟨fun z => obs'.symm.trans z,fun z => obs'.trans z⟩).trans ok

end IU4101Lock
