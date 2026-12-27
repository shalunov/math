import IU4101LockMixed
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

def lows (d i : M.obj) (w : N M) :=
  lowerViews s.P (Aligned h.p) s.L s.W s.B s.C s.E d i (slots w (rankIndex s.P i))

def highs (d b : M.obj) (w : N M) :=
  upperPackets s.P s.L s.W s.B s.C s.E d b (slots w (rankIndex s.P b))

theorem ceiling_template (ar : active s.P r)
    (pre : IU4102.succ i (rank s.P.I r)) (low : ¬ LowTwin s h d i w)
    (par db : N M) :
    ∃ x : N M, IU4101OrdinalRecordRoster.First s.P s.B s.C s.E d (beforeRank s.P r) r x ∧
      Separated (physicalDemands s.P s.T s.B s.C s.E d
        (IU4101PhysicalPacketRoster.packet (beforeRank s.P r) r par x)
        (requests (lows s h d i w) (emptyNum M) db 0)) := by
  let j := rankIndex s.P i
  let q := IU4101PhysicalPacketRoster.packet j r par (blankCode 0)
  let v := lows s h d i w
  let t := IU4101ChosenKeyRoster.triples s.P s.B s.C s.E d (sRank q) (names v (lo v))
  let z := setTriples q t
  have ia := s.trees.height.1 _ (active_mem ar) _ (IU4103.succMem pre)
  have qj : sRank q = j := lo_cp _ _
  have qr : rRank q = r := by simp only [q,IU4101PhysicalPacketRoster.packet,rRank,hi_cp,lo_cp]
  have qp : parentPart q = par := by
    simp only [q,IU4101PhysicalPacketRoster.packet,parentPart,IU4101RenderedRestrictionWords.datum,hi_cp,lo_cp]
  have old := actual_lower_family_separation (T:=s.T) (B:=s.B) (C:=s.C) (E:=s.E) (D:=d) (q:=q)
    (by rw [qj]; exact (rank_index_actual ia).2) v (by rw [qj]; exact low_separate s h low)
  have z1 : sRank z = j := (set_triples_read q t).1.trans qj
  have z2 : rRank z = r := (set_triples_read q t).2.1.trans qr
  have z3 : parentPart z = par := (set_triples_read q t).2.2.2.1.trans qp
  have ze : lo (emptyNum M) = 0 := lo_tab _ _
  have sep := mixed_rows_separated s.T s.B s.C s.E d z v (emptyNum M) db 0 old.2
    (fun j _ hj => (lt0 j (ze ▸ hj)).elim)
  have legal := realized_legal (q:=z) old.1
  have order : IU4102.succ (rank s.P.I (sRank z)) (rank s.P.I (rRank z)) := by
    rw [z1,z2]
    simpa only [j,(rank_index_actual ia).1] using pre
  obtain ⟨x,fx,_,inv⟩ := actual_canonical_template (T:=s.T) (by rw [z1]; exact (rank_index_actual ia).2)
    (z2.symm ▸ ar) order legal (requests v (emptyNum M) db 0) (by
      intro j jh nz
      rw [request_len,ze,p0] at jh
      rw [reads_left v (emptyNum M) db 0 jh] at nz
      exact (nz (lo_cp _ _)).elim)
  have hj : beforeRank s.P r = j := by
    have f := before_eq_index s.trees.height (active_mem ar) pre
    rwa [rank_index_read ar] at f
  rw [z1,z2] at fx
  rw [z1,z2,z3] at inv
  rw [hj]
  exact ⟨x,fx,inv.symm ▸ sep⟩

end IU4101Lock
