import IU4101LockOccurs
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

theorem occurs_limit (hd : M.mem d s.P.X) (ar : active s.P r)
    (li : IU4102.lim (rank s.P.I r)) (u : N M) :
    ∃ k, Occurs s d r (hi (term (bookOf s h) d (rank s.P.I r) k)) (symbolAt s.P s.B s.C s.E d r u) := by
  let cap := limitCap s.P s.L s.W s.B s.C s.E d r 0
  obtain ⟨k,e,_⟩ := fresh_limit_slot s.trees s.zero s.allocation ar li
    (pref:=0) (free:=single u) (w:=0) (next cap)
  have sem := (path_alias s hd ar li e).2
  rw [show hi (IU4101CanonicalLimitPacket.view s.P s.L s.B s.C s.E d r 0 (S cap) (single u)) =
      endpointWord s.P s.L r (oldPackets s.P s.L s.B s.C s.E d r 0) (single u) from hi_cp _ _] at sem
  refine ⟨k,?_⟩
  dsimp only [term,bookOf,IU4101CanonicalRawPoint.lowerView]
  rw [ite_eq_right li.1,ite_eq_left li,rank_index_read ar]
  exact occurs_semantic s sem (occurs_append s (occurs_single s u))

/-- At each nonzero rank, including every allocated rung and every
limit, the actual letters are exactly those displayed in physical words.
No coverage, matching or correctness hypothesis is used here. -/
theorem occurs_iff (hd : M.mem d s.P.X) (ia : M.mem i s.P.a) (nz : ¬ IU4102.void i) :
    M.mem v (alphabet (bookOf s h) d i) ↔
      ∃ k j, j < width (bookOf s h) d i k ∧ IU4101Fusion.letter (bookOf s h) d i k j = v := by
  constructor
  · intro hv
    obtain ⟨u,rfl⟩ := (alphabet_members _ _ _ _ _ _ _).mp hv
    obtain ⟨e,ar⟩ := rank_index_actual (P:=s.P) ia
    have occ : ∃ k, Occurs s d (rankIndex s.P i) (hi (term (bookOf s h) d i k))
        (symbolAt s.P s.B s.C s.E d (rankIndex s.P i) u) := by
      by_cases pre : ∃ z, IU4102.succ z i
      · obtain ⟨z,pr⟩ := pre
        have a := occurs_successor (d:=d) s h ar (by rw [e]; exact pr : IU4102.succ z _) u
        rwa [e] at a
      have a := occurs_limit s h hd ar (by rw [e]; exact ⟨nz,pre⟩) u
      rwa [e] at a
    obtain ⟨k,j,l,eq⟩ := occ
    exact ⟨k,j,l,eq⟩
  · rintro ⟨k,j,_,rfl⟩
    exact present _ _ _ _ _

theorem self_view (act : Actual s h D₀) (hd : M.mem d s.P.X)
    (ia : M.mem i s.P.a) (eq : SameView (bookOf s h) d d i k l) : k = l := by
  have cm : Common s.P s.B s.C s.E d (rankIndex s.P i) (term (bookOf s h) d i k)
      (term (bookOf s h) d i l) := ⟨eq.1,fun j hj _ => eq.2.2 j hj⟩
  by_cases pre : ∃ z, IU4102.succ z i
  · obtain ⟨z,pr⟩ := pre
    exact low_successor s h ia pr cm
  obtain ⟨e,ar⟩ := rank_index_actual (P:=s.P) ia
  by_cases z : IU4102.void i
  · exact low_zero s h act hd ar (e.symm ▸ z) (by rw [e]; exact cm)
  exact low_limit s h ar (by rw [e]; exact ⟨z,pre⟩) (by rw [e]; exact cm)

theorem view_unique (act : Actual s h D₀) (ht : M.mem t s.P.X) (ia : M.mem i s.P.a)
    (p : SameView (bookOf s h) d t i k j) (q : SameView (bookOf s h) d t i k l) : j = l :=
  self_view s h act ht ia ⟨p.1.symm.trans q.1,p.2.1.symm.trans q.2.1,fun a ha =>
    (p.2.2 a (p.2.1.symm ▸ ha)).symm.trans (q.2.2 a (p.2.1.symm ▸ ha))⟩

end IU4101Lock
