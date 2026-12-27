import IU4101LockSlices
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
variable (s : Setting M) (h : Batch M) {D₀ v : M.obj}

theorem same_branch (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    {m m' f g : N M}
    (eq : Common s.P s.B s.C s.E d r
      (IU4101CanonicalLimitPacket.view s.P s.L s.B s.C s.E d r p m f)
      (IU4101CanonicalLimitPacket.view s.P s.L s.B s.C s.E d r q m' g)) :
    branch s.P s.L s.W s.B s.C s.E d r p m f = branch s.P s.L s.W s.B s.C s.E d r q m' g := by
  let pk := fun z => oldPackets s.P s.L s.B s.C s.E d r z
  obtain ⟨eqM,len,labels,blocks',sem⟩ := endpoint_split (L:=s.L) eq
  have l : lo p = lo q := by simpa only [oldPackets,lo_tab] using len
  have mats (j : N M) (jh : j < lo p) :
      asN M (read M (pad p) j.v) = asN M (read M (pad q) j.v) := by
    have j' : j < lo (pk p) := (show lo (pk p) = lo p from lo_tab _ _).symm ▸ jh
    have lab := labels_read len labels j'
    have val := split_blocks len labels blocks' j'
    obtain ⟨ta,rel⟩ := rung_info s ar li j
    have se := unlift s.trees.height ta ar (.inl (ladderRankBelow s.trees.ladders rel)) val
    have e := old_packet_read s.P s.L s.B s.C s.E d r p jh
    have e' := old_packet_read s.P s.L s.B s.C s.E d r q (l ▸ jh)
    rw [e,e'] at lab se
    exact packet_digit s (read_packet s ar li ⟨lab,se⟩)
  have pads : pad p = pad q := by
    apply IU4101TargetRows.old_graph_eq_read s.P.H (pad_spec p).1 (pad_spec q).1
    intro z zh
    let k := (⟨z,zh⟩ : N M)
    by_cases u : k < lo p
    · have ep := (IU4103.typed (pad_spec p).1 (legal_read_old (pad_spec p).1 zh)).2
      have eq := (IU4103.typed (pad_spec q).1 (legal_read_old (pad_spec q).1 zh)).2
      exact congrArg N.v ((asN_v (⟨_,ep⟩ : N M)).symm.trans
        ((mats k u).trans (asN_v (⟨_,eq⟩ : N M))))
    · change read M (pad p) k.v = read M (pad q) k.v
      rw [(pad_spec p).2,(pad_spec q).2,padDigit,padDigit,← l,ite_eq_right u,ite_eq_right u]
  have banks : pk p = pk q := by unfold pk; rw [oldPackets,oldPackets,l,pads]
  have lineEq : limitLine s.P s.L s.W s.B s.C s.E d r p m f =
      limitLine s.P s.L s.W s.B s.C s.E d r q m' g := by
    unfold pk at banks
    dsimp only [limitLine]
    rw [l,banks,eqM,sem.1,word_object sem]
  rw [branch,branch,lineEq,pads,l]

theorem low_limit (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (eq : Common s.P s.B s.C s.E d r (term (bookOf s h) d (rank s.P.I r) a)
      (term (bookOf s h) d (rank s.P.I r) b)) : a = b := by
  dsimp only [term,bookOf,IU4101CanonicalRawPoint.lowerView] at eq
  rw [ite_eq_right li.1,ite_eq_right li.1,ite_eq_left li,ite_eq_left li,rank_index_read ar] at eq
  have same : rankedBranch s.P s.L s.W s.B s.C s.E d r a =
      rankedBranch s.P s.L s.W s.B s.C s.E d r b := same_branch s ar li eq
  obtain ⟨g,inj,read,_⟩ := limit_roster_actual (B:=s.B) (C:=s.C) (E:=s.E) (D:=d)
    s.trees s.zero s.allocation ar li
  rw [← read,← read] at same
  exact N.ext (inj _ _ _ (legal_read_old g a.ok) (same.symm ▸ legal_read_old g b.ok))

theorem no_low (act : Actual s h D₀) (hd : M.mem d s.P.X) (va : M.mem v s.P.a) :
    ¬ LowTwin s h d v w := by
  rintro ⟨a,b,ne,_,_,lab,shared⟩
  have eq : Common s.P s.B s.C s.E d (rankIndex s.P v) (term (bookOf s h) d v a)
      (term (bookOf s h) d v b) := ⟨lab,shared⟩
  apply ne
  by_cases pre : ∃ i, IU4102.succ i v
  · obtain ⟨u,g⟩ := pre
    exact low_successor s h va g eq
  obtain ⟨e,ar⟩ := rank_index_actual (P:=s.P) va
  by_cases z : IU4102.void v
  · exact low_zero s h act hd ar (e.symm ▸ z) (by rw [e]; exact eq)
  exact low_limit s h ar (by rw [e]; exact ⟨z,pre⟩) (by rw [e]; exact eq)

end IU4101Lock
