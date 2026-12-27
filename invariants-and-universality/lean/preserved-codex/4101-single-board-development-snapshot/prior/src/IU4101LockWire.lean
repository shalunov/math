import IU4101LockSuccessor
import IU4101CoreNewBottom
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

/-- A duplicate raw zero name really denotes the same leaf at the
bottom of this designated evaluation. -/
theorem equal_leaf (hd : M.mem d s.P.X) (ar : active s.P r) (zr : IU4102.void (rank s.P.I r))
    {k l : N M} (eq : (IU4101BottomRecords.nameAt (rank s.P.I r) d k).v =
      (IU4101BottomRecords.nameAt (rank s.P.I r) d l).v) :
    leafValue s.P s.B s.C s.E d (single r) k = leafValue s.P s.B s.C s.E d (single r) l := by
  rcases (name_at_compare _ _ _ _).mp eq with ⟨rfl,rfl⟩|⟨nk,nl,e⟩
  · rfl
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  have empty : M.mem M.empty s.P.a := (IU4103.emptyEq s.P.H s.zero M.empty_spec) ▸ s.za
  obtain ⟨Y,setY⟩ := IU4101.rowSet s.tower.1 (.inl empty)
  have hy (x : M.obj) := (setY x).trans (IU4101TargetRows.zeroRow M s.tower (.inl empty) x)
  have ro := physical_zero_roster (active_mem ar) zr hd
  have E := zero_encode_inj s.P.H hy (IU4103.typed ro (legal_read_old ro (pred k).ok)).2
    (IU4103.typed ro (legal_read_old ro (pred l).ok)).2 e
  rw [leafValue,leafValue,ite_eq_right nk,ite_eq_right nl,show origin (single r) = r from single_read r,
    zero_evaluated_actual diagram hd (active_mem ar) zr,zero_evaluated_actual diagram hd (active_mem ar) zr]
  unfold rawPath
  rw [E]

theorem actual_zero_view (a : Actual s h D₀) (hd : M.mem d s.P.X) (ar : active s.P r)
    (zr : IU4102.void (rank s.P.I r)) {m U : N M}
    (eq : valueAt (Aligned h.p) (rank s.P.I r) d k =
      payload (Aligned h.p) m (lo U) (IU4101BottomRecords.wordAt (rank s.P.I r) d (namesWord s.P r U))) :
    let v := term (bookOf s h) d (rank s.P.I r) k
    lo v = cp m (lo U) ∧ SemanticWord s.P s.B s.C s.E d r (hi v) U := by
  let c := IU4101CanonicalBottomBank.codeAt (Aligned h.p) (rank s.P.I r) d k
  let e := cp m (namesWord s.P r U)
  have len : lo (namesWord s.P r U) = lo U := lo_tab _ _
  have same : IU4101BottomRecords.outputAt (Aligned h.p) (rank s.P.I r) d c =
      IU4101BottomRecords.outputAt (Aligned h.p) (rank s.P.I r) d e := by
    unfold IU4101BottomRecords.outputAt
    rw [show lo e = m from lo_cp _ _,show hi e = namesWord s.P r U from hi_cp _ _,len]
    exact eq
  obtain ⟨b,g,f⟩ := (payload_equal_exact a.raw _ _ _ _).mp same
  simp only [e,lo_cp,hi_cp,len] at b g f
  have z := bottom_view_exact (P:=s.P) (D:=d) a.raw r k
  dsimp only [term,bookOf,IU4101CanonicalRawPoint.lowerView]
  rw [ite_eq_left zr,rank_index_read ar,z.2.1]
  refine ⟨congrArg (fun t => cp t (lo (hi c))) b |>.trans (congrArg (cp m) g),z.2.2.1.trans g,?_⟩
  intro j jh
  have jc := z.2.2.1 ▸ jh
  have ju : j < lo U := g ▸ jc
  have ej := f j jc
  rw [names_word_read _ _ _ ju] at ej
  rw [z.2.2.2 j jc,from_valid (single_legal ar),bottom_name_shape ar zr,equal_leaf s hd ar zr ej]

end IU4101Lock
