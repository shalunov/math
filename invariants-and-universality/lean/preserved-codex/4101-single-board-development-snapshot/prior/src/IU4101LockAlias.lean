import IU4101LockBottom
import IU4101LimitBranchInjective
import IU4101PhysicalWordSemantics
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

/-- The full canonical endpoint is recoverable from the path, modulo
alternative numerical names for the same free letters. In particular
the old packets, including their parent fields, agree literally. -/
theorem path_alias (hd : M.mem d s.P.X) (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    {p q m m' f g : N M}
    (eq : branch s.P s.L s.W s.B s.C s.E d r p m f = branch s.P s.L s.W s.B s.C s.E d r q m' g) :
    let u := IU4101CanonicalLimitPacket.view s.P s.L s.B s.C s.E d r p m f
    let v := IU4101CanonicalLimitPacket.view s.P s.L s.B s.C s.E d r q m' g
    lo u = lo v ∧ SemanticWord s.P s.B s.C s.E d r (hi u) (hi v) := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  have go := actual_canonical_branch (B:=s.B) (C:=s.C) (E:=s.E) (D:=d) s.trees s.zero s.allocation ar li
  obtain ⟨_,fp,readP,_⟩ := go p m f
  obtain ⟨_,fq,readQ,_⟩ := go q m' g
  have lines : limitLine s.P s.L s.W s.B s.C s.E d r p m f =
      limitLine s.P s.L s.W s.B s.C s.E d r q m' g := by
    apply IU311Internal.On.ext
      (extend_line_spec s.P s.L s.W s.B s.C s.E d r (lo p) m (lo f) _ _).1
      (extend_line_spec s.P s.L s.W s.B s.C s.E d r (lo q) m' (lo g) _ _).1
    intro j jw
    have e := readP (⟨j,jw⟩ : N M)
    rw [eq] at e
    exact e.symm.trans (readQ ⟨j,jw⟩)
  have fields := word_at_spec s.P s.B s.C s.E d r
  obtain ⟨len,mm,fg,wd,_⟩ := full_logical_limit_recovery s.trees.height s.trees.ladders
    diagram s.tower hd ar li (fields f).1 (fields g).1 lines
  have pads : pad p = pad q := by
    apply IU4101TargetRows.old_graph_eq_read s.P.H (pad_spec p).1 (pad_spec q).1
    intro j jw
    let t := (⟨j,jw⟩ : N M)
    change read M (pad p) t.v = read M (pad q) t.v
    rw [(pad_spec p).2,(pad_spec q).2,padDigit,padDigit,← len]
    by_cases lt : t < lo p
    · rw [ite_eq_left lt,ite_eq_left lt,← fp t lt,← fq t (len ▸ lt),eq]
    · rw [ite_eq_right lt,ite_eq_right lt]
  have pk : oldPackets s.P s.L s.B s.C s.E d r p = oldPackets s.P s.L s.B s.C s.E d r q := by
    rw [oldPackets,oldPackets,len,pads]
  have sem : SemanticWord s.P s.B s.C s.E d r f g := by
    refine ⟨fg,?_⟩
    intro j jh
    have z := (fields f).2 j.v jh
    rw [wd,(fields g).2 j.v (show j < lo g from fg ▸ jh),asN_v] at z
    exact z.symm
  simp only [IU4101CanonicalLimitPacket.view,lo_cp,hi_cp,endpointLabelBody,pk,mm,fg,endpointWord]
  exact ⟨trivial,append_semantic ⟨rfl,fun _ _ => rfl⟩ sem⟩

end IU4101Lock
