import IU4101LockPacket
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

variable {B C E d t g : M.obj} {r u a b c e i j n : N M}
variable (s : Setting M) (h : Batch M) {f z : M.obj}

def SameAt (s : Setting M) (d t : M.obj) (r : N M) :=
  Alphabet s.P s.B s.C s.E d r = Alphabet s.P s.B s.C s.E t r

def Hop (s : Setting M) (d t : M.obj) (r : N M) :=
  SameAt s d t (beforeRank s.P r) ∧ SameAt s d t r

def dataAt (s : Setting M) (d : M.obj) (r k : N M) :=
  rankedRecord s.P s.B s.C s.E d (beforeRank s.P r) r k

def twin (s : Setting M) (d t : M.obj) (r k : N M) :=
  pick 0 (fun l => dataAt s d r k = dataAt s t r l)

theorem twin_code (d t : M.obj) {r k : Γ → N M} (dr : Num A r) (dk : Num A k) :
    Num A (fun y => twin s d t (r y) (k y)) := by
  apply Num.pick
  let p := before_rank_code s.P dr.up
  exact (ranked_record_code s.P s.B s.C s.E (V.const d) p dr.up dk.up).eq
    (ranked_record_code s.P s.B s.C s.E (V.const t) p dr.up (Num.norm (V.last A)))

theorem twin_exact (hop : Hop s d t r) (k : N M) :
    dataAt s d r k = dataAt s t r (twin s d t r k) := by
  have typ := ranked_record_valid s.P s.B s.C s.E d (beforeRank s.P r) r k
  change LogicalRecord _ _ _ _ _ _ _ (dataAt s d r k) at typ
  have new : LogicalRecord s.P s.B s.C s.E t (beforeRank s.P r) r (dataAt s d r k) := by
    unfold LogicalRecord TripleTable Triple at typ ⊢
    rw [← hop.1,← hop.2]
    exact typ
  obtain ⟨l,e⟩ := ranked_record_onto new
  have el : dataAt s d r k = dataAt s t r l := e.symm
  rw [twin,pick_spec (p:=fun l => dataAt s d r k = dataAt s t r l) (y:=l) el (fun _ f' => ranked_record_inj (f'.symm.trans el))]
  exact el

theorem twin_back (hop : Hop s d t r) (k : N M) :
    twin s t d r (twin s d t r k) = k :=
  ranked_record_inj ((twin_exact s (d:=t) (t:=d) ⟨hop.1.symm,hop.2.symm⟩ _).symm.trans
    (twin_exact s hop k).symm)

def shift (s : Setting M) (d t f : M.obj) (r j : N M) :=
  twin s d t (rungIndex s.P s.L r j) (asN M (read M f j.v))

theorem shift_code (d t f : M.obj) (r : N M) : MapCode (shift s d t f r) :=
  fun dj => twin_code s d t (rung_index_code s.P s.L (Num.const r) dj)
    (Num.norm ((V.const f).rd dj.v))

def convert (s : Setting M) (d t f : M.obj) (r n : N M) :=
  graphSet n.v (fun y => (shift s d t f r (asN M y)).v)

theorem conversion (d t f : M.obj) (r n : N M) :
    IU4103.maps (convert s d t f r n) n.v M.omega ∧
      ∀ j : N M, j < n → read M (convert s d t f r n) j.v = (shift s d t f r j).v := by
  obtain ⟨g',eq⟩ := built_graph n.v (P:=IU4102.el M.omega) (shift_code s d t f r (Num.norm (V.root M))).v
    (fun j _ => (shift s d t f r (asN M j)).ok)
  exact ⟨g',fun j hj => read_old g' ((eq _ _).mpr ⟨hj,by rw [asN_v]⟩)⟩

theorem local_hop {v : M.obj} (pre : IU4102.succ v (rank s.P.I r))
    (ar : active s.P r) (below : Below (bookOf s h) d t (rank s.P.I r)) (atR : SameAt s d t r) :
    Hop s d t r := by
  have be := before_eq_index s.trees.height (active_mem ar) pre
  rw [rank_index_read ar] at be
  exact ⟨be.symm ▸ (show SameAt s d t (rankIndex s.P v) from below _ (IU4103.succMem pre)),atR⟩

end IU4101Lock
