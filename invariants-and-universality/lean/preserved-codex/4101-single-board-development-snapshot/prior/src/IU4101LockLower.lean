import IU4101LockUnique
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

def Common (P : RawPlan M) (B C E d : M.obj) (r a b : N M) :=
  lo a = lo b ∧ ∀ j : N M, j < lo (hi a) → j < lo (hi b) →
    symbolAt P B C E d r (look (hi a) j) = symbolAt P B C E d r (look (hi b) j)

variable (s : Setting M) (h : Batch M) {D₀ v : M.obj}

theorem low_successor (va : M.mem v s.P.a) {u : M.obj} (pre : IU4102.succ u v)
    (eq : Common s.P s.B s.C s.E d (rankIndex s.P v) (term (bookOf s h) d v a)
      (term (bookOf s h) d v b)) : a = b := by
  let q := allPacket s.P s.L s.W s.B s.C s.E d v
  have nv : ¬ IU4102.void v := fun z => z _ (IU4103.succMem pre)
  have nl : ¬ IU4102.lim v := fun l => l.2 ⟨u,pre⟩
  have record (k : N M) : term (bookOf s h) d v k = cp (physicalLabel (q k)) (physicalWord s.P (q k)) := by
    dsimp only [term,bookOf,IU4101CanonicalRawPoint.lowerView]
    rw [ite_eq_right nv,ite_eq_right nl]
  simp only [Common,record,lo_cp,hi_cp] at eq
  have data := (packet_roster_actual (B:=s.B) (C:=s.C) (E:=s.E) (D:=d) s.trees).2 v va
  have pa : sRank (q a) = rankIndex s.P u := (data a).2.1.trans (before_eq_index s.trees.height va pre)
  have ra : rRank (q a) = rankIndex s.P v := (data a).2.2.1
  have ua := s.trees.height.1 _ va _ (IU4103.succMem pre)
  have len := physical_length s.P eq.1
  apply packet_unique s (d:=d) (v:=v)
  apply parse_record (by rw [pa]; exact (rank_index_actual ua).2) (by rw [ra]; exact (rank_index_actual va).2)
    (by rw [pa,ra,(rank_index_actual ua).1,(rank_index_actual va).1]; exact pre)
    ((data a).2.1.trans (data b).2.1.symm) (ra.trans (data b).2.2.1.symm)
  rw [ra]
  exact ⟨eq.1,len,fun j jh => eq.2 j jh (len ▸ jh)⟩

theorem read_name (hd : M.mem d s.P.X) (ar : active s.P r) (zr : IU4102.void (rank s.P.I r))
    (eq : symbolAt s.P s.B s.C s.E d r (cp (single r) a) =
      symbolAt s.P s.B s.C s.E d r (cp (single r) b)) :
    (IU4101BottomRecords.nameAt (rank s.P.I r) d a).v =
      (IU4101BottomRecords.nameAt (rank s.P.I r) d b).v := by
  rw [from_valid (single_legal ar),from_valid (single_legal ar)] at eq
  have h := (op_inj eq).2
  rw [leafValue,leafValue,show origin (single r) = r from single_read r] at h
  apply (name_at_compare _ _ _ _).mpr
  by_cases az : a = 0 <;> by_cases bz : b = 0
  · exact .inl ⟨az,bz⟩
  · rw [ite_eq_left az,ite_eq_right bz] at h
    exact (IU823FO.nz (N.ext (op_inj h).1.symm)).elim
  · rw [ite_eq_right az,ite_eq_left bz] at h
    exact (IU823FO.nz (N.ext (op_inj h).1)).elim
  rw [ite_eq_right az,ite_eq_right bz] at h
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  have rel := (class_eqv diagram s.tower s.trees.ladders s.trees.height
    (active_mem ar) hd (pred a) (pred b)).mp (op_inj h).2
  obtain ⟨aC,bC,_⟩ := (IU4101.relSame s.P.H s.tower (.inl (active_mem ar))).mp rel
  have e := (zero_row_equality s.tower (active_mem ar) zr aC bC).mp rel
  rw [zero_evaluated_actual diagram hd (active_mem ar) zr,
    zero_evaluated_actual diagram hd (active_mem ar) zr] at e
  exact .inr ⟨az,bz,congrArg IU4101ProductRows.zeroEncode e⟩

theorem low_zero (act : Actual s h D₀) (hd : M.mem d s.P.X)
    (ar : active s.P r) (zr : IU4102.void (rank s.P.I r))
    (eq : Common s.P s.B s.C s.E d r (term (bookOf s h) d (rank s.P.I r) a)
      (term (bookOf s h) d (rank s.P.I r) b)) : a = b := by
  have data := bottom_view_exact (P:=s.P) (D:=d) act.raw r
  dsimp only [term,bookOf,IU4101CanonicalRawPoint.lowerView] at eq
  rw [ite_eq_left zr,ite_eq_left zr,rank_index_read ar] at eq
  obtain ⟨label,rel⟩ := eq
  rw [(data a).2.1,(data b).2.1] at label
  obtain ⟨m,len⟩ := pair_split label
  apply (exact_values (z:=rank s.P.I r) (D:=d) act.raw).1
  apply (payload_equal_exact act.raw _ _ _ _).mpr
  refine ⟨m,len,?_⟩
  intro j hj
  have k := rel j (by rw [(data a).2.2.1]; exact hj) (by rw [(data b).2.2.1,← len]; exact hj)
  rw [(data a).2.2.2 j hj,(data b).2.2.2 j (len ▸ hj)] at k
  exact read_name s hd ar zr k

end IU4101Lock
