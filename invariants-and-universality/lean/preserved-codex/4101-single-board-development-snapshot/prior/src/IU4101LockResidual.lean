import IU4101LockBlocks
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

theorem copied_free (atR : SameAt s d t r) (a : N M) :
    ∃ b, Cross s.P s.B s.C s.E d t r a b := by
  have hw := (word_at_spec s.P s.B s.C s.E d r a).1
  rw [atR] at hw
  obtain ⟨l,w'⟩ := word_surjective hw
  refine ⟨codeWord s.P s.B s.C s.E t r (lo a) (wordAt s.P s.B s.C s.E d r a),cross_entry ?_⟩
  rw [IU4101OrdinalWords.entry,IU4101OrdinalWords.entry,l,w']

theorem limit_transfer (ht : M.mem t s.P.X) (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (upto : Stop s d t (rank s.P.I r)) (k : N M) :
    ∃ l, SameView (bookOf s h) d t (rank s.P.I r) k l := by
  let x := IU4101CanonicalLimitRoster.codeAt s.P s.L s.W s.B s.C s.E d r k
  let a := lo x
  let m := lo (hi x)
  let u := hi (hi x)
  have atR := upto _ (.inr rfl)
  rw [rank_index_read ar] at atR
  obtain ⟨b,len,lab,old⟩ := copied_prefix s ar li upto a
  obtain ⟨v,free⟩ := copied_free s atR u
  let f := branch s.P s.L s.W s.B s.C s.E t r b m v
  have onto := (limit_roster_actual (B:=s.B) (C:=s.C) (E:=s.E) (D:=t)
    s.trees s.zero s.allocation ar li)
  obtain ⟨l,ev⟩ := (onto.2.2.2 f).mpr ⟨cp b (cp m v),by simp only [branchAt,lo_cp,hi_cp]; rfl⟩
  have same : rankedBranch s.P s.L s.W s.B s.C s.E t r l = branch s.P s.L s.W s.B s.C s.E t r b m v :=
    (onto.2.2.1 l).symm.trans ev
  obtain ⟨label,word⟩ := path_alias s ht ar li same
  let v₁ := IU4101CanonicalLimitPacket.view s.P s.L s.B s.C s.E d r a m u
  let v₂ := IU4101CanonicalLimitPacket.view s.P s.L s.B s.C s.E t r b m v
  have el : lo v₁ = lo v₂ := by
    simp only [v₁,v₂,IU4101CanonicalLimitPacket.view,lo_cp,endpointLabelBody,free.1,len,lab]
  have ew : Cross s.P s.B s.C s.E d t r (hi v₁) (hi v₂) := by
    simp only [v₁,v₂,IU4101CanonicalLimitPacket.view,hi_cp]
    exact cross_append old free
  let v₃ := limitViewAt s.P s.L s.W s.B s.C s.E t r l
  have total : Cross s.P s.B s.C s.E d t r (hi v₁) (hi v₃) :=
    cross_chain ew (cross_reverse (d:=t) word)
  refine ⟨l,?_⟩
  simp only [SameView,width,IU4101Fusion.letter,term,bookOf,IU4101CanonicalRawPoint.lowerView,
    rank_index_read ar,ite_eq_right li.1,ite_eq_left li]
  exact ⟨el.trans label.symm,total.1,total.2⟩

theorem nonzero_transfer (ht : M.mem t s.P.X) (va : M.mem z s.P.a)
    (nz : ¬ IU4102.void z) (below : Below (bookOf s h) d t z)
    (eq : alphabet (bookOf s h) d z = alphabet (bookOf s h) t z) (k : N M) :
    ∃ l, SameView (bookOf s h) d t z k l := by
  have upto := at_stop s h z below eq
  obtain ⟨e,ar⟩ := rank_index_actual (P:=s.P) va
  have h' : Stop s d t (rank s.P.I (rankIndex s.P z)) := by rwa [e]
  by_cases pre : ∃ x, IU4102.succ x z
  · obtain ⟨x,pr⟩ := pre
    have nl : ¬ IU4102.lim z := fun l => l.2 ⟨x,pr⟩
    obtain ⟨l,a⟩ := packet_transfer s ar (show IU4102.succ x _ by rw [e]; exact pr) h' k
    rw [e] at a
    refine ⟨l,?_⟩
    simp only [SameView,width,IU4101Fusion.letter,term,bookOf,IU4101CanonicalRawPoint.lowerView,
      ite_eq_right nz,ite_eq_right nl,lo_cp,hi_cp]
    exact ⟨a.1,a.2.1,a.2.2⟩
  have tr := limit_transfer s h ht ar (by rw [e]; exact ⟨nz,pre⟩) h' k
  rwa [e] at tr

/-- A genuine bijection of individual finite displays at every positive
rank where the two original alphabets have agreed up to that rank. -/
theorem linked {D₀ : M.obj} (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (va : M.mem z s.P.a) (nz : ¬ IU4102.void z) (below : Below (bookOf s h) d t z)
    (eq : alphabet (bookOf s h) d z = alphabet (bookOf s h) t z) :
    (∀ k, ∃ l, SameView (bookOf s h) d t z k l ∧ ∀ j, SameView (bookOf s h) d t z k j → j = l) ∧
    (∀ k, ∃ l, SameView (bookOf s h) t d z k l ∧ ∀ j, SameView (bookOf s h) t d z k j → j = l) := by
  constructor
  · intro k
    obtain ⟨l,g'⟩ := nonzero_transfer s h ht va nz below eq k
    exact ⟨l,g',fun _ f' => view_unique s h act ht va f' g'⟩
  · intro k
    obtain ⟨l,g'⟩ := nonzero_transfer s h hd va nz (lower_symm _ below) eq.symm k
    exact ⟨l,g',fun _ f' => view_unique s h act hd va f' g'⟩

end IU4101Lock
