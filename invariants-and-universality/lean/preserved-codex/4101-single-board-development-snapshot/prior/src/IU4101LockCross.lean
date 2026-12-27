import IU4101LockSymbols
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

def Cross (P : RawPlan M) (B C E d t : M.obj) (r a b : N M) :=
  lo a = lo b ∧ ∀ j : N M, j < lo a →
    symbolAt P B C E d r (look a j) = symbolAt P B C E t r (look b j)

theorem cross_code (P : RawPlan M) (B C E d t : M.obj) {r a b : Γ → N M}
    (dr : Num A r) (da : Num A a) (db : Num A b) :
    D A (fun x => Cross P B C E d t (r x) (a x) (b x)) := by
  apply D.and (da.lo.eq db.lo)
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt da.up.lo).imp ((symbol_at_code P B C E (V.const d) dr.up (da.up.look j)).eq
    (symbol_at_code P B C E (V.const t) dr.up (db.up.look j)))

theorem cross_chain (h : Cross P B C E d t r a b) (f : Cross P B C E t g r b c) :
    Cross P B C E d g r a c :=
  ⟨h.1.trans f.1,fun j jh => (h.2 j jh).trans (f.2 j (h.1 ▸ jh))⟩

theorem cross_reverse (h : Cross P B C E d t r a b) :
    Cross P B C E t d r b a :=
  ⟨h.1.symm,fun j jh => (h.2 j (h.1.symm ▸ jh)).symm⟩

theorem cross_entry (eq : IU4101OrdinalWords.entry P B C E d r a =
    IU4101OrdinalWords.entry P B C E t r b) : Cross P B C E d t r a b := by
  obtain ⟨l,w'⟩ := op_inj eq
  have len := N.ext l
  refine ⟨len,?_⟩
  intro j hj
  have k := congrArg (fun f => read M f j.v) w'
  rw [(word_at_spec _ _ _ _ _ _ _).2 j.v hj,(word_at_spec _ _ _ _ _ _ _).2 j.v (len ▸ hj),asN_v] at k
  exact k

theorem cross_snoc (z : Cross P B C E d t r a b)
    (eq : symbolAt P B C E d r c = symbolAt P B C E t r e) :
    Cross P B C E d t r (snoc a c) (snoc b e) := by
  refine ⟨by rw [snoc_len,snoc_len,z.1],?_⟩
  intro j hj
  rw [snoc_len] at hj
  rcases ltS.mp hj with same|less
  · rw [same,snoc_read_last,z.1,snoc_read_last]
    exact eq
  · rw [snoc_read_old _ _ less,snoc_read_old _ _ (z.1 ▸ less)]
    exact z.2 j less

theorem cross_append (z : Cross P B C E d t r a b) (v : Cross P B C E d t r c e) :
    Cross P B C E d t r (append a c) (append b e) := by
  let F (j : N M) := j ≤ lo c → Cross P B C E d t r (appendPrefix a c j) (appendPrefix b e j)
  have dc : D (base M) (fun y => F (asN M y)) := by
    let k := Num.norm (V.root M)
    exact (k.le (Num.const _)).imp (cross_code P B C E d t (Num.const r)
      (append_prefix_code (Num.const a) (Num.const c) k) (append_prefix_code (Num.const b) (Num.const e) k))
  unfold append
  rw [← v.1]
  apply D.ind (r:=F) dc _ _ (lo c) (.inl rfl)
  · intro _
    rw [append_prefix_zero,append_prefix_zero]
    exact z
  intro j ih je
  rw [append_prefix_succ,append_prefix_succ]
  exact cross_snoc (ih (.inr (Sle.mp je))) (v.2 j (Sle.mp je))

theorem cross_mark (au : active P u) (ar : active P r) (m : MarkStep P u r)
    (z : symbolAt P B C E d u a = symbolAt P B C E t u b) :
    markAt P B C E d u r a = markAt P B C E t u r b := by
  obtain ⟨p',l⟩ := op_inj z
  rw [mark_read au ar m,mark_read au ar m,snoc_path_eq.mpr p',l]

theorem cross_lift (ha : IU4102.ord P.a) (au : active P u) (ar : active P r)
    (le : IU4102.le (rank P.I u) (rank P.I r)) :
    liftAt P B C E d u r a = liftAt P B C E t u r b ↔
      symbolAt P B C E d u a = symbolAt P B C E t u b := by
  rw [lift_read ha au ar le,lift_read ha au ar le]
  unfold liftedSpine symbolAt fromName
  exact IU4101ParentedValueBank.ordered_eq.trans
    ((and_congr (carry_same _ _ _ _) Iff.rfl).trans IU4101ParentedValueBank.ordered_eq.symm)

end IU4101Lock
