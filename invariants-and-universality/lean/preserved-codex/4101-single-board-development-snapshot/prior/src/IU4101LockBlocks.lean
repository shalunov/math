import IU4101LockPairs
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

theorem cross_block (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (eq : Display s.P s.B s.C s.E d t (rungIndex s.P s.L r j) (look a j) (look b j)) :
    Cross s.P s.B s.C s.E d t r (liftedOldWord s.P s.L r a j) (liftedOldWord s.P s.L r b j) := by
  obtain ⟨au,rel⟩ := rung_info s ar li j
  let u := rungIndex s.P s.L r j
  have code (v : N M) : Inside (fun i => liftName s.P u r (look v i)) :=
    graph_exists (lift_name_code s.P (Num.const u) (Num.const r) ((Num.const v).look (Num.norm (V.root M))))
  dsimp only [liftedOldWord]
  refine ⟨by rw [lo_tab,lo_tab,eq.2.1],?_⟩
  intro i ih
  rw [lo_tab] at ih
  rw [look_tab (code _) ih,look_tab (code _) (eq.2.1 ▸ ih)]
  exact (cross_lift s.trees.height au ar (.inl (ladderRankBelow s.trees.ladders rel))).mpr (eq.2.2 i ih)

theorem cross_blocks (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (len : lo a = lo b)
    (eq : ∀ j : N M, j < lo a →
      Display s.P s.B s.C s.E d t (rungIndex s.P s.L r j) (look a j) (look b j)) :
    oldLabels a = oldLabels b ∧
    Cross s.P s.B s.C s.E d t r (liftedPathWords s.P s.L r a) (liftedPathWords s.P s.L r b) := by
  constructor
  · rw [oldLabels,oldLabels,← len]
    exact tab_congr_inside (fun j => IU4101PhysicalLabelWord.label_code ((Num.const a).look j))
      (fun j => IU4101PhysicalLabelWord.label_code ((Num.const b).look j)) (fun j hj => (eq j hj).1)
  let F := fun j => j ≤ lo a →
    Cross s.P s.B s.C s.E d t r (blocks s.P s.L r a j) (blocks s.P s.L r b j)
  have dc : D (base M) (fun y => F (asN M y)) := by
    let k := Num.norm (V.root M)
    exact (k.le (Num.const _)).imp (cross_code s.P s.B s.C s.E d t (Num.const _)
      (blocks_code s.P s.L r a k) (blocks_code s.P s.L r b k))
  change Cross _ _ _ _ _ _ _ (blocks s.P s.L r a (lo a)) (blocks s.P s.L r b (lo b))
  rw [← len]
  apply D.ind (r:=F) dc _ _ _ (.inl rfl)
  · intro _
    have start (x : N M) : blocks s.P s.L r x 0 = emptyNum M :=
      iter_zero _ (fun di dz => append_code dz (lifted_old_word_code s.P s.L (Num.const r) (Num.const x) di))
    rw [start,start]
    exact ⟨rfl,fun j jh => (lt0 j (by simpa only [emptyNum,lo_tab] using jh)).elim⟩
  intro j ih le
  rw [blocks_succ,blocks_succ]
  exact cross_append (ih (.inr (Sle.mp le))) (cross_block s ar li (eq j (Sle.mp le)))

theorem copied_prefix (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (upto : Stop s d t (rank s.P.I r)) (a : N M) :
    let x := oldPackets s.P s.L s.B s.C s.E d r a
    ∃ b, let y := oldPackets s.P s.L s.B s.C s.E t r b
         lo x = lo y ∧ oldLabels x = oldLabels y ∧
         Cross s.P s.B s.C s.E d t r (liftedPathWords s.P s.L r x) (liftedPathWords s.P s.L r y) := by
  let b := tab (lo a) (shift s d t (pad a) r)
  have l : lo b = lo a := lo_tab _ _
  have sh (j : N M) (jh : j < lo a) :
      read M (pad b) j.v = (shift s d t (pad a) r j).v := by
    rw [(pad_spec b).2,padDigit,ite_eq_left (l.symm ▸ jh)]
    exact congrArg N.v (look_tab (graph_exists (shift_code s d t (pad a) r (Num.norm (V.root M)))) jh)
  have hops (j : N M) (_ : j < lo a) : Hop s d t (rungIndex s.P s.L r j) :=
    rung_hop s upto (IU4101.leOrd s.trees.height (.inl (active_mem ar))) ar li
      (.inl (ladderRankBelow s.trees.ladders (rung_info s ar li j).2))
  have len : lo (oldPackets s.P s.L s.B s.C s.E d r a) = lo (oldPackets s.P s.L s.B s.C s.E t r b) := by
    rw [oldPackets,oldPackets,lo_tab,lo_tab,l]
  refine ⟨b,len,cross_blocks s ar li len ?_⟩
  intro j jh
  rw [oldPackets,lo_tab] at jh
  rw [old_packet_read _ _ _ _ _ _ _ _ jh,old_packet_read _ _ _ _ _ _ _ _ (l.symm ▸ jh)]
  exact along_display s ar li hops sh jh

end IU4101Lock
