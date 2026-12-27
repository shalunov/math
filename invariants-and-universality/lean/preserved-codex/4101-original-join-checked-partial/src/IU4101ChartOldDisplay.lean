import IU4101ChartAlong
open IU4101LimitMarkerDigits IU4101LimitActualDigits IU4101LimitAlphabet IU4101LimitFreeBranch
open IU4101LimitBranchInjective IU4101LimitMessages IU4101CanonicalPaths IU4101LimitActualPath
open IU4101ClosedPathFreeze IU4101AddressedPacket IU4101SubtreeWordSwap

open IU4101DepthSort
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101RankLabelledDemands
open IU4101UpperSemanticPlacement IU4101LookupBank IU4101TwoSortSeparation IU4101PhysicalInteger IU4101OrdinalWords
open IU4101FreshCanonicalChild IU4101PhysicalCandidate IU4101OrdinalRecordRoster IU4101PhysicalWordSemantics
open IU4101LimitEndpointPlacement IU4101CanonicalLimitPacket IU4101BottomPhysicalPlacement
open IU4101LimitFreshSlot IU4101CanonicalBottomBank IU4101BottomBoard IU4101PhysicalRecordRestriction IU4101UpperFieldRoster

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101TypedGuardTests IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords
open IU4101PhysicalFreeze IU4101CoreRequestSequence IU4101SingleMatching IU4101SingleTreeDock
open IU4101TemporaryTreeCompletion IU4101MatchingCertificate IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
open IU4101FiniteRenderBorel IU4101CircuitExtension IU4101UniformRawLeaf
open IU4101LimitRungClasses IU4101UniformRankEquations IU4101MarkerSpine IU4101LookupPoolAlignment
noncomputable section
namespace IU4101Chart
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

variable (s : Setting M) (h : Batch M) {D₀ d t x y : M.obj} {a b r k l n m j : N M}



variable {p q f g : N M}

theorem split_old (hr : Lim s r) (len : lo a = lo b) (e : oldLabels a = oldLabels b)
    (eq : Cross s.P s.B s.C s.E d t r (liftedPathWords s.P s.L r a) (liftedPathWords s.P s.L r b))
    (ih : j < lo a) :
    Display s.P s.B s.C s.E d t (rise s r j) (look a j) (look b j) := by
  let F := fun z => Cross s.P s.B s.C s.E d t r (blocks s.P s.L r a z) (blocks s.P s.L r b z)
  have dc : TestCode F := fun z => cross_code s.P s.B s.C s.E d t (Num.const r)
    (blocks_code s.P s.L r a z) (blocks_code s.P s.L r b z)
  have parts (i : N M) (lt : i < lo a) (g : F (S i)) : F i ∧
      Cross s.P s.B s.C s.E d t r (liftedOldWord s.P s.L r a i) (liftedOldWord s.P s.L r b i) := by
    unfold F at g
    rw [blocks_succ,blocks_succ] at g
    exact split_join (blocks_length s.P s.L r len e (.inr lt)) (one_length s.P s.L r len e lt) g
  have fin : F (lo a) := by
    unfold F
    rw [show blocks s.P s.L r b (lo a) = liftedPathWords s.P s.L r b by rw [len]; rfl]
    exact eq
  have block := (parts j ih (descend dc (fun _ lt g => (parts _ lt g).1) fin (Sle.mpr ih))).2
  obtain ⟨aj,rel⟩ := IU4101Lock.rung_info s hr.1 hr.2 j
  exact ⟨labels_read len e ih,(higher_cross s aj hr.1 (.inl (ladderRankBelow s.trees.ladders rel))).mp block⟩

abbrev before (s : Setting M) (d : M.obj) (r p : N M) := oldPackets s.P s.L s.B s.C s.E d r p
abbrev historyOf (s : Setting M) (d : M.obj) (r p : N M) :=
  oldPrefixGraph s.P s.B s.C s.E d (before s d r p)

theorem history_read (d : M.obj) (r : N M) (lt : j < lo p) :
    read M (historyOf s d r p) j.v =
      IU4101PhysicalCandidate.realize s.P s.B s.C s.E d (rowPkt s d (pad p) r j) := by
  rw [historyOf,(old_prefix_read _ _ _ _ _ _).2 _ (by rw [before,oldPackets,lo_tab]; exact lt),
    before,old_packet_read _ _ _ _ _ _ _ _ lt]
  rfl

theorem history_iff (hr : Lim s r) (e : Earlier s h d t (rank s.P.I r)) (len : lo p = lo q) :
    (∀ j : N M, j < lo p → read M (historyOf s d r p) j.v = read M (historyOf s t r q) j.v) ↔
    oldLabels (before s d r p) = oldLabels (before s t r q) ∧
      Cross s.P s.B s.C s.E d t r (liftedPathWords s.P s.L r (before s d r p))
        (liftedPathWords s.P s.L r (before s t r q)) := by
  have hp : lo (before s d r p) = lo p := lo_tab _ _
  have hq : lo (before s t r q) = lo q := lo_tab _ _
  have count := hp.trans (len.trans hq.symm)
  constructor
  · intro all
    have ok (j : N M) (lt : j < lo p) : recordEq s d t (pad p) (pad q) r j := by
      have z := all j lt
      rw [history_read s d r lt,history_read s t r (len ▸ lt)] at z
      exact z
    apply cross_blocks s hr.1 hr.2 count
    intro j lt
    have jp := hp ▸ lt
    rw [before,before,old_packet_read _ _ _ _ _ _ _ _ jp,old_packet_read _ _ _ _ _ _ _ _ (len ▸ jp)]
    exact from_rungs s hr ok jp
  rintro ⟨labels,word⟩ j lt
  have z := split_old s hr count labels word (hp.symm ▸ lt)
  rw [before,before,old_packet_read _ _ _ _ _ _ _ _ lt,old_packet_read _ _ _ _ _ _ _ _ (len ▸ lt)] at z
  rw [history_read s d r lt,history_read s t r (len ▸ lt)]
  exact rung_reads s h hr e z

end IU4101Chart
