import IU4101LockClimb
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
variable (s : Setting M) {f g u v : M.obj}

theorem all_digits (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (h : PairRecord s d f g r j) (ih : i ≤ j) :
    asN M (read M f i.v) = asN M (read M g i.v) := by
  rcases ih with e|lt
  · subst i
    exact packet_digit s h
  obtain ⟨k,eq⟩ := (casesN j).resolve_left (fun e => lt0 i (e ▸ lt))
  subst j
  let F := fun o => Agrees s.P s.B s.C s.E d (rungIndex s.P s.L r o)
    (rowPkt s d f r o) (rowPkt s d g r o)
  have code : TestCode F := by
    intro Γ A k dk
    let p := fun u => along_code s.P s.L s.B s.C s.E (V.const d) (V.const u) (Num.const r) dk.s
    exact ((IU4101PhysicalLabelWord.label_code (p f)).eq (IU4101PhysicalLabelWord.label_code (p g))).and
      (semantic_word_code s.P s.B s.C s.E (V.const d) (rung_index_code s.P s.L (Num.const r) dk)
        (IU4101PhysicalLabelWord.word_code s.P (p f)) (IU4101PhysicalLabelWord.word_code s.P (p g)))
  exact packet_digit s (read_packet s ar li (descend code
    (fun _ _ z => previous s ar li (read_packet s ar li z)) (previous s ar li h) (ltS.mp lt)))

theorem child_unique (ua : M.mem u s.P.a) (rel : IU4102.rel s.L u j.v v)
    (h : PairRecord s d (slotWord s.W v a) (slotWord s.W v b) (rankIndex s.P u) j) : a = b := by
  have lim := (IU4103.typed s.trees.ladders.1 rel.choose_spec.1).1.2
  obtain ⟨ru,ar⟩ := rank_index_actual (P:=s.P) ua
  have readD (i : N M) := all_digits (i:=i) s ar (ru.symm ▸ lim) h
  obtain ⟨fa,ka⟩ := slot_word_read s.trees ua rel a
  obtain ⟨fb,kb⟩ := slot_word_read s.trees ua rel b
  have eq : slotWord s.W v a = slotWord s.W v b := by
    apply IU4101TargetRows.old_graph_eq_read s.P.H fa fb
    intro z zh
    let t := (⟨z,IU311Internal.bounded_nat (S j) z zh⟩ : N M)
    have ea := (IU4103.typed fa (legal_read_old fa zh)).2
    have eb := (IU4103.typed fb (legal_read_old fb zh)).2
    have w := readD (i:=t) (ltS.mp zh)
    exact congrArg N.v ((asN_v (⟨_,ea⟩ : N M)).symm.trans
      (w.trans (asN_v (⟨_,eb⟩ : N M))))
  obtain ⟨bank,hb,gb,_⟩ := s.trees.words.slots u j.v v (S j).v ua rel (original_succ j)
  rw [word_bank_read s.trees.words hb] at ka kb
  rw [eq] at ka
  exact N.ext (IU4103.unique gb ka kb)

/-- Parent codes are compared by descending all the way to the root,
including nonstandard depths of the internal word. -/
theorem packet_unique
    (h : SemanticRecord s.P s.B s.C s.E d (allPacket s.P s.L s.W s.B s.C s.E d v a)
      (allPacket s.P s.L s.W s.B s.C s.E d v b)) : a = b := by
  by_cases addr : ∃ u j, M.mem u s.P.a ∧ IU4102.rel s.L u j v
  · obtain ⟨u,m,ua,rel⟩ := addr
    have lim := (IU4103.typed s.trees.ladders.1 rel.choose_spec.1).1.2
    let j : N M := ⟨m,(s.trees.spaced.omegaSlots u ua lim m).mp ⟨v,rel⟩⟩
    rw [all_packet_addressed (d:=j) s.trees ua rel,all_packet_addressed (d:=j) s.trees ua rel] at h
    exact child_unique s ua (j:=j) rel h
  rw [all_packet_free addr,all_packet_free addr] at h
  have t := fun k => packet_at_fields s.P s.B s.C s.E d (rankIndex s.P v) k (noParent M)
  have e := same_record ((t a).2.1.trans (t b).2.1.symm) h
  rw [(t a).2.2.2.1,(t b).2.2.2.1] at e
  exact ranked_record_inj e

theorem no_high : ¬ HighTwin s d v w := by
  rintro ⟨_,_,ne,_,_,h⟩
  exact ne (packet_unique s h)

end IU4101Lock
