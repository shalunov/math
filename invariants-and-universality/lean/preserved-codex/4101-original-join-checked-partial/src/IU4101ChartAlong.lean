import IU4101ChartRung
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



variable {p q f g : N M} {F G : M.obj}

abbrev path (s : Setting M) (d : M.obj) (r k : N M) :=
  rankedBranch s.P s.L s.W s.B s.C s.E d r k

abbrev field (s : Setting M) (d : M.obj) (r k : N M) :=
  IU4101CanonicalLimitRoster.codeAt s.P s.L s.W s.B s.C s.E d r k

abbrev scroll (s : Setting M) (d : M.obj) (r a : N M) :=
  limitLine s.P s.L s.W s.B s.C s.E d r (lo a) (lo (hi a)) (hi (hi a))

theorem branch_reads (hr : Lim s r) (d : M.obj) (k : N M) :
    IU4103.maps (path s d r k) M.omega M.omega ∧
    ∀ j, IU4101PhysicalCandidate.realize s.P s.B s.C s.E d (rowPkt s d (path s d r k) r j) =
      read M (scroll s d r (field s d r k)) j.v := by
  let a := field s d r k
  obtain ⟨maps,_,eq,_⟩ := actual_canonical_branch (B:=s.B) (C:=s.C) (E:=s.E) (D:=d)
    s.trees s.zero s.allocation hr.1 hr.2 (lo a) (lo (hi a)) (hi (hi a))
  refine ⟨maps,fun j => ?_⟩
  exact (along_exact s.P s.L s.B s.C s.E d (path s d r k) r j).2.2.1.trans (eq j)

theorem slot_packet (hr : Lim s r) (d : M.obj) (k j : N M) :
    full s d (rank s.P.I (rise s r j)) (pathSlot s d r k j) = rowPkt s d (path s d r k) r j := by
  have m := (branch_reads s hr d k).1
  have eq := slot_word_initial s.trees hr.1 hr.2 m j
  simp only [slot,lo_cp,hi_cp] at eq
  unfold full pathSlot
  rw [all_packet_addressed s.trees (active_mem hr.1) (IU4101Lock.rung_info s hr.1 hr.2 j).2,rank_index_read hr.1]
  change along s.P s.L s.B s.C s.E d
    (IU4101PhysicalConeAction.slotWord s.W (rank s.P.I (rungIndex s.P s.L r j))
      (asN M (IU4101LimitLocation.address s.L s.W (rank s.P.I r) (path s d r k) j))) r (S j) = _
  rw [eq]
  exact along_eq_on_reads _ _ _ _ _ _ _ _ _ _ (omega_initial s.P.H m (S j)).2.2

theorem slot_view (hr : Lim s r) (d t : M.obj) (k l j : N M) :
    SameView (bookOf s h) d t (rank s.P.I (rise s r j)) (pathSlot s d r k j) (pathSlot s t r l j) ↔
      atRung s d t (path s d r k) (path s t r l) r j := by
  have ar := (IU4101Lock.rung_info s hr.1 hr.2 j).1
  have pre := (rung_predecessor s.trees s.zero s.allocation hr.1 hr.2 j).2
  rw [successor_display s h pre,rank_index_read ar]
  unfold atRung
  rw [← slot_packet s hr d,← slot_packet s hr t]

theorem rungs_iff (hr : Lim s r) (e : Earlier s h d t (rank s.P.I r)) (k l : N M) :
    rungs s h d t r k l ↔ scroll s d r (field s d r k) = scroll s t r (field s t r l) := by
  have a := (branch_reads s hr d k).2
  have b := (branch_reads s hr t l).2
  constructor
  · intro all
    apply IU311Internal.On.ext (extend_line_spec _ _ _ _ _ _ _ _ _ _ _ _ _).1
      (extend_line_spec _ _ _ _ _ _ _ _ _ _ _ _ _).1
    intro v hv
    let j : N M := ⟨v,hv⟩
    exact (a j).symm.trans ((rung_reads s h hr e ((slot_view s h hr d t k l j).mp (all j))).trans (b j))
  intro eq j
  apply (slot_view s h hr d t k l j).mpr
  apply from_rungs s hr _ (next j)
  intro i _
  exact (a i).trans ((congrArg (fun f => read M f i.v) eq).trans (b i).symm)

end IU4101Chart
