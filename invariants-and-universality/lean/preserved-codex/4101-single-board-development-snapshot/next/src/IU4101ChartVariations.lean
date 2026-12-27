import IU4101ChartTesting
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101RankLabelledDemands
open IU4101LookupBank IU4101TwoSortSeparation IU4101PhysicalInteger IU4101OrdinalWords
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


variable {i : M.obj}

def Screens (s : Setting M) (h : Batch M) (d : M.obj) (r w : N M) :=
  ∃ U, Flexible s h d (rank s.P.I r) U ∧ ∀ x, Occurs s d r w x → Occurs s d r U x

theorem bottom_screen (act : Actual s h D₀) (hd : M.mem d s.P.X) (ar : active s.P r)
    (zr : IU4102.void (rank s.P.I r)) (w : N M) : Screens s h d r w := by
  refine ⟨w,⟨lo w,0,?_⟩,fun _ o => o⟩
  intro m _
  have word := IU4101BottomRecords.word_at_is_word (rank s.P.I r) d (namesWord s.P r w)
  rw [show lo (namesWord s.P r w) = lo w from lo_tab _ _] at word
  have yes : IU4101BottomRecords.PrintedRecord (Aligned h.p) (rank s.P.I r) d
      (IU4101BottomWords.payload (Aligned h.p) m (lo w)
        (IU4101BottomRecords.wordAt (rank s.P.I r) d (namesWord s.P r w))) :=
    ⟨m,lo w,_,word.1,fun j hj => ⟨_,word.2 _ hj⟩,rfl⟩
  obtain ⟨k,eq⟩ := (exact_values act.raw).2 _ |>.mpr yes
  rw [rank_index_read ar]
  exact ⟨k,actual_zero_view s h act hd ar zr eq⟩

theorem limit_screen (hd : M.mem d s.P.X) (ar : active s.P r)
    (li : IU4102.lim (rank s.P.I r)) (w : N M) : Screens s h d r w := by
  let bank := oldPackets s.P s.L s.B s.C s.E d r 0
  let cap := limitCap s.P s.L s.W s.B s.C s.E d r 0
  refine ⟨endpointWord s.P s.L r bank w,⟨endpointLabelBody bank w,cap,?_⟩,fun _ o => occurs_append s o⟩
  intro m big
  obtain ⟨k,e,_⟩ := fresh_limit_slot s.trees s.zero s.allocation ar li
    (pref:=0) (free:=w) (w:=0) big
  have sem := path_alias s hd ar li e
  dsimp only [IU4101CanonicalLimitPacket.view] at sem
  rw [lo_cp,lo_cp,hi_cp,hi_cp] at sem
  refine ⟨k,?_⟩
  dsimp only [term,bookOf,IU4101CanonicalRawPoint.lowerView,limitViewAt,IU4101CanonicalLimitPacket.view]
  rw [ite_eq_right li.1,ite_eq_left li,rank_index_read ar,lo_cp,hi_cp]
  exact sem

end IU4101Chart
