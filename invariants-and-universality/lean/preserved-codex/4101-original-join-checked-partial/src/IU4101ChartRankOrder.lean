import IU4101ChartRankKey
open IU4101Dictionary IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative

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



theorem bound_iff (x : M.obj) : M.mem x (M.succ s.P.a) ↔ IU4102.le x s.P.a := by
  rw [Sets.succ,M.union_spec]
  constructor
  · rintro ⟨y,hy,hx⟩
    rcases (M.pair_spec _ _ _).mp hy with rfl|rfl
    · exact .inl hx
    · exact .inr (((M.pair_spec _ _ _).mp hx).elim id id)
  · rintro (hx|hx)
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),hx⟩
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl hx)⟩

theorem minimal_rank {P : M.obj → Prop} (d : D (base M) P)
    (ex : ∃ x, IU4102.le x s.P.a ∧ P x) :
    ∃ x, IU4102.le x s.P.a ∧ P x ∧ ∀ y, M.mem y x → ¬ P y := by
  obtain ⟨B,hB⟩ := sep (M.succ s.P.a) d
  obtain ⟨x,l,p⟩ := ex
  obtain ⟨z,hz,u⟩ := s.P.H.2.1 B (fun h => h x ((hB x).mpr ⟨(bound_iff s x).mpr l,p⟩))
  obtain ⟨r,t⟩ := (hB z).mp hz
  have za := (bound_iff s z).mp r
  exact ⟨z,za,t,fun y yz py => u y yz ((hB y).mpr
    ⟨(bound_iff s y).mpr (.inl (IU4103.subOfLe s.trees.height za _ yz)),py⟩)⟩

theorem jump_wf (U : M.obj) (sub : M.sub U M.omega)
    (pos : ¬ IU4102.void U) :
    ∃ i : N M, M.mem i.v U ∧ ∀ j : N M, M.mem j.v U → ¬ Jump s i j := by
  let P (x : M.obj) := ∃ n : N M, RankKey s x n ∧ M.mem n.v U
  have d : D (base M) P := by
    apply D.exN
    let n := Num.norm (V.last (base M))
    exact (rank_num s (V.root M).up n).and (n.v.mem (V.const _))
  by_cases ex : ∃ x, IU4102.le x s.P.a ∧ P x
  · obtain ⟨x,_,⟨i,hi,ui⟩,mn⟩ := minimal_rank s d ex
    refine ⟨i,ui,?_⟩
    rintro j uj ⟨a,b,ai,bj,ba⟩
    exact mn b (key_obj s ai hi ▸ ba) ⟨j,bj,uj⟩
  · obtain ⟨i,ui⟩ := Classical.not_forall.mp pos
    have hi : M.mem i U := Classical.byContradiction ui
    refine ⟨⟨i,sub _ hi⟩,hi,?_⟩
    rintro j _ ⟨x,_,k,_⟩
    exact ex ⟨x,key_le s k,_,k,hi⟩

end IU4101Chart
