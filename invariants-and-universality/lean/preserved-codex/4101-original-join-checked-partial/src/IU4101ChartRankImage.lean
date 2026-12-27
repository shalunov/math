import IU4101ChartRankOrder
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



variable (p : Real M)

def OrderedImage (E : (inner p).obj) :=
  ∀ i j : N (inner p), (inner p).atPair E i.v j.v ↔
    Jump s ((inclusion p).number i) ((inclusion p).number j)

theorem order_wf {E : (inner p).obj} (code : OrderedImage s p E) :
    Brief824.Rank.wf (inner p).toSets (inner p).omega E := by
  let J := inclusion p
  intro U sub ne
  have pos : ¬ IU4102.void U := fun h =>
    ne ((inner p).ext _ _ fun x => ⟨fun t => (h x t).elim,
      fun t => ((inner p).empty_spec x t).elim⟩)
  obtain ⟨i,hi,mn⟩ := jump_wf s (J.i U) (J.omega ▸ J.initial.subUp sub)
    (fun v => pos ((J.initial.voidAbs U).mp v))
  obtain ⟨n,rfl⟩ := J.number_surj i
  refine ⟨n.v,(J.initial.mem _ _).mp hi,?_⟩
  intro y hy h
  exact mn (J.number ⟨y,sub _ hy⟩) ((J.initial.mem _ _).mpr hy)
    ((code n ⟨y,sub _ hy⟩).mp h)

theorem rank_image {E G : (inner p).obj} (code : OrderedImage s p E)
    (closed : Brief824.Rank.closed (inner p).toSets (inner p).omega E G)
    (total : ∀ i, (inner p).mem i (inner p).omega → ∃ r, (inner p).atPair G i r)
    (un : ∀ i a b, (inner p).atPair G i a → (inner p).atPair G i b → a = b)
    (key : RankKey s x k) : IU4102.val ((inclusion p).i G) k.v x := by
  let J := inclusion p
  let P (x : M.obj) := ∃ n : N M, RankKey s x n ∧ ¬ M.atPair (J.i G) n.v x
  have d : D (base M) P := by
    apply D.exN
    let n := Num.norm (V.last (base M))
    let x := (V.root M).up
    exact (rank_num s x n).and (((n.v.ord x).mem (V.const (J.i G))).neg)
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,za,⟨i,zi,wrong⟩,mn⟩ :=
    minimal_rank s d ⟨x,key_le s key,k,key,fun e => bad ((val_iff _ _ _).mpr e)⟩
  obtain ⟨n,rfl⟩ := J.number_surj i
  obtain ⟨r,nr⟩ := total n.v n.ok
  have ih (y : M.obj) (yz : M.mem y z) (j : N (inner p)) (yj : RankKey s y (J.number j)) :
      ∃ t, (inner p).atPair G j.v t ∧ J.i t = y := by
    have yes : M.atPair (J.i G) (J.number j).v y :=
      Classical.byContradiction fun no => mn _ yz ⟨_,yj,no⟩
    obtain ⟨t,vt,et⟩ := J.initial.value (x := j.v) ((val_iff _ _ _).mpr yes)
    exact ⟨t,(val_iff _ _ _).mp vt,et⟩
  have eq : J.i r = z := by
    apply M.ext
    intro u
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := (J.initial.down _ _).mp h
      obtain ⟨j,t,⟨hj,e⟩,jt,q⟩ := ((closed _ _ nr).2 v).mp hv
      obtain ⟨w,y,wn,yj,yw⟩ := (code n ⟨j,hj⟩).mp e
      have yz : M.mem y z := key_obj s wn zi ▸ yw
      obtain ⟨t',jt',et'⟩ := ih _ yz ⟨j,hj⟩ yj
      have et : J.i t = y := (congrArg J.i (un _ _ _ jt jt')).trans et'
      rcases q with rfl|vt
      · exact et.symm ▸ yz
      · have tr : IU4102.tr z := za.elim (fun l => s.trees.height.2 _ l)
          (fun l => l.symm ▸ s.trees.height.1)
        exact tr y yz _ (et ▸ (J.initial.mem _ _).mpr vt)
    · intro uz
      obtain ⟨m,um⟩ := key_at s (.inl (IU4103.subOfLe s.trees.height za _ uz))
      obtain ⟨j,rfl⟩ := J.number_surj m
      obtain ⟨t,jt,et⟩ := ih _ uz j um
      have edge := (code n j).mpr ⟨z,u,zi,um,uz⟩
      exact (J.initial.down _ _).mpr ⟨t,((closed _ _ nr).2 t).mpr
        ⟨_,_,⟨j.ok,edge⟩,jt,.inl rfl⟩,et⟩
  apply wrong
  rw [← eq]
  exact (val_iff _ _ _).mp (J.initial.valUp ((val_iff _ _ _).mpr nr))

end IU4101Chart
