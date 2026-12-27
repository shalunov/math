import IU4101ChartInnerZF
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



theorem choice_graph (ac : Brief824.Relative.choice M.toSets) : IU4101.ChoiceInside M.obj := by
  intro A pos
  obtain ⟨R,ord,f,mf,inj,_⟩ := ac (M.sUnion A)
  let key (y : M.obj) := IU823FO.read M f y
  have correct (y : M.obj) (hy : M.mem y (M.sUnion A)) : key y = M.app f y := by
    apply pick_spec (mf.2 y hy).2
    intro z hz
    obtain ⟨t,_,e⟩ := mf.1 _ hz
    obtain ⟨rfl,h⟩ := op_inj e
    exact h
  let Good (x y : M.obj) := M.mem y x ∧ ∀ z, M.mem z x → ¬ M.mem (key z) (key y)
  let g (x : M.obj) := pick M.empty (Good x)
  have dg : V (base M) g := by
    apply (V.const M.empty).pick (r := Good)
    let x := (V.root M).up
    let y := V.last (base M)
    refine (y.mem x).and ?_
    apply D.all
    let z := V.last (base M).up
    exact (z.mem x.up).imp (((V.const f).rd z).mem ((V.const f).rd y.up)).neg
  have ok (x : M.obj) (hx : M.mem x A) : M.mem (g x) x := by
    have sub (y : M.obj) (hy : M.mem y x) : M.mem y (M.sUnion A) :=
      (M.union_spec _ _).mpr ⟨x,hx,hy⟩
    have bound (y : M.obj) (hy : M.mem y x) : M.mem (key y) R := by
      rw [correct y (sub y hy)]
      exact (mf.2 y (sub y hy)).1
    have defn : D (base M) (fun t => ∃ y, M.mem y x ∧ key y = t) := by
      apply D.ex
      let y := V.last (base M)
      exact (y.mem (V.const x)).and (((V.const f).rd y).eq (V.root M).up)
    obtain ⟨T,hT⟩ := sep R defn
    have inT (y : M.obj) (hy : M.mem y x) := (hT (key y)).mpr ⟨bound _ hy,y,hy,rfl⟩
    have nt : T ≠ M.empty := by
      intro e
      apply pos x hx
      intro y hy
      exact M.empty_spec _ (e ▸ inT _ hy)
    obtain ⟨r,hr,min⟩ := M.foundation T nt
    obtain ⟨_,y,hy,rfl⟩ := (hT r).mp hr
    have good : Good x y := ⟨hy,fun z hz bad => min _ bad (inT _ hz)⟩
    have un (z : M.obj) (hz : Good x z) : z = y := by
      rcases ord.2.2 _ _ (bound z hz.1) (bound y hy) with eq|zy|yz
      · rw [correct z (sub _ hz.1),correct y (sub _ hy)] at eq
        exact inj _ _ (sub _ hz.1) (sub _ hy) eq
      · exact (good.2 _ hz.1 zy).elim
      exact (hz.2 _ hy yz).elim
    exact (show g x = y from pick_spec good un).symm ▸ hy
  obtain ⟨gr,atg⟩ := built_graph A dg (P:=fun _ => True) (fun _ _ => trivial)
  refine ⟨_,gr,?_⟩
  intro x y e
  obtain ⟨hx,rfl⟩ := (atg _ _).mp e
  exact ok x hx

theorem inner_choice (p : Real M) : IU4101.ChoiceInside (inner p).obj :=
  choice_graph (parameter p).1.2

end IU4101Chart
