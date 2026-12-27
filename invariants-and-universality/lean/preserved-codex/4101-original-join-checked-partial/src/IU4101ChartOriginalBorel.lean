import IU4101ChartRelayRead
open IU4101Dictionary IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative
open InvariantsUniversality.Chapter6.InternalJ IU4101ProductRows IU4101Cantor

open IU4101RawNameCircuit IU4101CircuitUnion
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



theorem substitute_tests {B X S T f : M.obj}
    (test : Presented B X (fun x k => IU4102.row S k.v x))
    (dom : ∀ x y, IU4102.val f x y → M.mem x X) (bs : IU4101.Borel M.omega S T f) :
    IU4101.Borel M.omega B T f := by
  obtain ⟨E,K,p,dp,me,mk,fe,run⟩ := test
  obtain ⟨F,L,O,mf,ml,mo,ff,ev⟩ := bs
  obtain ⟨G,mg,ed⟩ := actual_matrix (Relays E F L p) (fun i j =>
    (IU4101CircuitUnion.edges_code E F i j).or (via_gate_code L dp i j))
  obtain ⟨H,mh,lb⟩ := actual_matrix (fun i j : N M => lo i = 0 ∧ IU4102.val K (hi i).v j.v)
    (fun i j => (i.lo.eq (Num.const 0)).and (value_formula K i.hi j))
  obtain ⟨P,mp,out⟩ := actual_matrix (fun i j : N M => lo j = 1 ∧ IU4102.val O i.v (hi j).v)
    (fun i j => (j.lo.eq (Num.const 1)).and (value_formula O i j.hi))
  refine ⟨G,H,P,mg,mh,mp,relays_well fe ff mg ed,fun x y xy => ?_⟩
  obtain ⟨t,a,r⟩ := run x (dom _ _ xy)
  obtain ⟨u,b,o⟩ := ev x y xy
  obtain ⟨v,c,h⟩ := relays_eval me mf ml mk mg mh ed lb a r b
  refine ⟨v,c,fun k kw => (o _ kw).trans ?_⟩
  let i : N M := ⟨k,kw⟩
  constructor
  · rintro ⟨j,jw,z,q⟩
    let m : N M := ⟨j,jw⟩
    refine ⟨_,(gate 1 m).ok,(out i _).mpr ?_,(h m).mpr q⟩
    simp only [gate,lo_cp,hi_cp,true_and]
    exact z
  · rintro ⟨j,jw,z,q⟩
    let m : N M := ⟨j,jw⟩
    obtain ⟨e,w⟩ := (out i m).mp z
    have eq : gate 1 (hi m) = m := by unfold gate; rw [←e,IU4101DenseMixed.pair_split]
    exact ⟨_,(hi m).ok,w,(h _).mp (eq.symm ▸ q)⟩

theorem retained_output {B f : M.obj} (bo : IU4101.Borel M.omega B s.R f) :
    IU4101.Borel M.omega B s.P.O f := by
  obtain ⟨E,L,O,me,ml,mo,wf,ev⟩ := bo
  obtain ⟨G,mg,read⟩ := actual_matrix
    (fun i j : N M => IU4102.val O (IU4101BasisTransport.retained i).v j.v)
    (fun i j => value_formula O (IU4101BasisTransport.retained_code i) j)
  refine ⟨E,L,G,me,ml,mg,wf,fun x y xy => ?_⟩
  obtain ⟨t,h,r⟩ := ev _ _ xy
  refine ⟨t,h,fun k kw => ?_⟩
  let i : N M := ⟨k,kw⟩
  refine (s.basis.single i y).1.symm.trans ((r _ (IU4101BasisTransport.retained i).ok).trans ?_)
  constructor
  · rintro ⟨j,jw,o,u⟩
    exact ⟨j,jw,(read i ⟨j,jw⟩).mpr o,u⟩
  · rintro ⟨j,jw,o,u⟩
    exact ⟨j,jw,(read i ⟨j,jw⟩).mp o,u⟩

theorem original_borel {f : M.obj} (dom : ∀ x y, IU4102.val f x y → M.mem x s.P.X)
    (bo : IU4101.Borel M.omega s.R s.R f) : IU4101.Borel M.omega s.P.O s.P.O f :=
  retained_output s (substitute_tests (original_tests s) dom bo)

theorem original_family :
    IU4101.Simultaneous M.omega s.P.X s.R s.J s.P.a ↔
      IU4101.Simultaneous M.omega s.P.X s.P.O s.J s.P.a := by
  refine ⟨?_,refine_family s⟩
  intro sim θ F hθ fs
  obtain ⟨r,j,g,bo,cuts,red,eq⟩ := sim θ F hθ fs
  exact ⟨r,j,g,original_borel s (fun _ _ v => (IU4103.typed g v).1) bo,cuts,red,eq⟩

end IU4101Chart
