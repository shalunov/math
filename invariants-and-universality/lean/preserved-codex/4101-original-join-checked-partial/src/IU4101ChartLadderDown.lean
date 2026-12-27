import IU4101ChartLadderImage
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



variable {I : Model.{u}} (J : Inclusion I M)
theorem graph_down {G : I.obj} {X Y : M.obj → Prop} {X' Y' : I.obj → Prop}
    (g : IU4102.graph (J.i G) X Y)
    (domain : ∀ x, X (J.i x) ↔ X' x) (range : ∀ y, Y (J.i y) → Y' y) :
    IU4102.graph G X' Y' := by
  have j := J.initial
  constructor
  · intro t ht
    have h := (j.mem _ _).mpr ht
    obtain ⟨x,y,hx,hy,pr⟩ := g.1 _ h
    obtain ⟨u,v,_,rfl,rfl⟩ := j.back (f := G) ⟨_,h,pr⟩
    have e := (pair_iff _ _ _).mp (j.pairUp ((pair_iff (I.ordered u v) u v).mpr rfl))
    exact ⟨u,v,(domain _).mp hx,range _ hy,(pair_iff _ _ _).mpr
      (j.one _ _ (((pair_iff _ _ _).mp pr).trans e.symm))⟩
  · intro x hx
    obtain ⟨y,h⟩ := IU4103.total g ((domain _).mpr hx)
    obtain ⟨v,hv,rfl⟩ := j.value h
    exact ⟨v,fun z => ⟨fun a => j.one _ _ (IU4103.unique g (j.valUp a) h),
      fun e => e.symm ▸ hv⟩⟩

theorem ord_down {α : I.obj} (o : IU4102.ord (J.i α)) : IU4102.ord α := by
  have tr {u : I.obj} (h : IU4102.tr (J.i u)) : IU4102.tr u :=
    fun x hx y hy => (J.initial.mem _ _).mp
      (h _ ((J.initial.mem _ _).mpr hx) _ ((J.initial.mem _ _).mpr hy))
  exact ⟨tr o.1,fun x hx => tr (o.2 _ ((J.initial.mem _ _).mpr hx))⟩

theorem ladder_down {α L : I.obj} (h : IU4102.ladder M.omega (J.i α) (J.i L)) :
    IU4102.ladder I.omega α L := by
  have j := J.initial
  have domain (x : I.obj) :
      IU4102.le (J.i x) (J.i α) ∧ IU4102.lim (J.i x) ↔ IU4102.le x α ∧ IU4102.lim x :=
    and_congr (or_congr (j.mem _ _) ⟨j.one _ _,congrArg J.i⟩) (j.limAbs x)
  refine ⟨graph_down J h.1 domain (fun _ _ => trivial),?_⟩
  intro x l e
  rcases h.2 _ _ (j.valUp e) with ⟨g,id⟩|⟨g,m,c⟩
  · exact .inl ⟨graph_down J g (fun _ => j.mem _ _) (fun _ => (j.mem _ _).mp),
      fun k hk => (j.valAbs _ _ _).mp (id _ ((j.mem _ _).mpr hk))⟩
  · have nat (n : I.obj) : IU4102.el M.omega (J.i n) ↔ IU4102.el I.omega n :=
      J.omega ▸ j.mem n I.omega
    refine .inr ⟨graph_down J g nat (fun _ => (j.mem _ _).mp),?_,?_⟩
    · intro a b u v au bv ab
      exact (j.mem _ _).mp (m _ _ _ _ (j.valUp au) (j.valUp bv) ((j.mem _ _).mpr ab))
    · intro u hu
      obtain ⟨a,b,ab,ub⟩ := c _ ((j.mem _ _).mpr hu)
      obtain ⟨i,v,hiv,rfl,rfl⟩ := j.back ab
      exact ⟨i,v,hiv,(j.mem _ _).mp ub⟩

end IU4101Chart
