import IU4101ChartCross
open IU4101Dictionary IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative
open InvariantsUniversality.Chapter6.InternalJ IU4101ProductRows IU4101Cantor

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



def Residual (Q b t Z : M.obj) :=
  ∃ c, IU4102.tail t s.P.a c ∧ M.mem c b ∧ ¬ IU4102.void c ∧
    IU4102.emb (IU4102.row Q b) (IU4102.row Q c) ∧ Drop s b c ∧
    ∃ f, IU4102.graph f (IU4102.row Q s.P.a) (IU4102.el Z) ∧
      (∀ z, ∃ A, ∀ x, M.mem x A ↔ IU4102.row Q s.P.a x ∧ IU4102.val f x z) ∧
      ∀ z A, (∀ x, M.mem x A ↔ IU4102.row Q s.P.a x ∧ IU4102.val f x z) →
        IU4102.emb (IU4102.el A) (IU4102.row Q c)

theorem residual (ad : IU4102.AD M.omega)
    {L C E Q b t Z : M.obj} (lad : IU4102.ladder M.omega s.P.a L)
    (tw : IU4102.tower M.omega s.P.a L C E Q)
    (ba : IU4102.le b s.P.a) (cut : IU4101.Threshold s.P.a b t)
    (all : IU4101.Every Q s.P.a b Z) (inc : IU4102.emb (IU4102.row Q t) (IU4102.el Z)) :
    Residual s Q b t Z := by
  obtain ⟨R,q,geom,att,_⟩ := arbitrary_geometry s ad lad tw
  obtain ⟨c,tail,cb⟩ := cut.2.1
  obtain ⟨f,g,rows,upper⟩ := IU4101.avoidingMap s.P.H s.P.hw tw s.trees.height cut.1 geom
    (IU4101.inhabitedTop s.P.H s.trees.height att) tail inc
  obtain ⟨z,A,_,atZ,embed⟩ := all f g
  have rev := IU4103.compose s.P.H embed (upper z A atZ)
  obtain ⟨pc,drop⟩ := reverse_injection s ad lad tw ba cb rev
  exact ⟨c,tail,cb,pc,rev,drop,f,g,rows,upper⟩

def UnresolvedTail (Q : M.obj) :=
  ∃ b t Z, ¬ IU4102.void b ∧ IU4102.le b s.P.a ∧ IU4101.Threshold s.P.a b t ∧
    IU4101.Every Q s.P.a b Z ∧ IU4102.emb (IU4102.row Q t) (IU4102.el Z) ∧ Residual s Q b t Z

theorem threshold_boundary (ad : IU4102.AD M.omega)
    {L C E Q : M.obj} (lad : IU4102.ladder M.omega s.P.a L)
    (tw : IU4102.tower M.omega s.P.a L C E Q) :
    IU4101.Both M.omega s.P.X s.R s.J s.P.a Q ↔ ¬ UnresolvedPair s ∧ ¬ UnresolvedTail s Q := by
  have ha := s.trees.height
  obtain ⟨R,q,geom,att,pres⟩ := arbitrary_geometry s ad lad tw
  rw [pair_criterion]
  constructor
  · rintro ⟨tests,sim⟩
    refine ⟨sim,?_⟩
    rintro ⟨b,t,Z,pb,ba,cut,all,inc,_⟩
    exact ((tests _ pb ba).2 _ cut Z).mp all inc
  · rintro ⟨sim,good⟩
    refine ⟨?_,sim⟩
    intro b pb ba
    refine ⟨IU4101.thresholdExists s.P.H ha (IU4101.leOrd ha ba) pb,?_⟩
    intro t cut Z
    refine ⟨?_,IU4101.forcedFiber s.P.H s.P.hw tw lad ha geom att pres sim cut⟩
    intro all inc
    exact good ⟨b,t,Z,pb,ba,cut,all,inc,residual s ad lad tw ba cut all inc⟩

theorem literal_boundary {V : Type u} [Membership V V]
    (H : IU4102.ZF V) {w α : V} (hw : IU4102.omega w) (ad : IU4102.AD w)
    (oa : IU4102.ord α) (pos : ¬ IU4102.void α) (cnt : IU4102.emb (IU4102.el α) (IU4102.el w)) :
    ∃ s : Setting (IU4101ModelInlet.ofZF H hw), s.P.a = α ∧
      ∀ L C E Q : V, IU4102.ladder w α L → IU4102.tower w α L C E Q →
        (IU4101.Both w s.P.X s.R s.J α Q ↔ ¬ UnresolvedPair s ∧ ¬ UnresolvedTail s Q) := by
  let K := IU4101ModelInlet.ofZF H hw
  obtain ⟨s,e⟩ := setting_exists (M:=K) H hw ad oa pos cnt
  refine ⟨s,e,?_⟩
  intro L C E Q lad tw
  rw [← e] at lad tw ⊢
  exact threshold_boundary s ad lad tw

end IU4101Chart
