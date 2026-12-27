import IU4101ChartConverse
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



def JumpReduction (b c : M.obj) :=
  ∃ (T g A₀ L O : M.obj) (p : Real M) (P : PresentationIn s p b c T A₀ L O)
    (W : WiringData (inner p)) (R d : (inner p).obj),
    IU4102.succ P.c₀ P.b₀ ∧ IU4102.ZF (inner p).obj ∧ IU4101.ChoiceInside (inner p).obj ∧
    FixedTarget s c T ∧ IU4101.Reduction M.omega s.P.X s.R s.J b s.C s.E c T g ∧
    IU4101.Founded M.omega A₀ ∧ IU4101.OnCode M.omega s.R T g A₀ L O ∧
    Wired s p W ∧ Ranks W P.H.a P.X R ∧ (actual_pin s P R).Valid ∧
    ReductionIn s P (g:=g) d R

theorem adjacent (ad : IU4102.AD M.omega) {L C E Q b c : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q)
    (ba : IU4102.le b s.P.a) (cb : M.mem c b)
    (inj : IU4102.emb (IU4102.row Q b) (IU4102.row Q c)) :
    ∃ u, IU4102.succ c u ∧ IU4102.le u b ∧ IU4102.le u s.P.a ∧
      IU4102.emb (IU4102.row Q u) (IU4102.row Q c) ∧ JumpReduction s u c := by
  obtain ⟨R,q,geom,att,_⟩ := arbitrary_geometry s ad lad tw
  have occ := IU4101.inhabitedCodes s.P.H s.P.hw tw s.trees.height geom att
  obtain ⟨u,h⟩ := IU4103.adjunction s.P.H c c
  have cu : IU4102.succ c u := h
  have ub := IU4103.succLt s.P.H (IU4101.leOrd s.trees.height ba) cu cb
  have ua := IU4103.leTrans s.trees.height ub ba
  have rev := IU4103.compose s.P.H
    (IU4101.rowMono s.P.H tw lad s.trees.height s.P.hw occ ub ba) inj
  obtain ⟨_,T,g,A₀,L₀,O,p,P,W,R₀,d,data⟩ :=
    injection_descent s ad lad tw ua (IU4103.succMem cu) rev
  have succ : IU4102.succ P.c₀ P.b₀ := by
    apply ((inclusion p).initial.succAbs _ _).mp
    rw [P.target,P.source]
    exact cu
  exact ⟨u,cu,ub,ua,rev,T,g,A₀,L₀,O,p,P,W,R₀,d,succ,inner_zf p,inner_choice p,data⟩

def DirectFailure (Q : M.obj) :=
  ∃ b t Z c u, ¬ IU4102.void b ∧ IU4102.le b s.P.a ∧ IU4101.Threshold s.P.a b t ∧
    IU4101.Every Q s.P.a b Z ∧ IU4102.emb (IU4102.row Q t) (IU4102.el Z) ∧
    IU4102.tail t s.P.a c ∧ M.mem c b ∧ ¬ IU4102.void c ∧
    IU4102.succ c u ∧ IU4102.le u b ∧ IU4102.le u s.P.a ∧
    IU4102.emb (IU4102.row Q u) (IU4102.row Q c) ∧ JumpReduction s u c ∧
    ∃ f, IU4102.graph f (IU4102.row Q s.P.a) (IU4102.el Z) ∧
      (∀ z, ∃ A, ∀ x, M.mem x A ↔ IU4102.row Q s.P.a x ∧ IU4102.val f x z) ∧
      ∀ z A, (∀ x, M.mem x A ↔ IU4102.row Q s.P.a x ∧ IU4102.val f x z) →
        IU4102.emb (IU4102.el A) (IU4102.row Q c)

theorem threshold_failure (ad : IU4102.AD M.omega) {L C E Q : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q) :
    UnresolvedTail s Q ↔ DirectFailure s Q := by
  constructor
  · rintro ⟨b,t,Z,pb,ba,cut,all,inc,c,tc,cb,pc,rev,_,f,h⟩
    obtain ⟨u,cu,ub,ua,small,reduction⟩ := adjacent s ad lad tw ba cb rev
    exact ⟨b,t,Z,c,u,pb,ba,cut,all,inc,tc,cb,pc,cu,ub,ua,small,reduction,f,h⟩
  · rintro ⟨b,t,Z,_,_,pb,ba,cut,all,inc,_⟩
    exact ⟨b,t,Z,pb,ba,cut,all,inc,residual s ad lad tw ba cut all inc⟩

end IU4101Chart
