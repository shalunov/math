import IU4101ChartValid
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



variable {p : Real M} {b c T A₀ L O g : M.obj}
variable (P : PresentationIn s p b c T A₀ L O)

def ReductionIn (d R : (inner p).obj) :=
  Realization s P (g:=g) d ∧
    IU4101.Reduction (inner p).omega P.X P.B R P.b₀ P.H.C P.H.E P.c₀ P.U d ∧
    ¬ (actual_pin s P R).Bad

theorem reduction_inside {R : (inner p).obj} (valid : (actual_pin s P R).Valid)
    (chart : FixedTarget s c T)
    (red : IU4101.Reduction M.omega s.P.X s.R s.J b s.C s.E c T g)
    (wf : IU4101.Founded M.omega A₀) (on : IU4101.OnCode M.omega s.R T g A₀ L O) :
    ∃ d, ReductionIn s P (g:=g) d R := by
  obtain ⟨d,real⟩ := evaluated s P chart red wf on
  obtain ⟨_,Y,_,car,basic,_⟩ := chart
  have clear := (actual_pin s P R).clear s.P.H s.trees.height s.trees.ladders
    s.tower valid wf car basic red on
  refine ⟨d,real,⟨real.1,real.2.1,?_⟩,clear⟩
  intro x y u v xu yv
  have eq : IU4102.meet s.J ((inclusion p).i P.b₀) ((inclusion p).i x) ((inclusion p).i y) ↔
      IU4102.meet R P.b₀ x y :=
    valid.rawComparison _ _ (IU4103.typed real.1 xu).1 (IU4103.typed real.1 yv).1
  rw [P.source] at eq
  exact eq.symm.trans (real.2.2.2.2.2 _ _ _ _ xu yv)

def Descent (b c : M.obj) :=
  ∃ (T g A₀ L O : M.obj) (p : Real M) (P : PresentationIn s p b c T A₀ L O)
    (W : WiringData (inner p)) (R d : (inner p).obj),
    FixedTarget s c T ∧ IU4101.Reduction M.omega s.P.X s.R s.J b s.C s.E c T g ∧
    IU4101.Founded M.omega A₀ ∧ IU4101.OnCode M.omega s.R T g A₀ L O ∧
    Wired s p W ∧ Ranks W P.H.a P.X R ∧ (actual_pin s P R).Valid ∧
    ReductionIn s P (g:=g) d R

theorem descend_code (ba : IU4102.le b s.P.a) (cb : M.mem c b) (pc : ¬ IU4102.void c)
    (chart : FixedTarget s c T)
    (red : IU4101.Reduction M.omega s.P.X s.R s.J b s.C s.E c T g) :
    Descent s b c := by
  obtain ⟨A₀,L,O,ma,ml,mo,wf,on⟩ := red.2.1
  obtain ⟨p,P,W,R,w,ranks,valid⟩ := wired_presentation s ba cb pc chart ma ml mo wf
  obtain ⟨d,inside⟩ := reduction_inside s P valid chart red wf on
  exact ⟨T,g,A₀,L,O,p,P,W,R,d,chart,red,wf,on,w,ranks,valid,inside⟩

theorem injection_descent (ad : IU4102.AD M.omega) {C E Q : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q)
    (ba : IU4102.le b s.P.a) (cb : M.mem c b)
    (rev : IU4102.emb (IU4102.row Q b) (IU4102.row Q c)) :
    ¬ IU4102.void c ∧ Descent s b c := by
  obtain ⟨pc,T,g,_,_,_,_,_,_,chart,red,_⟩ := reverse_injection s ad lad tw ba cb rev
  exact ⟨pc,descend_code s ba cb pc chart red⟩

end IU4101Chart
