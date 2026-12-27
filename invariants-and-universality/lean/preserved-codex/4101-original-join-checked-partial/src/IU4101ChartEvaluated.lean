import IU4101ChartActualRun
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

def Realization (d : (inner p).obj) :=
  IU4102.graph d (IU4102.el P.X) (IU4102.row P.H.C P.c₀) ∧
    IU4101.Borel (inner p).omega P.B P.U d ∧
    IU4101.OnCode (inner p).omega P.B P.U d P.edges P.labels P.outputs ∧
    (∀ x y, IU4102.val d x y ↔ (inner p).mem x P.X ∧
      IU4101.Run (inner p).omega P.B P.H.C P.c₀ P.U P.edges P.labels P.outputs x y) ∧
    (∀ x y, IU4102.val d x y → IU4102.val g ((inclusion p).i x) ((inclusion p).i y)) ∧
    ∀ x y u v, IU4102.val d x u → IU4102.val d y v →
      (IU4102.meet s.J b ((inclusion p).i x) ((inclusion p).i y) ↔
        IU4102.rel P.H.E P.c₀ u v)

theorem evaluated (chart : FixedTarget s c T)
    (red : IU4101.Reduction M.omega s.P.X s.R s.J b s.C s.E c T g)
    (wf : IU4101.Founded M.omega A₀) (on : IU4101.OnCode M.omega s.R T g A₀ L O) :
    ∃ d, Realization s P (g:=g) d := by
  have runs := old_run s P wf on chart red.1
  obtain ⟨d,gd,rd⟩ := IU4101.graphOfRun (X:=P.X) (B:=P.B) (C:=P.H.C) (c:=P.c₀)
    (T:=P.U) (A:=P.edges) (L:=P.labels) (M:=P.outputs) (inner_zf p) (by
      intro x hx
      obtain ⟨y,_,h⟩ := runs x hx
      exact ⟨y,h⟩)
  have up (x y : (inner p).obj) (e : IU4102.val d x y) :
      IU4102.val g ((inclusion p).i x) ((inclusion p).i y) := by
    obtain ⟨hx,h⟩ := (rd _ _).mp e
    obtain ⟨z,hz,he⟩ := runs x hx
    exact ((he y).mp h).symm ▸ hz
  have code : IU4101.OnCode (inner p).omega P.B P.U d P.edges P.labels P.outputs :=
    fun _ _ e => ((rd _ _).mp e).2.2
  refine ⟨d,gd,⟨_,_,_,P.me,P.ml,P.mo,P.wf,code⟩,code,rd,up,?_⟩
  intro x y u v xu yv
  exact (red.2.2 _ _ _ _ (up _ _ xu) (up _ _ yv)).trans
    ((rows_exact s P).2 _ _ (IU4103.typed gd xu).2 (IU4103.typed gd yv).2)

theorem relative_reduction {b c : M.obj} (ba : IU4102.le b s.P.a)
    (cb : M.mem c b) (pc : ¬ IU4102.void c)
    (reverse : IU4101.ReverseCode (FixedTarget s) M.omega s.P.X s.R s.J s.C s.E b c) :
    ∃ (T g A₀ L O : M.obj) (p : Real M) (P : PresentationIn s p b c T A₀ L O) (d : (inner p).obj),
      FixedTarget s c T ∧ IU4101.Reduction M.omega s.P.X s.R s.J b s.C s.E c T g ∧
      IU4101.Founded M.omega A₀ ∧ IU4101.OnCode M.omega s.R T g A₀ L O ∧
      Realization s P (g:=g) d := by
  obtain ⟨Y,T,g,_,_,chart,red⟩ := reverse
  obtain ⟨A₀,L,O,ma,ml,mo,wf,on⟩ := red.2.1
  obtain ⟨p,⟨P⟩⟩ := presentation_in s ba cb pc chart ma ml mo wf
  obtain ⟨d,e⟩ := evaluated s P chart red wf on
  exact ⟨T,g,A₀,L,O,p,P,d,chart,red,wf,on,e⟩

end IU4101Chart
