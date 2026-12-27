import IU4101ChartEvaluated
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



def Drop (b c : M.obj) :=
  ∃ (T g A₀ L O : M.obj) (p : Real M) (P : PresentationIn s p b c T A₀ L O) (d : (inner p).obj),
    FixedTarget s c T ∧ IU4101.Reduction M.omega s.P.X s.R s.J b s.C s.E c T g ∧
    IU4101.Founded M.omega A₀ ∧ IU4101.OnCode M.omega s.R T g A₀ L O ∧ Realization s P (g:=g) d

def UnresolvedPair :=
  ∃ θ F, IU4102.ord θ ∧ IU4101.MapList s.P.X s.J s.P.a θ F ∧
    ¬ ∃ r t, RecodedClasses M.omega s.P.a s.P.X s.R s.J r t ∧
      ∀ i f, IU4102.val F i f → UniformTypes s.P.a s.P.X s.J s.B s.E t f

theorem pair_criterion :
    ¬ UnresolvedPair s ↔ IU4101.Simultaneous M.omega s.P.X s.R s.J s.P.a := by
  obtain ⟨A₀,G,K,Z,F,Y,p,d⟩ := s.diagram
  have fixed : FixedDiagram M.omega s.P.a s.L s.C s.E s.Q s.W s.T A₀ G K Z s.P.X s.B F s.J Y p s.R :=
    {d with basis := s.basis.basic}
  rw [← fixed.pairCriterion s.P.H s.P.hw s.trees.height s.trees.ladders s.tower]
  exact ⟨fun no θ f hθ list => Classical.byContradiction (fun fail => no ⟨θ,f,hθ,list,fail⟩),
    fun h ⟨θ,f,hθ,list,fail⟩ => fail (h θ f hθ list)⟩

theorem reverse_injection (ad : IU4102.AD M.omega)
    {L C E Q b c : M.obj} (lad : IU4102.ladder M.omega s.P.a L)
    (tw : IU4102.tower M.omega s.P.a L C E Q)
    (ba : IU4102.le b s.P.a) (cb : M.mem c b)
    (rev : IU4102.emb (IU4102.row Q b) (IU4102.row Q c)) :
    ¬ IU4102.void c ∧ Drop s b c := by
  obtain ⟨p,S,rep,geom,att⟩ := geometry s ad
  have cnt : IU4102.emb (IU4102.el s.P.a) (IU4102.el M.omega) := ⟨s.P.I,s.P.index,s.P.one⟩
  have cross := actualCrossLadderRows s.P.H s.P.hw s.trees.height s.trees.ladders lad s.tower tw cnt
  have back := IU4103.compose s.P.H (cross b ba).1 (IU4103.compose s.P.H rev
    (cross c (.inl (IU4103.subOfLe s.trees.height ba _ cb))).2)
  obtain ⟨pc,code⟩ := IU4101.positiveObstruction s.P.H s.P.hw s.tower s.trees.ladders
    s.trees.height geom att rep (fixed_lifts s ad) ba cb back
  exact ⟨pc,relative_reduction s ba cb pc code⟩

theorem arbitrary_geometry (ad : IU4102.AD M.omega)
    {L C E Q : M.obj} (lad : IU4102.ladder M.omega s.P.a L)
    (tw : IU4102.tower M.omega s.P.a L C E Q) :
    ∃ R q, IU4103.PrefixGeometry Q s.P.a R ∧ IU4101.Attained Q R s.P.a ∧
      IU4101.Presentation M.omega s.P.X s.R s.J s.P.a Q R q := by
  obtain ⟨p,S,rep,geom,att⟩ := geometry s ad
  exact transportPrefixGeometry s.P.H s.P.hw s.trees.height s.trees.ladders lad
    s.tower tw ⟨s.P.I,s.P.index,s.P.one⟩ geom att rep

end IU4101Chart
