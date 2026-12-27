import IU4101ChartEndpoint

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



theorem all_cuts (act : Actual s h D₀) :
    IU4102.graph (route s h) (IU4102.el s.P.X) (IU4102.el D₀) ∧
      IU4101.Borel M.omega s.R s.R (route s h) ∧
      ∀ b, IU4102.le b s.P.a → ∀ d t u v, IU4102.val (route s h) d u → IU4102.val (route s h) t v →
        (IU4102.meet s.J b d t ↔ IU4102.meet s.J b u v) := by
  obtain ⟨gr,bo,inspect⟩ := chart_inspect s h act
  refine ⟨gr,bo,?_⟩
  intro b ba d t u v du tv
  have test := inspect d t u v du tv b ba
  have ok := no_loss s h act (agreement s h act)
    (IU4103.typed gr du).1 (IU4103.typed gr tv).1 ba
  exact ⟨fun src => Classical.byContradiction fun dst => ok (.inl (test.1 src dst)),
    fun dst => Classical.byContradiction fun src => ok (.inr (test.2 src dst))⟩

theorem range_into (core : IU4101.Core M.omega s.P.X s.R D₀) {b : M.obj}
    (ba : IU4102.le b s.P.a) : IU4101.RangeInto M.omega s.P.X s.R s.J b D₀ := by
  obtain ⟨batch,act⟩ := make_batch s core
  obtain ⟨gr,bo,cuts⟩ := all_cuts s batch act
  exact ⟨_,gr,bo,cuts b ba⟩

theorem local_lifts (ad : IU4102.AD M.omega) :
    IU4101.LocalLifts (targetCharts s) M.omega s.P.X s.R s.J s.P.a s.C := by
  intro b c ba cb _
  have ca := IU4103.subOfLe s.trees.height ba c cb
  obtain ⟨Y,T,f,yr,bb,dst⟩ := IU4101ProductRows.all_target_charts s.P.H s.trees.height
    s.tower s.trees.ladders s.trees.spaced.omegaSlots c ca
  exact ⟨Y,T,yr,bb,⟨Y,f,yr,bb,dst⟩,
    fun _ full => selects_of_charts ad s.basis.basic s.chart s.dense dst yr full,
    fun _ core => range_into s core ba⟩

theorem reverse_code (ad : IU4102.AD M.omega)
    {b c q : M.obj} (ba : IU4102.le b s.P.a) (cb : M.mem c b) (pc : ¬ IU4102.void c)
    (raw : IU4101.Represents s.P.X s.J b s.Q q)
    (rev : IU4102.emb (IU4102.row s.Q b) (IU4102.row s.Q c)) :
    IU4101.ReverseCode (targetCharts s) M.omega s.P.X s.R s.J s.C s.E b c := by
  obtain ⟨Y,T,car,bb,chart,sel,range⟩ := local_lifts s ad b c ba cb pc
  obtain ⟨g,red⟩ := IU4101.reverseToBorel s.P.H s.tower s.trees.ladders s.trees.height
    (.inl (IU4103.subOfLe s.trees.height ba _ cb)) pc raw sel range rev
  exact ⟨Y,T,g,car,bb,chart,red⟩

end IU4101Chart
