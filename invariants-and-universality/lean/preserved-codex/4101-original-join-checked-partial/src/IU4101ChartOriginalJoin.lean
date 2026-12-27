import IU4101ChartProjection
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



theorem ladder_invariance (ad : IU4102.AD M.omega) {L C E Q L' C' E' Q' : M.obj}
    (l : IU4102.ladder M.omega s.P.a L) (t : IU4102.tower M.omega s.P.a L C E Q)
    (l' : IU4102.ladder M.omega s.P.a L') (t' : IU4102.tower M.omega s.P.a L' C' E' Q') :
    IU4101.Both M.omega s.P.X s.P.O s.J s.P.a Q ↔
    IU4101.Both M.omega s.P.X s.P.O s.J s.P.a Q' :=
  (projection_test s ad l t).trans (projection_test s ad l' t').symm

theorem original_join {V : Type u} [Membership V V]
    (H : IU4102.ZF V) {w α : V} (hw : IU4102.omega w) (ad : IU4102.AD w)
    (oa : IU4102.ord α) (pos : ¬ IU4102.void α) (cnt : IU4102.emb (IU4102.el α) (IU4102.el w)) :
    ∃ s : Setting (IU4101ModelInlet.ofZF H hw), s.P.a = α ∧
      (∀ D, IU4101.Core w s.P.X s.R D → ∃ g,
        IU4102.graph g (IU4102.el s.P.X) (IU4102.el D) ∧
        IU4101.Borel w s.P.O s.P.O g ∧ IU4101.Borel w s.R s.R g ∧
          ∀ b, IU4102.le b α → ∀ x y u v, IU4102.val g x u → IU4102.val g y v →
            (IU4102.meet s.J b x y ↔ IU4102.meet s.J b u v)) ∧
      (PairRecoding w α s.P.X s.R s.J s.B s.E ↔ ¬ MissedFamily s) ∧
      (∀ L C E Q : V, IU4102.ladder w α L → IU4102.tower w α L C E Q →
        (∃ R q, IU4103.PrefixGeometry Q α R ∧ IU4101.Attained Q R α ∧
          IU4101.Presentation w s.P.X s.P.O s.J α Q R q) ∧
        (∀ b c, IU4102.le b α → c ∈ b →
          (IU4102.emb (IU4102.row Q b) (IU4102.row Q c) ↔ Descent s b c)) ∧
        (IU4101.Both w s.P.X s.P.O s.J α Q ↔
          PairRecoding w α s.P.X s.R s.J s.B s.E ∧
          ∀ b t, ¬ IU4102.void b → IU4102.le b α → IU4101.Threshold α b t →
            SeparatingCut s b t)) ∧
      ((∀ L C E Q : V, IU4102.ladder w α L → IU4102.tower w α L C E Q →
          IU4101.Both w s.P.X s.P.O s.J α Q) ∨ MissedFamily s ∨ AdjacentCode s) := by
  let K := IU4101ModelInlet.ofZF H hw
  obtain ⟨s,e⟩ := setting_exists (M:=K) H hw ad oa pos cnt
  refine ⟨s,e,?_⟩
  rw [← e]
  exact ⟨fun _ core => original_range s core,
    (original_recoding s).trans ((simultaneous_pair s).trans (family_exact s ad)),
    fun _ _ _ _ lad tw => ⟨original_geometry s ad lad tw,fun _ _ ba cb => injection_iff s ad lad tw ba cb,
      projection_test s ad lad tw⟩,obstruction s ad⟩

end IU4101Chart
