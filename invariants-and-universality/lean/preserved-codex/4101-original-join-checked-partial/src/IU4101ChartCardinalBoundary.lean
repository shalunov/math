import IU4101ChartOriginalFamily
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



def AdjacentCode :=
  ∃ b c, ¬ IU4102.void c ∧ IU4102.succ c b ∧ IU4102.le b s.P.a ∧ JumpReduction s b c

theorem obstruction (ad : IU4102.AD M.omega) :
    (∀ L C E Q, IU4102.ladder M.omega s.P.a L → IU4102.tower M.omega s.P.a L C E Q →
      IU4101.Both M.omega s.P.X s.P.O s.J s.P.a Q) ∨
    MissedFamily s ∨ AdjacentCode s := by
  by_cases fail : MissedFamily s
  · exact .inr (.inl fail)
  by_cases fail' : AdjacentCode s
  · exact .inr (.inr fail')
  left
  intro L C E Q lad tw
  refine (exact_boundary s ad lad tw).mpr ⟨fail,?_⟩
  rintro ⟨_,_,_,c,u,_,_,_,_,_,_,_,pc,cu,_,ua,_,h,_⟩
  exact fail' ⟨u,c,pc,cu,ua,h⟩

theorem strictness_boundary (ad : IU4102.AD M.omega) {L C E Q : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q) :
    (∀ b c, IU4102.le b s.P.a → M.mem c b → ¬ IU4102.emb (IU4102.row Q b) (IU4102.row Q c))
      ↔ ¬ AdjacentCode s := by
  constructor
  · rintro strict ⟨b,c,_,cu,ba,T,g,A₀,L₀,O,p,P,W,R,d,_,_,_,data⟩
    have cb := IU4103.succMem cu
    exact strict b c ba cb ((injection_iff s ad lad tw ba cb).mpr ⟨T,g,A₀,L₀,O,p,P,W,R,d,data⟩)
  · intro no b c ba cb rev
    obtain ⟨u,cu,_,ua,small,h⟩ := adjacent s ad lad tw ba cb rev
    have pc := (injection_descent s ad lad tw ua (IU4103.succMem cu) small).1
    exact no ⟨u,c,pc,cu,ua,h⟩

theorem cardinal_boundary {V : Type u} [Membership V V]
    (H : IU4102.ZF V) {w α : V} (hw : IU4102.omega w) (ad : IU4102.AD w)
    (oa : IU4102.ord α) (pos : ¬ IU4102.void α) (cnt : IU4102.emb (IU4102.el α) (IU4102.el w)) :
    ∃ s : Setting (IU4101ModelInlet.ofZF H hw), s.P.a = α ∧
      (∀ X, IU4101.Core w s.P.X s.R X → ∃ g,
        IU4102.graph g (IU4102.el s.P.X) (IU4102.el X) ∧ IU4101.Borel w s.R s.R g ∧
          ∀ b, IU4102.le b α → ∀ x y u v, IU4102.val g x u → IU4102.val g y v →
            (IU4102.meet s.J b x y ↔ IU4102.meet s.J b u v)) ∧
      (∀ L C E Q : V, IU4102.ladder w α L → IU4102.tower w α L C E Q →
        ((∀ b c, IU4102.le b α → c ∈ b → ¬ IU4102.emb (IU4102.row Q b) (IU4102.row Q c))
          ↔ ¬ AdjacentCode s) ∧
        (IU4101.Both w s.P.X s.P.O s.J α Q ↔ ¬ MissedFamily s ∧ ¬ DirectFailure s Q)) ∧
      ((∀ L C E Q : V, IU4102.ladder w α L → IU4102.tower w α L C E Q →
          IU4101.Both w s.P.X s.P.O s.J α Q) ∨ MissedFamily s ∨ AdjacentCode s) := by
  let K := IU4101ModelInlet.ofZF H hw
  obtain ⟨s,e⟩ := setting_exists (M:=K) H hw ad oa pos cnt
  refine ⟨s,e,?_⟩
  rw [← e]
  refine ⟨?_,fun _ _ _ _ lad tw =>
    ⟨strictness_boundary s ad lad tw,exact_boundary s ad lad tw⟩,obstruction s ad⟩
  intro X core
  obtain ⟨h,act⟩ := make_batch s core
  exact ⟨_,all_cuts s h act⟩

end IU4101Chart
