import IU4101ChartTargetRow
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



def SeparatingCut (b t : M.obj) :=
  ∃ j d, IU4102.le t j ∧ IU4102.le j s.P.a ∧ IU4102.tail j s.P.a d ∧ M.mem d b ∧
    (j = t ∨ Descent s j t) ∧ ¬ Descent s b d

theorem separating_cut (ad : IU4102.AD M.omega) {L C E Q b t : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q)
    (ba : IU4102.le b s.P.a) :
    Escapes s Q b t ↔ SeparatingCut s b t := by
  constructor
  · rintro ⟨j,d,tj,ja,td,db,inc,no⟩
    refine ⟨j,d,tj,ja,td,db,?_,fun h => no ((injection_iff s ad lad tw ba db).mpr h)⟩
    rcases tj with lt|eq
    · exact .inr ((injection_iff s ad lad tw ja lt).mp inc)
    · exact .inl eq.symm
  · rintro ⟨j,d,tj,ja,td,db,inc,no⟩
    refine ⟨j,d,tj,ja,td,db,?_,fun h => no ((injection_iff s ad lad tw ba db).mp h)⟩
    rcases tj with lt|eq
    · exact (injection_iff s ad lad tw ja lt).mpr
        (inc.resolve_left (fun q => IU4101.irref s.P.H t (q ▸ lt)))
    · subst t
      exact IU4101.incl s.P.H (IU4101.rowSet tw.2.2.1 ja) (fun _ h => h)

theorem simultaneous_pair :
    PairRecoding M.omega s.P.a s.P.X s.P.O s.J s.B s.E ↔
      IU4101.Simultaneous M.omega s.P.X s.P.O s.J s.P.a := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  exact diag.pairCriterion s.P.H s.P.hw s.trees.height s.trees.ladders s.tower

theorem projection_test (ad : IU4102.AD M.omega) {L C E Q : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q) :
    IU4101.Both M.omega s.P.X s.P.O s.J s.P.a Q ↔
      PairRecoding M.omega s.P.a s.P.X s.R s.J s.B s.E ∧
      ∀ b t, ¬ IU4102.void b → IU4102.le b s.P.a → IU4101.Threshold s.P.a b t →
        SeparatingCut s b t := by
  rw [original_recoding s,simultaneous_pair s]
  constructor
  · rintro ⟨tests,sim⟩
    refine ⟨sim,fun b t pb ba cut => (separating_cut s ad lad tw ba).mp ?_⟩
    apply detect_escape s ad lad tw ba cut sim
    intro Z hZ all
    exact ((tests _ pb ba).2 _ cut Z).mp all
      (IU4101.incl s.P.H (IU4101.rowSet tw.2.2.1 cut.1) (fun x h => (hZ x).mpr h))
  · rintro ⟨sim,esc⟩
    refine ⟨?_,sim⟩
    intro b pb ba
    have ha := s.trees.height
    refine ⟨IU4101.thresholdExists s.P.H ha (IU4101.leOrd ha ba) pb,?_⟩
    intro t cut Z
    obtain ⟨P,q,geom,att,pres⟩ := original_geometry s ad lad tw
    refine ⟨?_,IU4101.forcedFiber s.P.H s.P.hw tw lad ha geom att pres sim cut⟩
    intro all inc
    have sep' := (separating_cut s ad lad tw ba).mpr (esc b t pb ba cut)
    obtain ⟨f,g,_,avoid⟩ := projected_witness s ad lad tw sep' inc
    obtain ⟨z,A,_,fibre,copy⟩ := all f g
    exact avoid z A fibre copy

end IU4101Chart
