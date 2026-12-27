import IU4101ChartRawCriterion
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



def Escapes (Q b t : M.obj) :=
  ∃ j d, IU4102.le t j ∧ IU4102.le j s.P.a ∧ IU4102.tail j s.P.a d ∧ M.mem d b ∧
    IU4102.emb (IU4102.row Q j) (IU4102.row Q t) ∧ ¬ IU4102.emb (IU4102.row Q b) (IU4102.row Q d)

theorem projected_witness (ad : IU4102.AD M.omega) {L C E Q b t Z : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q)
    (escape : Escapes s Q b t) (inc : IU4102.emb (IU4102.row Q t) (IU4102.el Z)) :
    ∃ f, IU4102.graph f (IU4102.row Q s.P.a) (IU4102.el Z) ∧
      (∀ z, ∃ A, ∀ x, M.mem x A ↔ IU4102.row Q s.P.a x ∧ IU4102.val f x z) ∧
      (∀ z A, (∀ x, M.mem x A ↔ IU4102.row Q s.P.a x ∧ IU4102.val f x z) →
        ¬ IU4102.emb (IU4102.row Q b) (IU4102.el A)) := by
  obtain ⟨j,d,_,ja,td,_,small,fail⟩ := escape
  obtain ⟨R,q,geom,att,_⟩ := original_geometry s ad lad tw
  obtain ⟨f,g,sets,upper⟩ := IU4101.avoidingMap s.P.H s.P.hw tw s.trees.height ja geom
    (IU4101.inhabitedTop s.P.H s.trees.height att) td (IU4103.compose s.P.H small inc)
  exact ⟨f,g,sets,fun z A h copy => fail (IU4103.compose s.P.H copy (upper z A h))⟩

theorem detect_escape (ad : IU4102.AD M.omega) {L C E Q b t : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q)
    (ba : IU4102.le b s.P.a) (cut : IU4101.Threshold s.P.a b t)
    (sim : IU4101.Simultaneous M.omega s.P.X s.P.O s.J s.P.a)
    (atRow : ∀ Z, (∀ x, M.mem x Z ↔ IU4102.row Q t x) → ¬ IU4101.Every Q s.P.a b Z) :
    Escapes s Q b t := by
  obtain ⟨Z,hZ⟩ := IU4101.rowSet tw.2.2.1 cut.1
  obtain ⟨f,fail⟩ := Classical.not_forall.mp (atRow Z hZ)
  have g : IU4102.graph f (IU4102.row Q s.P.a) (IU4102.el Z) :=
    Classical.byContradiction (fun no => fail (fun h => (no h).elim))
  have dom := IU4103.graphDomain s.P.H g
  obtain ⟨P,q,geom,att,pres⟩ := original_geometry s ad lad tw
  obtain ⟨j,ja,can⟩ := IU4101.canonToCut s.P.H s.P.hw geom pres sim g dom
  have ha := s.trees.height
  obtain ⟨d,td⟩ := IU4103.tailExists s.P.H j ha
  obtain ⟨A,hA,dm⟩ := IU4101.lowerTail s.P.H geom ja att td
  have no : ¬ IU4102.emb (IU4102.row Q b) (IU4102.row Q d) := by
    intro e
    exact fail (fun _ => IU4101.cutInFiber s.P.H dom g can hA (IU4103.compose s.P.H e dm))
  have occ := IU4101.inhabitedCodes s.P.H s.P.hw tw ha geom att
  obtain ⟨z,_,vz⟩ := s.P.hw.1.1
  have da := IU4103.tailAntitone s.P.H (fun i h => (vz i h).elim) td (IU4101.baseTail s.P.H vz s.P.a ha)
  have db : M.mem d b := (IU4103.compareOrd s.P.H (IU4101.leOrd ha ba) td.1).resolve_left
    (fun bd => no (IU4101.rowMono s.P.H tw lad ha s.P.hw occ bd da))
  have tj := (IU4103.compareOrd s.P.H (IU4101.leOrd ha cut.1) (IU4101.leOrd ha ja)).resolve_right
    (fun jt => no (IU4101.rowMono s.P.H tw lad ha s.P.hw occ (cut.2.2 j jt d td) da))
  have inc := IU4101.cutInTarget s.P.H geom ha ja dom g can (IU4101.lowerCut s.P.H s.P.hw ha ja att)
  have eq : IU4102.el Z = IU4102.row Q t := funext (fun x => propext (hZ x))
  rw [eq] at inc
  exact ⟨j,d,tj,ja,td,db,inc,no⟩

end IU4101Chart
