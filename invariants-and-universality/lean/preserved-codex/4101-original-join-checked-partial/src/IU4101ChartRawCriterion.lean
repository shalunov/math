import IU4101ChartOriginalBorel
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



theorem original_range {D : M.obj} (core : IU4101.Core M.omega s.P.X s.R D) :
    ∃ g, IU4102.graph g (IU4102.el s.P.X) (IU4102.el D) ∧
      IU4101.Borel M.omega s.P.O s.P.O g ∧ IU4101.Borel M.omega s.R s.R g ∧
      ∀ b, IU4102.le b s.P.a → ∀ x y u v, IU4102.val g x u → IU4102.val g y v →
        (IU4102.meet s.J b x y ↔ IU4102.meet s.J b u v) := by
  obtain ⟨k,a⟩ := make_batch s core
  obtain ⟨g,b,e⟩ := all_cuts s k a
  exact ⟨_,g,original_borel s (fun _ _ h => (IU4103.typed g h).1) b,b,e⟩

theorem original_reduction {b c T g : M.obj} :
    IU4101.Reduction M.omega s.P.X s.P.O s.J b s.C s.E c T g ↔
      IU4101.Reduction M.omega s.P.X s.R s.J b s.C s.E c T g := by
  constructor
  · rintro ⟨gr,bo,eq⟩
    exact ⟨gr,IU4101BasisTransport.borel_source_retained
      (fun i x => (s.basis.single i x).1) bo,eq⟩
  · rintro ⟨gr,bo,eq⟩
    exact ⟨gr,substitute_tests (original_tests s) (fun _ _ h => (IU4103.typed gr h).1) bo,eq⟩

theorem raw_criterion (ad : IU4102.AD M.omega) {L C E Q b c : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q)
    (ba : IU4102.le b s.P.a) (cb : M.mem c b) :
    IU4102.emb (IU4102.row Q b) (IU4102.row Q c) ↔
      ¬ IU4102.void c ∧ ∃ T g, FixedTarget s c T ∧
        IU4101.Reduction M.omega s.P.X s.P.O s.J b s.C s.E c T g := by
  constructor
  · intro rev
    obtain ⟨pc,T,g,_,_,_,_,_,_,ch,red,_⟩ := reverse_injection s ad lad tw ba cb rev
    exact ⟨pc,T,g,ch,(original_reduction s).mpr red⟩
  · rintro ⟨pc,T,g,ch,red⟩
    exact (injection_iff s ad lad tw ba cb).mpr (descend_code s ba cb pc ch
      ((original_reduction s).mp red))

theorem original_geometry (ad : IU4102.AD M.omega) {L C E Q : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q) :
    ∃ R q, IU4103.PrefixGeometry Q s.P.a R ∧ IU4101.Attained Q R s.P.a ∧
      IU4101.Presentation M.omega s.P.X s.P.O s.J s.P.a Q R q := by
  obtain ⟨R,q,geo,att,pres⟩ := arbitrary_geometry s ad lad tw
  exact ⟨R,q,geo,att,{pres with basis := s.P.old}⟩

theorem original_recoding :
    PairRecoding M.omega s.P.a s.P.X s.R s.J s.B s.E ↔
      PairRecoding M.omega s.P.a s.P.X s.P.O s.J s.B s.E := by
  constructor
  · intro signed θ F hθ fs
    obtain ⟨r,t,rec',types⟩ := signed θ F hθ fs
    have b := original_borel s (fun _ _ h => (IU4103.typed rec'.raw h).1) rec'.borel
    exact ⟨r,t,{rec' with borel := b},types⟩
  · intro old θ F hθ fs
    obtain ⟨r,t,rec',types⟩ := old θ F hθ fs
    have bo := IU4101BasisTransport.borel_source_retained
      (S:=s.R) (fun i x => (s.basis.single i x).1) rec'.borel
    have b := IU4101BasisTransport.borel_target_signed
      (fun _ _ h => (IU4103.typed rec'.raw h).2) s.basis.signed_rows s.basis.rows bo
    exact ⟨r,t,{rec' with borel := b},types⟩

end IU4101Chart
