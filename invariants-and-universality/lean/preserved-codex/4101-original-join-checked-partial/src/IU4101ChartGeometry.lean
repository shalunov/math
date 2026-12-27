import IU4101ChartAllCuts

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



theorem setting_exists (H : IU4102.ZF M.obj) (hw : IU4102.omega M.omega)
    (ad : IU4102.AD M.omega) {α : M.obj} (ha : IU4102.ord α)
    (pos : ¬ IU4102.void α) (cnt : IU4102.emb (IU4102.el α) (IU4102.el M.omega)) :
    ∃ s : Setting M, s.P.a = α := by
  obtain ⟨L,C,E,Q,W,T,A₀,G₀,K,Z,X,B,F,J,Y,q,O,z,lad,tw,_,zz,tr,diag⟩ :=
    fixedDiagramExists H hw ad ha cnt
  obtain ⟨P,signed,R,G,c,pa,px,basis,chart,dense⟩ :=
    chart_of_physical_carrier M H hw ad ha pos cnt diag.raw
  subst α
  subst X
  have newDiag : FixedDiagram M.omega P.a L C E Q W T A₀ G₀ K Z P.X B F J Y q P.O :=
    {diag with basis := P.old}
  obtain ⟨x,hx,u⟩ := H.2.1 _ pos
  have v : IU4102.void x := fun y yx => u y yx (ha.1 _ hx _ yx)
  have za : M.mem z P.a := (IU4103.emptyEq H v zz) ▸ hx
  have trees : AddressTrees M.omega P.a L W := ⟨hw,ha,lad,diag.spaced,diag.words⟩
  exact ⟨⟨P,L,W,T,B,C,E,Q,J,z,R,signed,G,c,⟨A₀,G₀,K,Z,F,Y,q,newDiag⟩,
    tw,trees,za,zz,tr,basis,chart,dense⟩,rfl⟩

theorem geometry (ad : IU4102.AD M.omega) :
    ∃ p S, IU4101.Presentation M.omega s.P.X s.R s.J s.P.a s.Q S p ∧
      IU4103.PrefixGeometry s.Q s.P.a S ∧ IU4101.Attained s.Q S s.P.a := by
  obtain ⟨A₀,G₀,K,Z,F,Y,p,diag⟩ := s.diagram
  have count : IU4102.emb (IU4102.el s.P.a) (IU4102.el M.omega) := ⟨s.P.I,s.P.index,s.P.one⟩
  have pos : ¬ IU4102.void s.P.a := fun empty => empty _ s.za
  obtain ⟨j,hj,v⟩ := s.P.hw.1.1
  have zw : M.mem s.z M.omega := (IU4103.emptyEq s.P.H v s.zero) ▸ hj
  obtain ⟨_,p',S,_,_,pres,geom,att⟩ :=
    diag.allHeightGeometry s.P.H s.P.hw ad s.trees.height pos count s.trees.ladders s.tower
      zw s.zero s.allocation
  exact ⟨p',S,{pres with basis := s.basis.basic},geom,att⟩

end IU4101Chart
