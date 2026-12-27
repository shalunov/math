import IU4101ChartPullBasis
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



structure PresentationIn (p : Real M) (b c T A₀ L O : M.obj) where
  H : RelativeTower s p
  b₀ : (inner p).obj
  c₀ : (inner p).obj
  X : (inner p).obj
  B : (inner p).obj
  Y : (inner p).obj
  U : (inner p).obj
  D : (inner p).obj
  F : (inner p).obj
  edges : (inner p).obj
  labels : (inner p).obj
  outputs : (inner p).obj
  source : (inclusion p).i b₀ = b
  target : (inclusion p).i c₀ = c
  below : (inner p).mem c₀ b₀
  level : IU4102.le b₀ H.a
  positive : ¬ IU4102.void c₀
  raw : ∀ x, (inner p).mem x X ↔ RawAddressData (inner p).omega H.a x
  basic : IU4101.Basic (inner p).omega X B
  input : ∀ x, (inner p).mem x X → M.mem ((inclusion p).i x) s.P.X
  basis : ∀ x, (inner p).mem x X → ∀ j, (inner p).mem j (inner p).omega →
    (IU4102.row s.R ((inclusion p).i j) ((inclusion p).i x) ↔ IU4102.row B j x)
  carrier : ∀ x, (inner p).mem x Y ↔ IU4102.row H.C c₀ x
  dst : IU4101.Basic (inner p).omega Y U
  md : IU4101.Matrix (inner p).omega D
  mf : IU4101.Matrix (inner p).omega F
  dict : IU4101.Dictionary (inner p).omega D F H.C c₀ U
  outside : IU4101.Dictionary M.omega ((inclusion p).i D) ((inclusion p).i F) s.C c T
  read : ∀ x, IU4102.row H.C c₀ x → ∀ j, (inner p).mem j (inner p).omega →
    (IU4102.row T ((inclusion p).i j) ((inclusion p).i x) ↔ IU4102.row U j x)
  me : IU4101.Matrix (inner p).omega edges
  ml : IU4101.Matrix (inner p).omega labels
  mo : IU4101.Matrix (inner p).omega outputs
  edgeEq : (inclusion p).i edges = A₀
  labelEq : (inclusion p).i labels = L
  outputEq : (inclusion p).i outputs = O
  wf : IU4101.Founded (inner p).omega edges

theorem presentation_in {b c T A₀ L O : M.obj} (ba : IU4102.le b s.P.a) (cb : M.mem c b)
    (pc : ¬ IU4102.void c) (chart : FixedTarget s c T)
    (ma : IU4101.Matrix M.omega A₀) (ml : IU4101.Matrix M.omega L)
    (mo : IU4101.Matrix M.omega O) (wf : IU4101.Founded M.omega A₀) :
    ∃ p, Nonempty (PresentationIn s p b c T A₀ L O) := by
  obtain ⟨q,tracks⟩ := write_tracks s
  obtain ⟨q',bits⟩ := write_source s
  obtain ⟨u,lo₀,hi₀⟩ := double q q'
  obtain ⟨p,⟨v,ev⟩,a,l,o,ma',ml',mo',ea,el,eo,wf'⟩ := capture u ma ml mo wf
  obtain ⟨r,er⟩ := read_track p ev _ lo₀
  obtain ⟨r',er'⟩ := read_track p ev _ hi₀
  obtain ⟨H⟩ := relative_tower s p tracks er
  obtain ⟨E,code⟩ := order_code s p tracks er
  obtain ⟨α,G,hα,names⟩ := rank_names s p code
  have e := (inclusion p).initial.one _ _ (hα.trans H.height.symm)
  subst α
  obtain ⟨X,B,raw,basic,input,basis⟩ := pull_basis s p bits er' H.height names
  obtain ⟨u₀,v₀,level,below,positive,eu,ev₀⟩ := pull_levels s H ba cb pc
  have ca := IU4103.subOfLe H.ord level _ below
  subst c
  obtain ⟨D,F,Y,U,md,mf,carrier,dst,dict,outside,read⟩ := fixed_dictionary s H ca chart
  exact ⟨p,⟨H,u₀,v₀,X,B,Y,U,D,F,a,l,o,eu,rfl,below,level,positive,raw,basic,input,basis,
    carrier,dst,md,mf,dict,outside,read,ma',ml',mo',ea,el,eo,wf'⟩⟩

end IU4101Chart
