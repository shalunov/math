import IU4101ChartCutsAbsolute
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

def actual_pin (R : (inner p).obj) :
    IU4101.Pin M.omega s.P.a s.L s.P.X s.R s.J b s.C s.E c T A₀ L O :=
  ⟨(inner p).obj,membership (inner p),(inclusion p).i,(inner p).omega,P.H.a,P.H.L,
    P.X,P.B,R,P.b₀,P.H.C,P.H.E,P.H.Q,P.c₀,P.U,P.Y,P.edges,P.labels,P.outputs,P.D,P.F⟩

theorem actual_pin_valid {W : WiringData (inner p)} (w : Wired s p W) {R : (inner p).obj}
    (ranks : Ranks W P.H.a P.X R) : (actual_pin s P R).Valid :=
  ⟨inner_zf p,inner_choice p,(inclusion p).initial,innerOmega p,P.H.ord,P.H.count,
    P.H.ladder,P.H.tower,P.below,P.level,P.positive,P.H.height,P.H.steps,(inclusion p).omega,
    P.source,P.target,P.edgeEq,P.labelEq,P.outputEq,P.input,P.basis,P.read,
    cuts_abs s w P.H.height P.H.ord ranks P.input P.level,P.me,P.ml,P.mo,P.md,P.mf,
    P.dict,P.outside,P.carrier,P.dst⟩

theorem wired_presentation (ba : IU4102.le b s.P.a) (cb : M.mem c b)
    (pc : ¬ IU4102.void c) (chart : FixedTarget s c T)
    (ma : IU4101.Matrix M.omega A₀) (ml : IU4101.Matrix M.omega L)
    (mo : IU4101.Matrix M.omega O) (wf : IU4101.Founded M.omega A₀) :
    ∃ (p : Real M) (P : PresentationIn s p b c T A₀ L O)
      (W : WiringData (inner p)) (R : (inner p).obj),
      Wired s p W ∧ Ranks W P.H.a P.X R ∧ (actual_pin s P R).Valid := by
  obtain ⟨q,tracks⟩ := write_tracks s
  obtain ⟨q',bits⟩ := write_source s
  obtain ⟨q'',wire⟩ := write_wiring s
  obtain ⟨u,lo₀,hi₀⟩ := double q q'
  obtain ⟨m,lo₁,hi₁⟩ := double u q''
  obtain ⟨p,⟨n,en⟩,a,l,o,ma',ml',mo',ea,el,eo,wf'⟩ := capture m ma ml mo wf
  obtain ⟨v,ev⟩ := read_track p en _ lo₁
  obtain ⟨r'',er''⟩ := read_track p en _ hi₁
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
  let P' : PresentationIn s p b ((inclusion p).i v₀) T A₀ L O :=
    ⟨H,u₀,v₀,X,B,Y,U,D,F,a,l,o,eu,rfl,below,level,positive,raw,basic,input,basis,
      carrier,dst,md,mf,dict,outside,read,ma',ml',mo',ea,el,eo,wf'⟩
  let W : WiringData (inner p) := ⟨E,G,r'',H.L⟩
  have w : Wired s p W := ⟨names,er''.symm ▸ wire,H.steps⟩
  obtain ⟨R,ranks⟩ := ranks_exist W H.a X
  exact ⟨p,P',W,R,w,ranks,actual_pin_valid s P' w ranks⟩

end IU4101Chart
