import IU4101ChartPresentation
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

theorem rows_exact :
    (∀ x, IU4102.row P.H.C P.c₀ x → IU4102.row s.C c ((inclusion p).i x)) ∧
    ∀ x y, IU4102.row P.H.C P.c₀ x → IU4102.row P.H.C P.c₀ y →
      (IU4102.rel s.E c ((inclusion p).i x) ((inclusion p).i y) ↔ IU4102.rel P.H.E P.c₀ x y) := by
  let J := inclusion p
  have tw : IU4102.tower (J.i (inner p).omega) (J.i P.H.a) (J.i P.H.L) s.C s.E s.Q := by
    rw [J.omega,P.H.height,P.H.steps]
    exact s.tower
  have lad : IU4102.ladder (J.i (inner p).omega) (J.i P.H.a) (J.i P.H.L) := by
    rw [J.omega,P.H.height,P.H.steps]
    exact s.trees.ladders
  have res := IU4101.towerAbsolute s.P.H (inner_zf p) J.initial P.H.tower tw lad
    (P.H.height.symm ▸ s.trees.height) (.inl (IU4103.subOfLe P.H.ord P.level _ P.below))
  rw [P.target] at res
  exact res

theorem old_observations (wf : IU4101.Founded M.omega A₀)
    (on : IU4101.OnCode M.omega s.R T g A₀ L O)
    {x v : (inner p).obj} (hx : (inner p).mem x P.X)
    (ev : IU4101.Eval (inner p).omega P.B P.edges P.labels x v)
    {z : M.obj} (e : IU4102.val g ((inclusion p).i x) z)
    (j : (inner p).obj) (hj : (inner p).mem j (inner p).omega) :
    IU4102.row T ((inclusion p).i j) z ↔ IU4101.Reads (inner p).omega P.outputs v j := by
  let J := inclusion p
  obtain ⟨w,h,read⟩ := on _ _ e
  have up := J.initial.evalUp P.me P.ml (P.basis x hx) ev
  have ma := J.initial.matrixUp P.me
  have ml := J.initial.matrixUp P.ml
  rw [J.omega,P.edgeEq,P.labelEq] at up
  rw [J.omega,P.edgeEq] at ma
  rw [J.omega,P.labelEq] at ml
  have eq := IU4101.evalAgreement s.P.H ma ml wf h up (fun _ _ => Iff.rfl)
  have hz : M.mem (J.i j) M.omega := J.omega ▸ (J.initial.mem _ _).mpr hj
  have r := read _ hz
  rw [eq,← P.outputEq,← J.omega] at r
  exact r.trans (J.initial.readsAbs P.mo _ _)

theorem old_run (wf : IU4101.Founded M.omega A₀)
    (on : IU4101.OnCode M.omega s.R T g A₀ L O)
    (chart : FixedTarget s c T)
    (gr : IU4102.graph g (IU4102.el s.P.X) (IU4102.row s.C c))
    (x : (inner p).obj) (hx : (inner p).mem x P.X) :
    ∃ y, IU4102.val g ((inclusion p).i x) ((inclusion p).i y) ∧
      ∀ z, IU4101.Run (inner p).omega P.B P.H.C P.c₀ P.U P.edges P.labels P.outputs x z ↔ z = y := by
  let J := inclusion p
  obtain ⟨z,hz⟩ := IU4103.total gr (P.input _ hx)
  obtain ⟨v,ev⟩ := IU4101.evalExists (inner_zf p) P.me P.wf P.B P.labels x
  obtain ⟨t,sub,reads⟩ := IU4101.readSet (inner_zf p) (inner p).omega P.outputs v
  have out : IU4101.Admits (J.i (inner p).omega) (J.i P.D) (J.i P.F) (IU4102.el (J.i t)) := by
    have dict := P.outside
    rw [← J.omega] at dict
    refine (dict _ (J.initial.subUp sub)).mpr ⟨z,(IU4103.typed gr hz).2,?_⟩
    intro k hk
    obtain ⟨j,hj,rfl⟩ := (J.initial.down _ _).mp hk
    exact (old_observations s P wf on hx ev hz j hj).trans
      ((reads j hj).symm.trans (J.initial.mem _ _).symm)
  have ind := IU4101.admitsDown (P:=IU4102.el t) J.initial P.md (fun i _ => J.initial.mem i t) out
  obtain ⟨y,hy,used⟩ := (P.dict t sub).mp ind
  obtain ⟨_,Y,_,car,basic,_⟩ := chart
  have eq : z = J.i y := by
    apply basic.2.2 _ _ ((car _).mpr (IU4103.typed gr hz).2) ((car _).mpr ((rows_exact s P).1 _ hy))
    intro k hk
    obtain ⟨j,hj,rfl⟩ := (J.initial.down (inner p).omega _).mp (J.omega.symm ▸ hk)
    exact (old_observations s P wf on hx ev hz _ hj).trans
      ((reads j hj).symm.trans ((used j hj).symm.trans (P.read y hy j hj).symm))
  refine ⟨y,eq ▸ hz,fun u => ⟨?_,?_⟩⟩
  · rintro ⟨hu,w,ew,test⟩
    have same := IU4101.evalAgreement (inner_zf p) P.me P.ml P.wf ew ev (fun _ _ => Iff.rfl)
    subst w
    exact P.dst.2.2 _ _ ((P.carrier _).mpr hu) ((P.carrier _).mpr hy)
      (fun j hj => (test j hj).trans ((reads j hj).symm.trans (used j hj).symm))
  · rintro rfl
    exact ⟨hy,v,ev,fun j hj => (used j hj).trans (reads _ hj)⟩

end IU4101Chart
