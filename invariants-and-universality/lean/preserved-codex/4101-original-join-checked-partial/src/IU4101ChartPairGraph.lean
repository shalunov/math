import IU4101ChartPairAbsoluteness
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



theorem past_d {F a R : Γ → M.obj} (df : V A F) (da : V A a) (dr : V A R) :
    D A (fun t => IU4103.past (F t) (a t) (R t)) := by
  apply D.all
  let x := V.last A
  refine (x.mem dr.up).iff ((x.mem df.up).and ?_)
  refine (prefix_key_code da.up x).congr ?_
  intro t
  exact ⟨fun ⟨i,y,h,e⟩ => ⟨i,h,y,(pair_iff _ _ _).mpr e⟩,
    fun ⟨i,h,y,e⟩ => ⟨i,y,h,(pair_iff _ _ _).mp e⟩⟩

theorem trace_d (W : WiringData M) (α : M.obj) {x y F : Γ → M.obj}
    (dx : V A x) (dy : V A y) (df : V A F) : D A (fun t => TracePair W α (x t) (y t) (F t)) := by
  apply D.all
  apply ((V.last A).mem (V.const α)).imp
  apply D.ex
  let a := (V.last A).up
  let R := V.last A.up
  exact (past_d df.up.up a R).and
    ((df.up.up.rd a).eq (pair_step_d W R a dx.up.up dy.up.up))

def PairAgree (W : WiringData M) (α a x y : M.obj) :=
  ∃ F, TracePair W α x y F ∧ Twin (fun _ => True) (fun _ => True) (Link F a)

theorem pair_agree_d (W : WiringData M) (α : M.obj) {a x y : Γ → M.obj}
    (da : V A a) (dx : V A x) (dy : V A y) : D A (fun t => PairAgree W α (a t) (x t) (y t)) := by
  apply D.ex
  let F := V.last A
  have yes : D A.up.up (fun _ => True) := (D.no _).neg.congr (fun _ => iff_true_intro id)
  refine (trace_d W α dx.up dy.up F).and ?_
  exact twin_d (U:=fun _ _ => True) (W:=fun _ _ => True) yes yes F da.up

def compare_set (W : WiringData M) (α X a : M.obj) :=
  IU311Internal.cut M (box M X X) (fun z =>
    ∃ x y, M.mem x X ∧ M.mem y X ∧ z = M.ordered x y ∧ PairAgree W α a x y)

theorem compare_d (W : WiringData M) (α X : M.obj) {a z : Γ → M.obj}
    (da : V A a) (dz : V A z) :
    D A (fun t => ∃ x y, M.mem x X ∧ M.mem y X ∧ z t = M.ordered x y ∧ PairAgree W α (a t) x y) := by
  apply D.ex
  apply D.ex
  let x := (V.last A).up
  let y := V.last A.up
  exact (x.mem (V.const _)).and ((y.mem (V.const _)).and
    ((dz.up.up.eq (x.ord y)).and (pair_agree_d W α da.up.up x y)))

def Ranks (W : WiringData M) (α X R : M.obj) :=
  IU4102.fam R (IU4102.el α) ∧ ∀ a x y, M.mem a α →
    (IU4102.rel R a x y ↔ M.mem x X ∧ M.mem y X ∧ PairAgree W α a x y)

theorem ranks_exist (W : WiringData M) (α X : M.obj) : ∃ R, Ranks W α X R := by
  have d : V (base M) (compare_set W α X) :=
    IU311Internal.vCut (p:=fun a z =>
      ∃ x y, M.mem x X ∧ M.mem y X ∧ z = M.ordered x y ∧ PairAgree W α a x y)
      (V.const _) (compare_d W α X (V.root M).up (V.last _))
  obtain ⟨R,g,h⟩ := graph_exact α d (P:=fun _ => True) (fun _ _ => trivial)
  refine ⟨R,g,?_⟩
  intro a x y ha
  have rd := IU311Internal.mem_cut (box M X X) (compare_d W α X (V.const a) (V.root M))
  constructor
  · rintro ⟨Z,e,m⟩
    obtain ⟨_,rfl⟩ := (h _ _).mp e
    obtain ⟨_,u,v,hu,hv,eq,p⟩ := (rd _).mp ((val_iff _ _ _).mp m)
    obtain ⟨rfl,rfl⟩ := op_inj eq
    exact ⟨hu,hv,p⟩
  · rintro ⟨hx,hy,p⟩
    exact ⟨_,(h _ _).mpr ⟨ha,rfl⟩,(val_iff _ _ _).mpr
      ((rd _).mpr ⟨in_box hx hy,x,y,hx,hy,rfl,p⟩)⟩

end IU4101Chart
