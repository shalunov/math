import IU4101ChartPairTables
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



theorem limit_d (W : WiringData M) {R a x y : Γ → M.obj} {k l : Γ → N M}
    (dR : V A R) (da : V A a) (dx : V A x) (dy : V A y) (dk : Num A k) (dl : Num A l) :
    D A (fun t => LimitRule W (R t) (a t) (x t) (y t) (k t) (l t)) := by
  apply D.allN
  apply D.exN
  apply D.exN
  let n := Num.norm (V.last A).up.up
  let i := Num.norm (V.last A.up).up
  let j := Num.norm (V.last A.up.up)
  let b := ((V.const W.L).rd da.up.up.up).rd n.v
  exact (branch_d W da.up.up.up (path_d da dx dk).up.up.up n i).and
    ((branch_d W da.up.up.up (path_d da dy dl).up.up.up n j).and
      ((i.cp j).v.mem (dR.up.up.up.rd b)))

theorem pair_rule_d (W : WiringData M) {R a x y : Γ → M.obj} {k l : Γ → N M}
    (dR : V A R) (da : V A a) (dx : V A x) (dy : V A y) (dk : Num A k) (dl : Num A l) :
    D A (fun t => PairRule W (R t) (a t) (x t) (y t) (k t) (l t)) := by
  have z : D A (fun t => IU4102.void (a t)) := by
    apply D.all
    exact ((V.last A).mem da.up).neg
  have sc : D A (fun t => ∃ j, IU4102.succ j (a t)) := by
    apply D.ex
    exact succ_code (V.last A) da.up
  refine (z.imp ((path_d da dx dk).eq (path_d da dy dl))).and
    (D.and ?_ ((z.neg.and sc.neg).imp (limit_d _ dR da dx dy dk dl)))
  apply D.all
  exact (succ_code (V.last A) da.up).imp (next_d W dR.up da.up (V.last A) dx.up dy.up dk.up dl.up)

def pair_step (W : WiringData M) (R a x y : M.obj) :=
  IU311Internal.cut M M.omega (fun z => PairRule W R a x y (lo (asN M z)) (hi (asN M z)))

theorem pair_step_d (W : WiringData M) {R a x y : Γ → M.obj}
    (dR : V A R) (da : V A a) (dx : V A x) (dy : V A y) :
    V A (fun t => pair_step W (R t) (a t) (x t) (y t)) := by
  apply IU311Internal.vCut (V.const M.omega)
  let z := Num.norm (V.last A)
  exact pair_rule_d W dR.up da.up dx.up dy.up z.lo z.hi

theorem pair_step_read (W : WiringData M) (R a x y : M.obj) (k l : N M) :
    M.mem (cp k l).v (pair_step W R a x y) ↔ PairRule W R a x y k l := by
  let z := Num.norm (V.root M)
  have h := IU311Internal.mem_cut M.omega
    (pair_rule_d W (V.const R) (V.const a) (V.const x) (V.const y) z.lo z.hi) (cp k l).v
  exact h.trans (by rw [asN_v,lo_cp,hi_cp]; exact and_iff_right (cp k l).ok)

def TracePair (W : WiringData M) (α x y F : M.obj) :=
  ∀ a, M.mem a α → ∃ R, IU4103.past F a R ∧ IU823FO.read M F a = pair_step W R a x y

theorem trace_exists (H : IU4102.ZF M.obj) (W : WiringData M) {α : M.obj} (o : IU4102.ord α)
    (x y : M.obj) : ∃ F, TracePair W α x y F := by
  let i := (V.root M).up.up
  let R := (V.last (base M)).up
  let z := V.last (base M).up
  obtain ⟨p,u,e⟩ := IU4101ProductRows.compile_stage
    (z.eq (pair_step_d W R i (V.const x) (V.const y)))
  have tot : RecTotal p u α := fun a R _ _ => ⟨pair_step W R a x y,e a R⟩
  obtain ⟨F,g,h⟩ := internalFunctionalRecursion H o tot α (.inr rfl)
  refine ⟨F,?_⟩
  intro a ha
  obtain ⟨R,r,f⟩ := h _ _ ha (legal_read_old g ha)
  exact ⟨R,r,(e a R _).mp f⟩

end IU4101Chart
