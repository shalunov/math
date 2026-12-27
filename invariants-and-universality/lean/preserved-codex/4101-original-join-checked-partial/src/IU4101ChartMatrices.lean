import IU4101ChartPacket
open IU4101Dictionary IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative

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



theorem recover_extra (p q : Real M) (k : N M)
    (pack : ∀ n : N M, M.mem (cp k n).v p.v ↔ M.mem n.v q.v) :
    ∃ r : Real (inner p), (inclusion p).real r = q := by
  let I := inner p
  let J := inclusion p
  obtain ⟨z,ez⟩ := J.number_surj k
  have defn : D (base I)
      (fun x => I.mem (cp z (asN I x)).v (innerReal p).v) :=
    ((Num.const z).cp (Num.norm (V.root I))).v.mem (V.const _)
  obtain ⟨P,hP⟩ := sep I.omega defn
  let r : Real I := ⟨P,fun x hx => ((hP x).mp hx).1⟩
  refine ⟨r, Real.ext (M.ext _ _ fun x => ?_)⟩
  by_cases hx : M.mem x M.omega
  · obtain ⟨n,e⟩ := J.number_surj ⟨x,hx⟩
    have ex : x = (J.number n).v := (congrArg N.v e).symm
    rw [ex,← pack]
    have ep : J.i (innerReal p).v = p.v := congrArg Real.v (parameter p).2.2.2
    have key : cp k (J.number n) = J.number (cp z n) := by rw [J.cp_abs,ez]
    rw [key,← ep]
    exact (J.initial.mem n.v P).trans ((hP n.v).trans (by
      rw [asN_v,and_iff_right n.ok]
      exact (J.initial.mem _ _).symm))
  exact ⟨fun h => (hx ((J.real r).sub x h)).elim,fun h => (hx (q.sub x h)).elim⟩

def Captured (p q : Real M) (U V₀ W : M.obj) :=
  (∃ r : Real (inner p), (inclusion p).real r = q) ∧
  ∃ u v w : (inner p).obj, IU4101.Matrix (inner p).omega u ∧
    IU4101.Matrix (inner p).omega v ∧ IU4101.Matrix (inner p).omega w ∧
    (inclusion p).i u = U ∧ (inclusion p).i v = V₀ ∧ (inclusion p).i w = W ∧
    IU4101.Founded (inner p).omega u

theorem capture (q : Real M) {U V₀ W : M.obj}
    (mu : IU4101.Matrix M.omega U) (mv : IU4101.Matrix M.omega V₀)
    (mw : IU4101.Matrix M.omega W) (wf : IU4101.Founded M.omega U) :
    ∃ p : Real M, Captured p q U V₀ W := by
  obtain ⟨p,pu,pv,pw,pq⟩ := packet U V₀ W q
  obtain ⟨u,hu,eu⟩ := recover_matrix p mu _ pu
  obtain ⟨v,hv,ev⟩ := recover_matrix p mv _ pv
  obtain ⟨w,hw,ew⟩ := recover_matrix p mw _ pw
  refine ⟨p,recover_extra p q _ pq,u,v,w,hu,hv,hw,eu,ev,ew,?_⟩
  apply (inclusion p).initial.foundedDown
  rw [(inclusion p).omega,eu]
  exact wf

end IU4101Chart
