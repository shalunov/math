import IU4101ChartCardinalBoundary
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



def used_test (w j : N M) :=
  ∃ i : N M, i < lo w ∧ look w i ≠ 0 ∧ pred (look w i) = j

theorem used_test_code : NumRel (M:=M) used_test := by
  intro Γ A w j dw dj
  apply D.exN
  let u := Num.norm (V.last A)
  let v := dw.up.look u
  exact (u.lt dw.up.lo).and (((v.eq (Num.const 0)).neg).and (v.pred.eq dj.up))

theorem original_tests :
    Presented s.P.O s.P.X (fun x k => IU4102.row s.R k.v x) := by
  have no : Presented s.P.O s.P.X (fun x k => ¬ IU4102.row s.P.O k.v x) := by
    obtain ⟨L,ml,wf,r⟩ := actual_negated_union_circuit s.P.O (· = ·) (fun a b => a.eq b)
    refine ⟨M.empty,L,id,fun k => k,empty_matrix M,ml,wf,fun x _ => ?_⟩
    obtain ⟨t,e,u⟩ := r x
    exact ⟨t,e,fun i => (u i).trans (by simp)⟩
  have yes := no.neg.congr (Q:=fun x k => IU4102.row s.P.O k.v x) (fun _ _ _ => not_not)
  have sig := (yes.tag no).pull (f:=fun j => cp (hi j) (lo j)) (fun j => j.hi.cp j.lo)
  have one := sig.congr (Q:=fun x k => signed s.P.O x k) (fun _ _ _ => by simp [signed])
  apply (one.all_where used_test_code).congr
  intro x hx w
  rw [s.basis.rows,and_iff_right hx]
  constructor
  · intro u i lt ne
    exact (s.basis.signed_rows _ x).mpr ⟨hx,u _ ⟨i,lt,ne,rfl⟩⟩
  · rintro u _ ⟨i,lt,ne,rfl⟩
    exact ((s.basis.signed_rows _ x).mp (u i lt ne)).2

end IU4101Chart
