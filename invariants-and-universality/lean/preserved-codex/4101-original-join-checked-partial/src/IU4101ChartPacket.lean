import IU4101ChartSubsets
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



/-- The fourth track is available for a separate presentation code. -/
theorem packet (U V₀ W : M.obj) (q : Real M) :
    ∃ p : Real M,
      (∀ i j : N M, M.mem (cp 0 (cp i j)).v p.v ↔ IU4102.val U i.v j.v) ∧
      (∀ i j : N M, M.mem (cp (S 0) (cp i j)).v p.v ↔ IU4102.val V₀ i.v j.v) ∧
      (∀ i j : N M, M.mem (cp (S (S 0)) (cp i j)).v p.v ↔ IU4102.val W i.v j.v) ∧
      (∀ n : N M, M.mem (cp (S (S (S 0))) n).v p.v ↔ M.mem n.v q.v) := by
  let z := (0 : N M)
  let R := fun n : N M =>
    (lo n = z ∧ M.atPair U (lo (hi n)).v (hi (hi n)).v) ∨
    (lo n = S z ∧ M.atPair V₀ (lo (hi n)).v (hi (hi n)).v) ∨
    (lo n = S (S z) ∧ M.atPair W (lo (hi n)).v (hi (hi n)).v) ∨
    (lo n = S (S (S z)) ∧ M.mem (hi n).v q.v)
  have defn : D (base M) (fun x => R (asN M x)) := by
    let n := Num.norm (V.root M)
    let e := n.hi.lo.v.ord n.hi.hi.v
    exact ((n.lo.eq (Num.const z)).and (e.mem (V.const U))).or
      (((n.lo.eq (Num.const (S z))).and (e.mem (V.const V₀))).or
      (((n.lo.eq (Num.const (S (S z)))).and (e.mem (V.const W))).or
      ((n.lo.eq (Num.const (S (S (S z))))).and (n.hi.v.mem (V.const q.v)))))
  obtain ⟨P,hP⟩ := sep M.omega defn
  let p : Real M := ⟨P,fun x hx => ((hP x).mp hx).1⟩
  have bits (n : N M) : M.mem n.v p.v ↔ R n := by
    exact (hP n.v).trans (by rw [asN_v]; exact and_iff_right n.ok)
  have h01 := ne_of_lt (next z)
  have h12 := ne_of_lt (next (S z))
  have h23 := ne_of_lt (next (S (S z)))
  have h02 := ne_of_lt (IU823FO.trans (next z) (next (S z)))
  have h13 := ne_of_lt (IU823FO.trans (next (S z)) (next (S (S z))))
  have h03 := ne_of_lt (IU823FO.trans (next z) (IU823FO.trans (next (S z)) (next (S (S z)))))
  refine ⟨p,?_,?_,?_,?_⟩
  all_goals
    intros
    rw [bits]
    simp [R,lo_cp,hi_cp,← show z = 0 from rfl,h01,h12,h23,h02,h13,h03,
      h01.symm,h12.symm,h23.symm,h02.symm,h13.symm,h03.symm,val_iff]

end IU4101Chart
