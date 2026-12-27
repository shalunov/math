import IU4101ChartSubstitute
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



theorem gate_hit {E t u : M.obj} (m : IU4101.Matrix M.omega E)
    (a i : N M) (r : ∀ j, M.mem (gate a j).v u ↔ M.mem j.v t) :
    (∃ j : N M, (lo j = a ∧ IU4102.val E i.v (hi j).v) ∧ M.mem j.v u) ↔
      ∃ j, IU4102.val E i.v j ∧ M.mem j t := by
  constructor
  · rintro ⟨j,⟨e,ed⟩,v⟩
    have eq : gate a (hi j) = j := by unfold gate; rw [←e,IU4101DenseMixed.pair_split]
    exact ⟨_,ed,(r _).mp (eq.symm ▸ v)⟩
  · rintro ⟨j,ed,v⟩
    let k : N M := ⟨j,(IU4101.matrixType m ed).2⟩
    exact ⟨gate a k,by simp [gate]; exact ed,(r k).mpr v⟩

theorem relays_eval {E F L K G H B S x t u : M.obj} {p : N M → N M}
    (me : IU4101.Matrix M.omega E) (mf : IU4101.Matrix M.omega F)
    (ml : IU4101.Matrix M.omega L) (mk : IU4101.Matrix M.omega K)
    (mg : IU4101.Matrix M.omega G) (mh : IU4101.Matrix M.omega H)
    (ed : ∀ i j : N M, IU4102.val G i.v j.v ↔ Relays E F L p i j)
    (lb : ∀ i j : N M, IU4102.val H i.v j.v ↔ lo i = 0 ∧ IU4102.val K (hi i).v j.v)
    (ev : IU4101.Eval M.omega B E K x t)
    (read : ∀ j, M.mem (p j).v t ↔ IU4102.row S j.v x)
    (ev' : IU4101.Eval M.omega S F L x u) :
    ∃ v, IU4101.Eval M.omega B G H x v ∧ ∀ j : N M, M.mem (gate 1 j).v v ↔ M.mem j.v u := by
  obtain ⟨v,hv⟩ := sep M.omega (IU4101CircuitUnion.truth_code (V.const t) (V.const u)
    (Num.norm (V.root M)))
  have vr (i : N M) : M.mem i.v v ↔ IU4101CircuitUnion.Truth t u i := by
    rw [hv,asN_v,and_iff_right i.ok]
  have left (i : N M) := (vr (gate 0 i)).trans (truth_left t u i)
  have right (i : N M) := (vr (gate 1 i)).trans (truth_right t u i)
  refine ⟨v,⟨fun _ w => ((hv _).mp w).1,fun n nw => ?_⟩,right⟩
  let i : N M := ⟨n,nw⟩
  have ins : (∃ j, IU4102.val H n j ∧ IU4102.row B j x) ↔
      lo i = 0 ∧ ∃ j, IU4102.val K (hi i).v j ∧ IU4102.row B j x := by
    constructor
    · rintro ⟨j,h,r⟩
      obtain ⟨e,l⟩ := (lb i ⟨j,(IU4101.matrixType mh h).2⟩).mp h
      exact ⟨e,j,l,r⟩
    · rintro ⟨e,j,h,r⟩
      exact ⟨j,(lb i ⟨j,(IU4101.matrixType mk h).2⟩).mpr ⟨e,h⟩,r⟩
  have children : (∃ j, IU4102.val G n j ∧ j ∈ v) ↔
      ∃ j : N M, Relays E F L p i j ∧ M.mem j.v v := by
    constructor
    · rintro ⟨j,h,r⟩
      let k : N M := ⟨j,(IU4101.matrixType mg h).2⟩
      exact ⟨k,(ed i k).mp h,r⟩
    · rintro ⟨j,h,r⟩
      exact ⟨j.v,(ed i j).mpr h,r⟩
  refine (vr i).trans ?_
  rw [ins,children]
  by_cases z : lo i = 0
  · simp only [IU4101CircuitUnion.Truth,Relays,IU4101CircuitUnion.Edges,viaGate,
      z,nz.symm,true_and,false_and,or_false,true_implies,false_implies,and_true]
    rw [gate_hit me 0 (hi i) left]
    exact ev.2 _ (hi i).ok
  by_cases o : lo i = 1
  · have hit : (∃ j : N M, Relays E F L p i j ∧ M.mem j.v v) ↔
        (∃ j, IU4102.val L (hi i).v j ∧ IU4102.row S j x) ∨
        ∃ j, IU4102.val F (hi i).v j ∧ M.mem j u := by
      simp only [Relays,IU4101CircuitUnion.Edges,viaGate,o,nz,false_and,false_or,true_and]
      rw [←gate_hit mf 1 (hi i) right]
      constructor
      · rintro ⟨j,h,r⟩
        rcases h with q|⟨k,l,rfl⟩
        · exact .inr ⟨j,q,r⟩
        · exact .inl ⟨k.v,l,(read k).mp ((left _).mp r)⟩
      · rintro (⟨j,h,r⟩|⟨j,h,r⟩)
        · let k : N M := ⟨j,(IU4101.matrixType ml h).2⟩
          exact ⟨_,.inr ⟨k,h,rfl⟩,(left _).mpr ((read k).mpr r)⟩
        · exact ⟨j,.inl h,r⟩
    rw [hit]
    simp only [IU4101CircuitUnion.Truth,o,nz,false_and,not_false_eq_true,
      true_and,false_implies,true_implies,not_or]
    exact ev'.2 _ (hi i).ok
  simp [IU4101CircuitUnion.Truth,Relays,IU4101CircuitUnion.Edges,viaGate,z,o]

end IU4101Chart
