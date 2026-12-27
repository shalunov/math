import IU4101ChartGeometry
import IU4101ActualRelative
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



theorem matrix_ext {U W : M.obj} (mu : IU4101.Matrix M.omega U)
    (mw : IU4101.Matrix M.omega W)
    (same : ∀ i j : N M, IU4102.val U i.v j.v ↔ IU4102.val W i.v j.v) : U = W := by
  have incl {P Q : M.obj} (mat : IU4101.Matrix M.omega P)
      (inc : ∀ i j : N M, IU4102.val P i.v j.v → IU4102.val Q i.v j.v) :
      M.sub P Q := by
    intro p hp
    obtain ⟨i,j,hi,hj,pr⟩ := mat _ hp
    rw [(pair_iff p i j).mp pr]
    exact (val_iff Q i j).mp (inc ⟨i,hi⟩ ⟨j,hj⟩ ⟨p,hp,pr⟩)
  exact M.ext _ _ fun p => ⟨incl mu (fun i j => (same i j).mp) p,
    incl mw (fun i j => (same i j).mpr) p⟩

theorem read_subset (p : Real M) (k : N M) :
    ∃ U : (inner p).obj, IU4101.Matrix (inner p).omega U ∧
      ∀ i j : N M, IU4102.val ((inclusion p).i U) i.v j.v ↔
        M.mem (cp k (cp i j)).v p.v := by
  let J := inclusion p
  obtain ⟨z,ez⟩ := J.number_surj k
  obtain ⟨U,mu,read⟩ := actual_matrix (M := inner p)
    (fun i j => (inner p).mem (cp z (cp i j)).v (innerReal p).v)
    (fun i j => ((Num.const z).cp (i.cp j)).v.mem (V.const _))
  refine ⟨U,mu,?_⟩
  intro i j
  obtain ⟨x,rfl⟩ := J.number_surj i
  obtain ⟨y,rfl⟩ := J.number_surj j
  have image : J.i (innerReal p).v = p.v := congrArg Real.v (parameter p).2.2.2
  have key : cp k (cp (J.number x) (J.number y)) = J.number (cp z (cp x y)) := by
    rw [J.cp_abs, J.cp_abs,ez]
  rw [key,← image]
  exact (J.initial.valAbs U x.v y.v).trans ((read x y).trans (J.initial.mem _ _).symm)

theorem recover_matrix (p : Real M) {U : M.obj} (mu : IU4101.Matrix M.omega U) (k : N M)
    (pack : ∀ i j : N M, M.mem (cp k (cp i j)).v p.v ↔ IU4102.val U i.v j.v) :
    ∃ u : (inner p).obj, IU4101.Matrix (inner p).omega u ∧ (inclusion p).i u = U := by
  obtain ⟨u,m,e⟩ := read_subset p k
  exact ⟨u,m,matrix_ext ((inclusion p).omega ▸ (inclusion p).initial.matrixUp m) mu
    (fun i j => (e i j).trans (pack i j))⟩

end IU4101Chart
