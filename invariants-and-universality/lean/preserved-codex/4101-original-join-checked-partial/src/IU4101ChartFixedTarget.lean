import IU4101ChartRelativeTower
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



def FixedTarget (c T : M.obj) :=
  ∃ F Y, RowRecursion s.P.a s.L s.C F ∧ (∀ y, M.mem y Y ↔ IU4102.row s.C c y) ∧
    IU4101.Basic M.omega Y T ∧ Chart Y T (cantor M) (IU823FO.read M F c) ∧
    ∀ w : N M, ∀ x, IU4102.row T w.v x ↔ M.mem x Y ∧ IU4101Dictionary.Canonical w ∧
      IU4101Cantor.Fits (IU823FO.view M (IU823FO.read M (IU823FO.read M F c) x)) w

theorem fixed_lifts (ad : IU4102.AD M.omega) :
    IU4101.LocalLifts (FixedTarget s) M.omega s.P.X s.R s.J s.P.a s.C := by
  intro b c ba cb _
  have ca := IU4103.subOfLe s.trees.height ba c cb
  obtain ⟨F,hF⟩ := row_recursion s.P.H s.trees.height s.tower s.trees.ladders
    s.trees.spaced.omegaSlots
  have w := hF.chart c ca
  let Y := IU823FO.read M s.C c
  have yr := row_read s.tower (.inl ca)
  have gr : IU4102.graph (IU823FO.read M F c) (IU4102.el Y) (IU4102.el (cantor M)) := by
    have e : IU4102.row s.C c = IU4102.el Y := funext fun x => propext (yr x).symm
    exact e ▸ w.graph
  obtain ⟨T,bb,dst,fit⟩ := canonical_target_basis gr w.onto w.inj
  exact ⟨Y,T,yr,bb,⟨F,Y,hF,yr,bb,dst,fit⟩,
    fun _ full => selects_of_charts ad s.basis.basic s.chart s.dense dst yr full,
    fun _ core => range_into s core ba⟩

variable {p : Real M} (H : RelativeTower s p)

theorem fixed_dictionary {c : (inner p).obj} {T : M.obj}
    (ca : (inner p).mem c H.a) (chart : FixedTarget s ((inclusion p).i c) T) :
    ∃ D F Y U, IU4101.Matrix (inner p).omega D ∧ IU4101.Matrix (inner p).omega F ∧
      (∀ x, (inner p).mem x Y ↔ IU4102.row H.C c x) ∧
      IU4101.Basic (inner p).omega Y U ∧ IU4101.Dictionary (inner p).omega D F H.C c U ∧
      IU4101.Dictionary M.omega ((inclusion p).i D) ((inclusion p).i F) s.C ((inclusion p).i c) T ∧
      ∀ x, IU4102.row H.C c x → ∀ j, (inner p).mem j (inner p).omega →
        (IU4102.row T ((inclusion p).i j) ((inclusion p).i x) ↔ IU4102.row U j x) := by
  let J := inclusion p
  obtain ⟨D,F,md,mf,ld,cf⟩ := actual_dictionary_matrices (inner p)
  obtain ⟨K,Y,rk,yr,_,_,tests⟩ := chart
  have oa : IU4102.ord (J.i H.a) := H.height.symm ▸ s.trees.height
  have tw : IU4102.tower M.omega (J.i H.a) (J.i H.L) s.C s.E s.Q := by
    rw [H.height,H.steps];exact s.tower
  have lad : IU4102.ladder M.omega (J.i H.a) (J.i H.L) := by
    rw [H.height,H.steps];exact s.trees.ladders
  have recK : RowRecursion (J.i H.a) (J.i H.L) s.C K := by
    rw [H.height,H.steps];exact rk
  obtain ⟨Y₀,U,car,b,dict,dict',same⟩ := J.fixed_outer_chart_dictionary (inner_zf p) s.P.H
    H.ord oa H.tower H.ladder tw lad (inner_slots s H) ld cf ca recK yr tests
  exact ⟨D,F,Y₀,U,md,mf,car,b,dict,dict',fun x hx j hj => same x hx ⟨j,hj⟩⟩

end IU4101Chart
