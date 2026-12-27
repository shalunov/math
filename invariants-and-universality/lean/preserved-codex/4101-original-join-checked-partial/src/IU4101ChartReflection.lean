import IU4101ChartRealized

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



variable {i v : M.obj}

theorem adj_at (e : Earlier s h d t v) (pr : IU4102.succ i v) :
    Adj s d t (rankIndex s.P i) (rankIndex s.P v) := by
  have iv := IU4103.succMem pr
  have ia := s.trees.height.1 _ e.here _ iv
  exact ⟨(rank_index_actual ia).2,(rank_index_actual e.here).2,by
    rw [(rank_index_actual ia).1,(rank_index_actual e.here).1]; exact pr,e.left,e.right,e.below i iv⟩

theorem successor_reflection (act : Actual s h D₀) (e : Earlier s h d t v) (pr : IU4102.succ i v)
    (ans : lookups s h d t i v k l) : SameView (bookOf s h) d t v k l := by
  have g : Readback s d t (rankIndex s.P i) (rankIndex s.P v) (full s d v k) (full s t v l)
      (Complete s d t i v k l) :=
    ⟨adj_at s h e pr,full_ranks s e.here pr d k,full_ranks s e.here pr t l,complete_samples s h act e pr ans,
     fun _ _ p => p.2.1,fun _ _ p => p.2.2,fun _ _ p => p.1.2⟩
  have eq := display (g.left.1.trans g.right.1.symm) (g.left.2.trans g.right.2.symm)
    (g.left.1.symm ▸ g.adj.au) (g.left.2.symm ▸ g.adj.av)
    (.inl (by rw [g.left.1,g.left.2]; exact g.adj.pr)) g.parent g.realized
  rw [g.left.2] at eq
  exact (successor_display s h pr d t k l).mpr eq

theorem successor_agreement (act : Actual s h D₀) (e : Earlier s h d t v)
    (pr : IU4102.succ i v) : agrees s h d t v :=
  fun k l => ⟨successor_forward s h act e pr,fun eq =>
    successor_reflection s h act e pr ((successor_item s h act e pr k l).mp eq).1⟩

theorem first_limit (act : Actual s h D₀) (bad : IU4101Lock.Disagreement s h) :
    ∃ d t r, Earlier s h d t (rank s.P.I r) ∧ Lim s r ∧ ¬ agrees s h d t (rank s.P.I r) := by
  obtain ⟨d,t,v,e,nz,fail⟩ := minimal s h act bad
  obtain ⟨q,ar⟩ := rank_index_actual (P:=s.P) e.here
  refine ⟨d,t,rankIndex s.P v,?_,⟨ar,?_⟩,?_⟩
  · rwa [q]
  · rw [q]
    exact ⟨nz,fun ⟨_,pr⟩ => fail (successor_agreement s h act e pr)⟩
  rwa [q]

end IU4101Chart
