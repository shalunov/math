import IU4101ChartInheritance
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101RankLabelledDemands
open IU4101LookupBank IU4101TwoSortSeparation IU4101PhysicalInteger IU4101OrdinalWords
open IU4101FreshCanonicalChild IU4101PhysicalCandidate IU4101OrdinalRecordRoster IU4101PhysicalWordSemantics
open IU4101LimitEndpointPlacement IU4101CanonicalLimitPacket IU4101BottomPhysicalPlacement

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
theorem distinguish (act : Actual s h D₀) (r f bound : N M) (ne : a ≠ b) :
    ∃ n : N M, bound < n ∧ bit h.table (edgeWord r (cp n f) a) ≠ bit h.table (edgeWord r (cp n f) b) := by
  let p := above r f a
  let q := above r f b
  let w := pairDemand p q
  have eq (j : N M) (lt : j < lo w) : look w j = if j = 0 then cp p 0 else cp q 1 :=
    pair_demand_read p q (by rwa [pair_demand_len] at lt)
  have len : lo w = S 1 := pair_demand_len p q
  have z0 : (0 : N M) < lo w := by rw [len]; exact IU823FO.trans (next _) (next _)
  have z1 : (1 : N M) < lo w := by rw [len]; exact next _
  have get (j : N M) (lt : j < lo w) : pattern w j = if j = 0 then p else q := by
    rw [pattern,eq j lt]
    split <;> rw [lo_cp]
  have vr (j : N M) (lt : j < lo w) : Variable (pattern w j) := by
    rw [get j lt]
    split <;> exact above_variable _ _ _
  have pq : IU4101LookupSeparation.DistinctWords p q := above_same_rank (.inr ne)
  obtain ⟨n,_,big,bits⟩ := act.lookup w 0 bound vr (by
    intro j k jl kl jk
    rw [get _ jl,get _ kl]
    rw [len] at jl kl
    rcases two_cases jl with rfl|rfl <;> rcases two_cases kl with rfl|rfl
    · exact (jk rfl).elim
    · simpa only [ite_true,nz,ite_false] using pq
    · simpa only [ite_true,nz,ite_false] using words_ne_symm pq
    · exact (jk rfl).elim)
  have x := bits 0 z0
  have y := bits 1 z1
  simp only [IU4101LookupBank.address,get 0 z0,get 1 z1,desired,eq 0 z0,eq 1 z1,nz,ite_false,ite_true,hi_cp,
    IU823FO.bool,p,q,eval_above] at x y
  exact ⟨n,big,by rw [x,y]; exact Ne.symm nz⟩

def trial (s : Setting M) (d v : M.obj) (k U : N M) :=
  restriction s.P s.T s.B s.C s.E d (withTests (full s d v k) U)


end IU4101Chart
