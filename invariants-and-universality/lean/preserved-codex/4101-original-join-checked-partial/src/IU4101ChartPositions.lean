import IU4101ChartRoster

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



variable {i v : M.obj} {U V' u : N M}

theorem all_positions {p : N M → Prop} (dp : TestCode p) (n : N M) (all : ∀ j, j < n → p j) :
    lo (positions p n) = n ∧ ∀ j : N M, j < n → look (positions p n) j = j := by
  let Q (i : N M) := i ≤ n → lo (positions p i) = i ∧ ∀ j : N M, j < i → look (positions p i) j = j
  have dc : D (base M) (fun a => Q (asN M a)) := by
    let i := Num.norm (V.root M)
    let w := positions_code dp i
    let j := Num.norm (V.last (base M))
    exact (i.le (Num.const n)).imp ((w.lo.eq i).and
      (D.allN ((j.lt i.up).imp ((w.up.look j).eq j))))
  apply D.ind (r:=Q) dc _ _ _ (.inl rfl)
  · intro _
    rw [pos_zero dp,emptyNum,lo_tab]
    exact ⟨rfl,fun j jz => (nlt (zle j) jz).elim⟩
  intro j ih lt
  have jn := Sle.mp lt
  obtain ⟨len,rd⟩ := ih (.inr jn)
  rw [pos_succ dp,ite_eq_left (all _ jn),snoc_len,len]
  refine ⟨rfl,?_⟩
  intro k kh
  rcases ltS.mp kh with e|kl
  · subst k
    simpa only [len] using snoc_read_last (positions p j) j
  rw [snoc_read_old _ _ (len.symm ▸ kl),rd _ kl]

theorem full_positions (au : active s.P (sRank a)) (hit : SeenAll s d (sRank a) a U) :
    let v := retainedList s.P s.B s.C s.E d (withTests a U)
    lo v = lo (triples a) ∧ ∀ j, j < lo (triples a) → look v j = j := by
  let q := retainedInput (withTests a U)
  have testsEq : lo (hi q) = U := by simp only [q,retainedInput,tests,withTests,lo_cp,hi_cp]
  have rankEq : lo q = sRank a := by simp only [q,retainedInput,sRank,withTests,lo_cp]
  have triplesEq : hi (hi q) = triples a := by
    simp only [q,retainedInput,withTests,triples,recordPart,IU4101RenderedRestrictionWords.datum,hi_cp]
  change lo (positions (keptHit s.P s.B s.C s.E d q) (lo (hi (hi q)))) = lo (triples a) ∧
    ∀ j, j < lo (triples a) → look (positions (keptHit s.P s.B s.C s.E d q) (lo (hi (hi q)))) j = j
  rw [triplesEq]
  apply all_positions (kept_hit_code s.P s.B s.C s.E (V.const d) (Num.const q))
  intro j lt
  obtain ⟨k,kh,eq⟩ := hit _ lt
  rw [keptHit,rankEq,testsEq,triplesEq]
  exact ⟨au,k,kh,eq.symm⟩

end IU4101Chart
