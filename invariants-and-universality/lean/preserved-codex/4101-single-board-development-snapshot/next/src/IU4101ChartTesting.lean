import IU4101ChartChallenge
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


variable {i v : M.obj} {U V' : N M}

theorem cross_compose {s : Setting M} (p : Cross s.P s.B s.C s.E d t r a b)
    (q : Cross s.P s.B s.C s.E t x r b k) : Cross s.P s.B s.C s.E d x r a k :=
  ⟨p.1.trans q.1,fun j hj => (p.2 j hj).trans (q.2 j (p.1 ▸ hj))⟩

theorem cross_reverse {s : Setting M} (p : Cross s.P s.B s.C s.E d t r a b) :
    Cross s.P s.B s.C s.E t d r b a :=
  ⟨p.1.symm,fun j hj => (p.2 j (p.1.symm ▸ hj)).symm⟩

theorem trial_alias (hd : M.mem d s.P.X) (va : M.mem v s.P.a) (pr : IU4102.succ i v)
    (test : Cross s.P s.B s.C s.E d d (rankIndex s.P i) U V') (k : N M) :
    trial s d v k U = trial s d v k V' := by
  obtain ⟨sr,rr⟩ := full_ranks s va pr d k
  have aux : Related s d d (full s d v k) (full s d v k) := by
    apply parse rfl rfl
    · rw [sr,rr]
      have ia := s.trees.height.1 _ va _ (IU4103.succMem pr)
      exact ⟨(rank_index_actual ia).2,(rank_index_actual va).2,by
        rw [(rank_index_actual ia).1,(rank_index_actual va).1]; exact pr,hd,hd,rfl⟩
    exact ⟨rfl,rfl,fun _ _ => rfl⟩
  apply restriction_cross (retest aux U V')
  simp only [withTests,tests,sRank,lo_cp,hi_cp]
  unfold sRank at sr
  rw [sr]
  exact test

def Flexible (s : Setting M) (h : Batch M) (d i : M.obj) (U : N M) :=
  ∃ f c : N M, ∀ b : N M, c < b → ∃ n : N M,
    lo (term (bookOf s h) d i n) = cp b f ∧
      Cross s.P s.B s.C s.E d d (rankIndex s.P i) (hi (term (bookOf s h) d i n)) U

theorem exact_trial (act : Actual s h D₀) (e : Earlier s h d t v) (pr : IU4102.succ i v)
    (look : lookups s h d t i v k l) (flex : Flexible s h d i U)
    (test : Cross s.P s.B s.C s.E d t (rankIndex s.P i) U V') :
    trial s d v k U = trial s t v l V' := by
  obtain ⟨f,c,works⟩ := flex
  apply Classical.byContradiction
  intro ne
  obtain ⟨b,big,diff⟩ := distinguish s h act (rankIndex s.P v) f c ne
  obtain ⟨n,z,p⟩ := works _ big
  obtain ⟨m,same⟩ := earlier_pair s h act e (IU4103.succMem pr) n
  have mate : Cross s.P s.B s.C s.E d t (rankIndex s.P i)
    (hi (term (bookOf s h) d i n)) (hi (term (bookOf s h) t i m)) := same.2
  have q := cross_compose (s:=s) (cross_reverse (s:=s) mate) (cross_compose (s:=s) p test)
  have left := trial_alias s e.left e.here pr p k
  have right := trial_alias s e.right e.here pr q l
  apply diff
  rw [← left,← right,← z]
  have ans := look n m same
  unfold answer at ans
  dsimp only at ans
  rw [← same.1] at ans
  exact ans

end IU4101Chart
